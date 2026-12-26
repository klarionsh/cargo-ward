//! Lossless Rust AST frontend (`syn` 2.x) lowering source files into `ProgramIr`.
//!
//! Zero code execution, zero `cargo build` required, zero external network calls.
//! Preserves exact line/column spans via `proc-macro2` span-locations.

use crate::config::{parse_inline_suppressions, WardConfig};
use crate::ir::{
    BasicBlock, BlockId, EdgeKind, FunctionIr, GuardFact, HardcodedSecretIr, IrStmt,
    ModuleFindingIr, ProgramIr, RouteIr, RuleId, SourceSpan, TaintMask,
};
use crate::registry::RuleRegistry;
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use syn::spanned::Spanned;
use syn::{
    Attribute, BinOp, Block, Expr, ExprCall, ExprIf, ExprLit, ExprMatch, ExprMethodCall, FnArg,
    Item, ItemFn, ItemImpl, Lit, Pat, Stmt, Type,
};
use walkdir::WalkDir;

pub fn parse_workspace(root: &Path) -> ProgramIr {
    parse_workspace_with_opts(root, &WardConfig::default(), RuleRegistry::builtin(), false)
}

pub fn parse_workspace_with(
    root: &Path,
    config: &WardConfig,
    registry: &RuleRegistry,
) -> ProgramIr {
    parse_workspace_with_opts(root, config, registry, false)
}

const MAX_SOURCE_FILE_BYTES: u64 = 8 * 1024 * 1024;

pub fn parse_workspace_with_opts(
    root: &Path,
    config: &WardConfig,
    registry: &RuleRegistry,
    include_tests: bool,
) -> ProgramIr {
    let mut program = ProgramIr::default();
    let mut const_paths: HashMap<String, String> = HashMap::new();
    let mut candidate_rs_files: Vec<PathBuf> = Vec::new();
    let mut cargo_tomls: Vec<PathBuf> = Vec::new();

    for entry in WalkDir::new(root)
        .follow_links(false)
        .into_iter()
        .filter_entry(|e| {
            let name = e.file_name().to_str().unwrap_or("");
            if is_ignored_dir(name) {
                return false;
            }
            if !include_tests && e.file_type().is_dir() && is_non_prod_dir(name) {
                return false;
            }
            if !config.exclude_paths.is_empty() {
                let rel = e
                    .path()
                    .strip_prefix(root)
                    .unwrap_or(e.path())
                    .display()
                    .to_string();
                if config
                    .exclude_paths
                    .iter()
                    .any(|ex| name == ex.trim_matches('/') || rel.starts_with(ex.trim_matches('/')))
                {
                    return false;
                }
            }
            true
        })
        .filter_map(Result::ok)
    {
        if !entry.file_type().is_file() {
            continue;
        }
        let path = entry.path();
        if path.file_name().and_then(|s| s.to_str()) == Some("Cargo.toml") {
            cargo_tomls.push(path.to_path_buf());
            continue;
        }
        if path.extension().and_then(|s| s.to_str()) != Some("rs") {
            continue;
        }
        if !include_tests && is_non_prod_rs_file(path) {
            continue;
        }
        if let Ok(meta) = entry.metadata() {
            if meta.len() > MAX_SOURCE_FILE_BYTES {
                continue;
            }
        }
        candidate_rs_files.push(path.to_path_buf());
    }

    candidate_rs_files.sort();
    cargo_tomls.sort();
    for toml_path in &cargo_tomls {
        audit_cargo_toml(toml_path, &mut program);
    }

    // Pass 1: Parallel file read + SHA-256 + suppression extraction + fast const-path collection
    struct LoadedFile {
        path: PathBuf,
        rel: String,
        src: String,
        hash: String,
        sup: HashMap<usize, HashSet<String>>,
        consts: Vec<(String, String)>,
    }

    let n_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .min(candidate_rs_files.len().max(1));

    let load_one = |path: &PathBuf| -> Option<LoadedFile> {
        let src = std::fs::read_to_string(path).ok()?;
        let sup = parse_inline_suppressions(&src);
        let rel = path.strip_prefix(root).unwrap_or(path).display().to_string();
        let hash = hex::encode(Sha256::digest(src.as_bytes()));
        let consts = fast_extract_const_str_defs(&src);
        Some(LoadedFile {
            path: path.clone(),
            rel,
            src,
            hash,
            sup,
            consts,
        })
    };

    let loaded_files: Vec<LoadedFile> = if n_threads <= 1 || candidate_rs_files.len() < 8 {
        candidate_rs_files.iter().filter_map(load_one).collect()
    } else {
        let chunk_size = candidate_rs_files.len().div_ceil(n_threads);
        let mut results: Vec<Vec<LoadedFile>> = Vec::with_capacity(n_threads);
        std::thread::scope(|scope| {
            let mut handles = Vec::new();
            for chunk in candidate_rs_files.chunks(chunk_size) {
                handles.push(scope.spawn(move || {
                    chunk.iter().filter_map(load_one).collect::<Vec<_>>()
                }));
            }
            for h in handles {
                if let Ok(part) = h.join() {
                    results.push(part);
                }
            }
        });
        results.into_iter().flatten().collect()
    };

    for lf in &loaded_files {
        if !lf.sup.is_empty() {
            program.inline_suppressions.insert(lf.path.clone(), lf.sup.clone());
        }
        program.file_hashes.insert((lf.rel.clone(), lf.hash.clone()));
        for (k, v) in &lf.consts {
            const_paths.insert(k.clone(), v.clone());
        }
    }

    // Pass 2: Parallel `syn::parse_file` + AST-to-IR lowering across CPU cores (`ProgramIr` is `Send`!)
    let lower_chunk = |chunk: &[LoadedFile], const_ref: &HashMap<String, String>| -> ProgramIr {
        let mut local_prog = ProgramIr::default();
        for lf in chunk {
            match syn::parse_file(&lf.src) {
                Ok(ast) => {
                    local_prog.files_parsed += 1;
                    let is_build_script = lf
                        .path
                        .file_name()
                        .and_then(|s| s.to_str())
                        .map(|n| n == "build.rs")
                        .unwrap_or(false);
                    let mut ctx = FileLoweringCtx {
                        file: lf.path.clone(),
                        const_paths: const_ref,
                        registry,
                        program: &mut local_prog,
                        is_build_script,
                    };
                    ctx.visit_items(&ast.items, "", false);
                }
                Err(err) => {
                    local_prog
                        .parse_errors
                        .push(format!("{}: {}", lf.path.display(), err));
                }
            }
        }
        local_prog
    };

    let lowered_parts: Vec<ProgramIr> = if n_threads <= 1 || loaded_files.len() < 8 {
        vec![lower_chunk(&loaded_files, &const_paths)]
    } else {
        let chunk_size = loaded_files.len().div_ceil(n_threads);
        let mut parts = Vec::with_capacity(n_threads);
        std::thread::scope(|scope| {
            let mut handles = Vec::new();
            let const_ref = &const_paths;
            for chunk in loaded_files.chunks(chunk_size) {
                handles.push(scope.spawn(move || lower_chunk(chunk, const_ref)));
            }
            for h in handles {
                if let Ok(p) = h.join() {
                    parts.push(p);
                }
            }
        });
        parts
    };

    for part in lowered_parts {
        program.files_parsed += part.files_parsed;
        program.functions.extend(part.functions);
        program.routes.extend(part.routes);
        program.hardcoded_secrets.extend(part.hardcoded_secrets);
        program.module_findings.extend(part.module_findings);
        program.parse_errors.extend(part.parse_errors);
    }

    program
}

/// Fast linear pass extracting `const NAME: &str = "/path";` definitions before parallel lowering
/// so cross-file Axum route constants resolve accurately without waiting on sequential `syn` parses.
fn fast_extract_const_str_defs(src: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for line in src.lines() {
        let trimmed = line.trim();
        let rest = if let Some(r) = trimmed.strip_prefix("pub const ") {
            r
        } else if let Some(r) = trimmed.strip_prefix("pub(crate) const ") {
            r
        } else if let Some(r) = trimmed.strip_prefix("const ") {
            r
        } else {
            continue;
        };
        let Some((name_part, rhs)) = rest.split_once(':') else {
            continue;
        };
        let name = name_part.trim();
        if name.is_empty() || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
            continue;
        }
        if !rhs.contains("&str") && !rhs.contains("&'static str") {
            continue;
        }
        if let Some((_, val_part)) = rhs.split_once('=') {
            let v = val_part.trim().trim_end_matches(';').trim();
            if v.len() >= 2 && v.starts_with('"') && v.ends_with('"') {
                out.push((name.to_string(), v[1..v.len() - 1].to_string()));
            }
        }
    }
    out
}

fn is_non_prod_dir(name: &str) -> bool {
    matches!(
        name,
        "tests"
            | "test"
            | "benches"
            | "bench"
            | "examples"
            | "example"
            | "fuzz"
            | "test-utils"
            | "test_utils"
            | "testing"
            | "fixtures"
            | "testdata"
            | "conformance"
    )
}

fn is_non_prod_rs_file(path: &Path) -> bool {
    let Some(name) = path.file_name().and_then(|s| s.to_str()) else {
        return false;
    };
    name.ends_with("_test.rs")
        || name.ends_with("_tests.rs")
        || name == "tests.rs"
        || name == "test_helpers.rs"
        || name == "test_utils.rs"
}

/// Audits `Cargo.toml` for unpinned git dependencies (missing `rev`) and wildcard `*` versions (`WARD-CARGOTOML-070` / CWE-829).
fn audit_cargo_toml(path: &Path, program: &mut ProgramIr) {
    let Ok(raw) = std::fs::read_to_string(path) else {
        return;
    };
    let sup = parse_inline_suppressions(&raw);
    if !sup.is_empty() {
        program.inline_suppressions.insert(path.to_path_buf(), sup);
    }
    let Ok(doc) = raw.parse::<toml::Table>() else {
        return;
    };
    let find_line = |dep_name: &str| -> usize {
        raw.lines()
            .enumerate()
            .find(|(_, l)| l.trim_start().starts_with(dep_name))
            .map(|(i, _)| i + 1)
            .unwrap_or(1)
    };
    for section in ["dependencies", "build-dependencies"] {
        let Some(toml::Value::Table(deps)) = doc.get(section) else {
            continue;
        };
        for (dep_name, val) in deps {
            match val {
                toml::Value::String(ver) if ver.trim() == "*" => {
                    program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::UnpinnedCargoDependency,
                        subject: format!("Cargo.toml:{dep_name}"),
                        detail: format!("Dependency `{dep_name}` uses wildcard version `\"*\"` in [{section}]."),
                        witness: format!("Wildcard `*` allows arbitrary untrusted major versions of `{dep_name}`."),
                        span: SourceSpan {
                            file: path.to_path_buf(),
                            line: find_line(dep_name),
                            col: 1,
                        },
                    });
                }
                toml::Value::Table(tbl) => {
                    if tbl.get("version").and_then(|v| v.as_str()).map(|s| s.trim() == "*").unwrap_or(false) {
                        program.module_findings.push(ModuleFindingIr {
                            rule: RuleId::UnpinnedCargoDependency,
                            subject: format!("Cargo.toml:{dep_name}"),
                            detail: format!("Dependency `{dep_name}` uses wildcard version `\"*\"` in [{section}]."),
                            witness: format!("Wildcard `*` allows arbitrary untrusted major versions of `{dep_name}`."),
                            span: SourceSpan {
                                file: path.to_path_buf(),
                                line: find_line(dep_name),
                                col: 1,
                            },
                        });
                    }
                    if tbl.contains_key("git") && !tbl.contains_key("rev") && !tbl.contains_key("tag") {
                        program.module_findings.push(ModuleFindingIr {
                            rule: RuleId::UnpinnedCargoDependency,
                            subject: format!("Cargo.toml:{dep_name}"),
                            detail: format!("Git dependency `{dep_name}` is not pinned to an immutable `rev` or `tag`."),
                            witness: format!("Unpinned git branch for `{dep_name}` can silently pull tampered commits."),
                            span: SourceSpan {
                                file: path.to_path_buf(),
                                line: find_line(dep_name),
                                col: 1,
                            },
                        });
                    }
                    // Cleartext HTTP git/registry URL (`WARD-CARGOHTTP-153` / CWE-494)
                    if let Some(git_url) = tbl.get("git").and_then(|v| v.as_str()) {
                        if git_url.trim().to_ascii_lowercase().starts_with("http://") {
                            program.module_findings.push(ModuleFindingIr {
                                rule: RuleId::InsecureHttpCargoDependency,
                                subject: format!("Cargo.toml:{dep_name}"),
                                detail: format!("Git dependency `{dep_name}` fetches over unencrypted `http://` ({git_url})."),
                                witness: format!("On-path MitM can inject malicious Rust code into `{dep_name}` during build."),
                                span: SourceSpan {
                                    file: path.to_path_buf(),
                                    line: find_line(dep_name),
                                    col: 1,
                                },
                            });
                        }
                    }
                    // Suspicious workspace-escaping path dependency (`WARD-CARGOPATHTRAV-154` / CWE-829)
                    if let Some(dep_path) = tbl.get("path").and_then(|v| v.as_str()) {
                        let dp = dep_path.trim();
                        if dp.starts_with("/tmp/") || dp.contains("../../../") {
                            program.module_findings.push(ModuleFindingIr {
                                rule: RuleId::SuspiciousCargoPathTraversal,
                                subject: format!("Cargo.toml:{dep_name}"),
                                detail: format!("Path dependency `{dep_name}` points outside workspace (`path = \"{dp}\"`)."),
                                witness: format!("External/temp path `{dp}` risks loading tampered dependency code."),
                                span: SourceSpan {
                                    file: path.to_path_buf(),
                                    line: find_line(dep_name),
                                    col: 1,
                                },
                            });
                        }
                    }
                }
                _ => {}
            }
        }
    }
}

fn is_ignored_dir(name: &str) -> bool {
    matches!(
        name,
        "target" | ".git" | "node_modules" | ".venv" | "dist" | "build" | "vendor"
    )
}

struct FileLoweringCtx<'a> {
    file: PathBuf,
    const_paths: &'a HashMap<String, String>,
    registry: &'a RuleRegistry,
    program: &'a mut ProgramIr,
    is_build_script: bool,
}

impl<'a> FileLoweringCtx<'a> {
    fn span_of<T: Spanned>(&self, node: &T) -> SourceSpan {
        let s = node.span().start();
        SourceSpan {
            file: self.file.clone(),
            line: s.line,
            col: s.column + 1,
        }
    }

    fn visit_items(&mut self, items: &[Item], mod_prefix: &str, in_test_mod: bool) {
        let phantom_only_structs = collect_phantom_only_generic_structs(items);
        for item in items {
            match item {
                Item::Mod(m) => {
                    let is_test = in_test_mod || has_test_attr(&m.attrs);
                    if let Some((_, ref sub)) = m.content {
                        let next = if mod_prefix.is_empty() {
                            m.ident.to_string()
                        } else {
                            format!("{mod_prefix}::{}", m.ident)
                        };
                        self.visit_items(sub, &next, is_test);
                    }
                }
                Item::Fn(f) => {
                    let is_test = in_test_mod || has_test_attr(&f.attrs);
                    self.lower_item_fn(f, mod_prefix, is_test);
                }
                Item::Impl(ItemImpl {
                    unsafety,
                    generics,
                    trait_,
                    self_ty,
                    items,
                    attrs,
                    ..
                }) => {
                    let is_test = in_test_mod || has_test_attr(attrs);
                    let ty_name = type_short_name(self_ty);
                    let trait_short_opt = trait_.as_ref().and_then(|(_, path, _)| {
                        path.segments.last().map(|s| s.ident.to_string())
                    });
                    // Detect unconstrained generic `unsafe impl<T> Send/Sync` missing `T: Send`/`T: Sync` bounds (`WARD-UNSAFESEND-066` / CWE-362)
                    if !is_test && unsafety.is_some() {
                        if let Some(ref trait_short) = trait_short_opt {
                            if matches!(trait_short.as_str(), "Send" | "Sync")
                                && has_unconstrained_send_sync_generic(generics)
                                && !phantom_only_structs.contains(&ty_name)
                            {
                                self.program.module_findings.push(ModuleFindingIr {
                                    rule: RuleId::UnsafeSendSyncImpl,
                                    subject: format!("unsafe impl {trait_short} for {ty_name}"),
                                    detail: format!("Generic `unsafe impl {trait_short} for {ty_name}` lacks `Send`/`Sync` bounds on its type parameter(s)."),
                                    witness: format!("Unconstrained generic `{trait_short}` allows sending non-thread-safe types (e.g. `Rc<T>` / `Cell<T>`) across threads (data-race UB)."),
                                    span: self.span_of(self_ty),
                                });
                            }
                        }
                    }
                    let is_framework_plumbing = matches!(
                        trait_short_opt.as_deref(),
                        Some("Decoder" | "Encoder" | "Service" | "Future" | "Stream" | "AsyncRead" | "AsyncWrite" | "Body" | "HttpBody")
                    );
                    let is_drop_impl = trait_short_opt.as_deref() == Some("Drop");
                    let next = if mod_prefix.is_empty() {
                        ty_name
                    } else {
                        format!("{mod_prefix}::{ty_name}")
                    };
                    for ii in items {
                        if let syn::ImplItem::Fn(m) = ii {
                            let m_test = is_test || has_test_attr(&m.attrs);
                            self.lower_fn_parts_ex(
                                &m.sig.ident.to_string(),
                                &next,
                                &m.attrs,
                                &m.sig,
                                &m.block,
                                m_test,
                                is_framework_plumbing,
                                is_drop_impl,
                                self.span_of(&m.sig.ident),
                            );
                        }
                    }
                }
                Item::Struct(st) if !in_test_mod && !has_test_attr(&st.attrs) => {
                    self.check_debug_secret_struct(st, mod_prefix);
                    self.check_unzeroized_key_struct(st, mod_prefix);
                }
                Item::Const(c) if !in_test_mod && !has_test_attr(&c.attrs) => {
                    self.check_hardcoded_secret_expr(&c.ident.to_string(), &c.expr);
                }
                Item::Static(st) if !in_test_mod && !has_test_attr(&st.attrs) => {
                    if matches!(st.mutability, syn::StaticMutability::Mut(_)) {
                        self.program.module_findings.push(ModuleFindingIr {
                            rule: RuleId::MutableStaticGlobalUb,
                            subject: st.ident.to_string(),
                            detail: format!("Mutable global `static mut {}` declared outside tests.", st.ident),
                            witness: "Concurrent reads/writes to `static mut` cause aliased mutable references (UB) and data races.".into(),
                            span: self.span_of(&st.ident),
                        });
                    }
                    self.check_hardcoded_secret_expr(&st.ident.to_string(), &st.expr);
                }
                _ => {}
            }
        }
    }

    fn check_debug_secret_struct(&mut self, st: &syn::ItemStruct, mod_prefix: &str) {
        if !has_derive_debug(&st.attrs) {
            return;
        }
        let syn::Fields::Named(ref fields) = st.fields else {
            return;
        };
        let struct_name = if mod_prefix.is_empty() {
            st.ident.to_string()
        } else {
            format!("{mod_prefix}::{}", st.ident)
        };
        for field in &fields.named {
            let Some(ref ident) = field.ident else {
                continue;
            };
            let fname = ident.to_string();
            let ty_str = type_to_compact_string(&field.ty);
            if is_redacted_secret_wrapper(&ty_str) {
                continue;
            }
            if is_struct_secret_field(&fname) {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::DebugDeriveOnSecretStruct,
                    subject: format!("{struct_name}.{fname}"),
                    detail: format!(
                        "`#[derive(Debug)]` on `{struct_name}` exposes sensitive field `{fname}` (`{ty_str}`) in debug logs."
                    ),
                    witness: format!(
                        "Logging `{struct_name}` with `{{:?}}` prints `{fname}` in cleartext."
                    ),
                    span: self.span_of(ident),
                });
            }
        }
    }

    fn check_unzeroized_key_struct(&mut self, st: &syn::ItemStruct, mod_prefix: &str) {
        if has_derive_zeroize(&st.attrs) {
            return;
        }
        let syn::Fields::Named(ref fields) = st.fields else {
            return;
        };
        let struct_name = if mod_prefix.is_empty() {
            st.ident.to_string()
        } else {
            format!("{mod_prefix}::{}", st.ident)
        };
        for field in &fields.named {
            let Some(ref ident) = field.ident else {
                continue;
            };
            let fname = ident.to_string();
            let ty_str = type_to_compact_string(&field.ty);
            let ty_l = ty_str.to_ascii_lowercase();
            if ty_l.contains("zeroizing")
                || ty_l.contains("secretbox")
                || ty_l.contains("secretstring")
                || ty_l.contains("secret<")
            {
                continue;
            }
            let is_raw_buf = ty_str.contains("[u8")
                || ty_str == "Vec<u8>"
                || ty_str == "String"
                || ty_str.ends_with("::Vec<u8>");
            if is_raw_buf && is_key_material_field(&fname) {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::UnzeroizedKeyMaterial,
                    subject: format!("{struct_name}.{fname}"),
                    detail: format!(
                        "Cryptographic key struct `{struct_name}` stores raw key material in `{fname}: {ty_str}` without `#[derive(Zeroize, ZeroizeOnDrop)]` or `Zeroizing<...>`."
                    ),
                    witness: format!(
                        "Raw key bytes in `{struct_name}.{fname}` remain in freed heap/stack memory after drop."
                    ),
                    span: self.span_of(ident),
                });
            }
        }
    }

    fn check_hardcoded_secret_expr(&mut self, ident_name: &str, expr: &Expr) {
        if let Expr::Lit(ExprLit {
            lit: Lit::Str(ls), ..
        }) = expr
        {
            let val = ls.value();
            if let Some(kind) = self.registry.detect_secret_literal(ident_name, &val) {
                let preview = if val.len() > 14 {
                    format!("{}...", &val[..10])
                } else {
                    "***".into()
                };
                self.program.hardcoded_secrets.push(HardcodedSecretIr {
                    kind,
                    snippet: format!("{ident_name} = \"{preview}\""),
                    span: self.span_of(ls),
                });
            } else if let Some(kind) = self.registry.detect_db_uri_password(&val) {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::HardcodedDbUriPassword,
                    subject: ident_name.to_string(),
                    detail: format!("{kind} hardcoded in `{ident_name}`."),
                    witness: format!("Static credentials embedded inside connection URI `{ident_name}`."),
                    span: self.span_of(ls),
                });
            }
        }
    }

    fn lower_item_fn(&mut self, f: &ItemFn, mod_prefix: &str, is_test: bool) {
        let name = f.sig.ident.to_string();
        // Extract Actix/Rocket attribute routes (e.g. `#[post("/api/users")]`)
        if !is_test {
            for attr in &f.attrs {
                if let Some((method, path)) = parse_route_attribute(attr) {
                    self.program.routes.push(RouteIr {
                        method,
                        path,
                        handler_symbol: name.clone(),
                        middleware_auth: false,
                        middleware_csrf: false,
                        middleware_rate_limit: false,
                        span: self.span_of(attr),
                    });
                }
            }
        }
        self.lower_fn_parts(
            &name,
            mod_prefix,
            &f.attrs,
            &f.sig,
            &f.block,
            is_test,
            self.span_of(&f.sig.ident),
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_fn_parts(
        &mut self,
        name: &str,
        mod_prefix: &str,
        attrs: &[Attribute],
        sig: &syn::Signature,
        block: &Block,
        is_test: bool,
        span: SourceSpan,
    ) {
        self.lower_fn_parts_ex(name, mod_prefix, attrs, sig, block, is_test, false, false, span);
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_fn_parts_ex(
        &mut self,
        name: &str,
        mod_prefix: &str,
        attrs: &[Attribute],
        sig: &syn::Signature,
        block: &Block,
        is_test: bool,
        is_framework_plumbing: bool,
        is_drop_impl: bool,
        span: SourceSpan,
    ) {
        let qualified_name = if mod_prefix.is_empty() {
            name.to_string()
        } else {
            format!("{mod_prefix}::{name}")
        };
        let is_async = sig.asyncness.is_some();
        let is_extern_c = sig.abi.as_ref().map(|a| {
            a.name
                .as_ref()
                .map(|n| n.value().starts_with('C'))
                .unwrap_or(true)
        }).unwrap_or(false);
        let is_proc_macro = has_proc_macro_attr(attrs);
        let is_mcp_tool = has_mcp_tool_attr(attrs)
            || name.to_ascii_lowercase().starts_with("mcp_tool_")
            || name.to_ascii_lowercase() == "handle_mcp_tool";
        let fn_l = name.to_ascii_lowercase();
        let is_agent_fetcher = is_mcp_tool
            || fn_l.contains("agent_fetch")
            || fn_l.contains("rag_fetch")
            || fn_l.contains("fetch_tool")
            || fn_l.contains("crawl_tool");

        let mut builder = CfgBuilder::new(self.file.clone(), self.const_paths, self.registry);
        let entry = builder.new_block();
        let mut params = Vec::new();
        let mut is_handler_like = is_mcp_tool;
        let mut has_auth_extractor = false;
        let mut has_ws_upgrade = false;
        let mut is_tonic_grpc_mutating = false;

        for arg in &sig.inputs {
            if let FnArg::Typed(pt) = arg {
                let ty_str = type_to_compact_string(&pt.ty);
                let bound_vars = collect_pat_idents(&pt.pat);
                for v in &bound_vars {
                    params.push(v.clone());
                }
                if ty_str.contains("tonic::Request<")
                    && (fn_l.starts_with("create_")
                        || fn_l.starts_with("delete_")
                        || fn_l.starts_with("update_")
                        || fn_l.starts_with("set_")
                        || fn_l.starts_with("admin_")
                        || fn_l.starts_with("revoke_"))
                {
                    is_tonic_grpc_mutating = true;
                }
                if ty_str.contains("WebSocketUpgrade") {
                    has_ws_upgrade = true;
                    is_handler_like = true;
                }
                if ty_str.contains("Query<") {
                    for v in &bound_vars {
                        builder.query_vars.insert(v.clone());
                    }
                }
                if ty_str.contains("Path<") {
                    builder.has_path_extractor = true;
                }
                if ty_str.contains("Json<") || ty_str.contains("Form<") {
                    for v in &bound_vars {
                        builder.json_vars.insert(v.clone());
                    }
                }
                if ty_str.contains("CookieJar")
                    || ty_str.contains("SignedCookieJar")
                    || ty_str.contains("PrivateCookieJar")
                    || ty_str == "Cookies"
                {
                    builder.uses_cookie_auth = true;
                    is_handler_like = true;
                }
                if self.registry.is_auth_extractor_type(&ty_str.to_ascii_lowercase()) {
                    has_auth_extractor = true;
                    is_handler_like = true;
                }
                if !is_framework_plumbing && is_web_source_type(&ty_str, is_async) {
                    is_handler_like = true;
                    for v in &bound_vars {
                        builder.push_stmt(
                            entry,
                            IrStmt::TaintSource {
                                var: v.clone(),
                                mask: TaintMask::ALL_INPUT,
                                label: format!("HTTP extractor `{ty_str}`"),
                                span: self.span_of(pt),
                            },
                        );
                    }
                } else if is_mcp_tool && !ty_str.contains("State") && !ty_str.contains("Context") {
                    for v in &bound_vars {
                        builder.push_stmt(
                            entry,
                            IrStmt::TaintSource {
                                var: v.clone(),
                                mask: TaintMask::ALL_INPUT.union(TaintMask::MCP_TOOL),
                                label: format!("MCP tool argument `{v}: {ty_str}`"),
                                span: self.span_of(pt),
                            },
                        );
                    }
                } else {
                    // Tag parameters that represent cryptographic secrets/HMACs/tokens
                    for v in &bound_vars {
                        if is_secret_var_name(v) {
                            builder.push_stmt(
                                entry,
                                IrStmt::SecretSource {
                                    var: v.clone(),
                                    label: format!("secret parameter `{v}`"),
                                    span: self.span_of(pt),
                                },
                            );
                        }
                    }
                }
            }
        }

        // Lower function body into CFG blocks + extract Axum routes & secrets
        builder.fn_name = name.to_string();
        builder.is_handler_like = is_handler_like;
        builder.is_test = is_test;
        builder.is_async = is_async;
        builder.is_extern_c = is_extern_c;
        builder.is_mcp_tool = is_mcp_tool;
        builder.is_agent_fetcher = is_agent_fetcher;
        builder.is_proc_macro = is_proc_macro;
        builder.is_drop_impl = is_drop_impl && name == "drop";
        builder.is_build_script = self.is_build_script;
        let _exit = builder.lower_block(entry, block);

        // Post-function structural checks (zero-FP whole-body guards!)
        if !is_test {
            // 1. WebSocket upgrade missing Origin header (`WARD-WSORIG-062`)
            if has_ws_upgrade && !builder.saw_origin_check {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::WebSocketOriginMissing,
                    subject: qualified_name.clone(),
                    detail: format!("WebSocket handler `{qualified_name}` accepts `WebSocketUpgrade` without checking the `Origin` header."),
                    witness: "Cross-site attacker page can establish an authenticated WebSocket session (CSWSH).".into(),
                    span: span.clone(),
                });
            }
            // 2. Mutating Tonic gRPC RPC handler without `.metadata()` or auth helper (`WARD-GRPCAUTH-103`)
            if is_tonic_grpc_mutating && !builder.saw_grpc_auth {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::UnauthenticatedGrpcHandler,
                    subject: qualified_name.clone(),
                    detail: format!("Mutating Tonic gRPC method `{qualified_name}` lacks `.metadata()` authentication or auth helper."),
                    witness: format!("Unauthenticated gRPC call invokes `{qualified_name}` directly."),
                    span: span.clone(),
                });
            }
            // 3. OAuth2 `exchange_code` callback without CSRF `state` / PKCE verifier (`WARD-OAUTHSTATE-111`)
            if builder.saw_oauth_exchange && !builder.saw_oauth_state_or_pkce {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::OAuthMissingStateOrPkce,
                    subject: qualified_name.clone(),
                    detail: format!("OAuth2 callback `{qualified_name}` calls `exchange_code` without verifying CSRF `state` or PKCE verifier."),
                    witness: "Login CSRF or authorization-code interception bypasses OAuth2 flow integrity.".into(),
                    span: span.clone(),
                });
            }
            // 4. Custom `verify_server_cert` returning `ServerCertVerified::assertion()` unconditionally (`WARD-X509NOEXPIRY-144`)
            if name == "verify_server_cert"
                && builder.saw_cert_verified_assertion
                && !builder.saw_real_x509_verify
            {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::X509SkipValidityCheck,
                    subject: qualified_name.clone(),
                    detail: format!("Custom TLS verifier `{qualified_name}` returns `ServerCertVerified::assertion()` without verifying certificate chain or validity."),
                    witness: "Self-signed, expired or spoofed server certificates pass TLS handshake unconditionally.".into(),
                    span: span.clone(),
                });
            }
            // 5. Untrusted `wasmtime::Module::new` / `Engine` without fuel or epoch interruption (`WARD-WASMNOFUEL-145`)
            if builder.saw_wasm_module_load && !builder.saw_wasm_fuel_or_epoch {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::WasmUnboundedExecution,
                    subject: qualified_name.clone(),
                    detail: format!("`{qualified_name}` loads a WASM module without enabling `consume_fuel(true)` or `epoch_interruption(true)`."),
                    witness: "Untrusted WASM guest infinite loop permanently starves host CPU threads.".into(),
                    span: span.clone(),
                });
            }
        }

        if !is_test {
            self.program.routes.extend(builder.discovered_routes);
            self.program
                .hardcoded_secrets
                .extend(builder.hardcoded_secrets);
        }

        let uses_cookie_auth = builder.uses_cookie_auth && !builder.saw_bearer_auth;
        let has_csrf_guard = builder.saw_origin_check;

        self.program.functions.push(FunctionIr {
            name: name.to_string(),
            qualified_name,
            file: self.file.clone(),
            span,
            params,
            is_handler_like,
            is_test,
            has_auth_extractor,
            uses_cookie_auth,
            has_csrf_guard,
            has_rate_limit: builder.saw_rate_limit,
            verifies_password_or_otp: builder.saw_password_or_otp_verify,
            entry,
            blocks: builder.blocks,
            edges: builder.edges,
        });
    }
}

struct CfgBuilder<'a> {
    file: PathBuf,
    const_paths: &'a HashMap<String, String>,
    registry: &'a RuleRegistry,
    fn_name: String,
    blocks: Vec<BasicBlock>,
    edges: Vec<(BlockId, BlockId, EdgeKind)>,
    discovered_routes: Vec<RouteIr>,
    hardcoded_secrets: Vec<HardcodedSecretIr>,
    query_vars: HashSet<String>,
    json_vars: HashSet<String>,
    host_header_vars: HashSet<String>,
    xff_vars: HashSet<String>,
    narrowed_vars: HashSet<String>,
    uninit_vars: HashSet<String>,
    reclaimed_ptrs: HashSet<String>,
    used_aead_nonces: HashSet<String>,
    has_path_extractor: bool,
    uses_cookie_auth: bool,
    saw_bearer_auth: bool,
    saw_origin_check: bool,
    saw_symlink_check: bool,
    is_handler_like: bool,
    is_test: bool,
    is_async: bool,
    is_extern_c: bool,
    is_mcp_tool: bool,
    is_agent_fetcher: bool,
    is_proc_macro: bool,
    is_drop_impl: bool,
    is_build_script: bool,
    in_unsafe: bool,
    in_catch_unwind: bool,
    in_loop: bool,
    in_predicate_arg: bool,
    saw_grpc_auth: bool,
    saw_oauth_exchange: bool,
    saw_oauth_state_or_pkce: bool,
    saw_cert_verified_assertion: bool,
    saw_real_x509_verify: bool,
    saw_wasm_module_load: bool,
    saw_wasm_fuel_or_epoch: bool,
    saw_rate_limit: bool,
    saw_password_or_otp_verify: bool,
    saw_semaphore_or_joinset: bool,
    saw_human_approval: bool,
    active_std_mutex_guard: Option<String>,
    active_std_rwlock_guard: Option<String>,
    active_rwlock_readers: HashMap<String, String>,
}

impl<'a> CfgBuilder<'a> {
    fn new(
        file: PathBuf,
        const_paths: &'a HashMap<String, String>,
        registry: &'a RuleRegistry,
    ) -> Self {
        Self {
            file,
            const_paths,
            registry,
            fn_name: String::new(),
            blocks: Vec::new(),
            edges: Vec::new(),
            discovered_routes: Vec::new(),
            hardcoded_secrets: Vec::new(),
            query_vars: HashSet::new(),
            json_vars: HashSet::new(),
            host_header_vars: HashSet::new(),
            xff_vars: HashSet::new(),
            narrowed_vars: HashSet::new(),
            uninit_vars: HashSet::new(),
            reclaimed_ptrs: HashSet::new(),
            used_aead_nonces: HashSet::new(),
            has_path_extractor: false,
            uses_cookie_auth: false,
            saw_bearer_auth: false,
            saw_origin_check: false,
            saw_symlink_check: false,
            is_handler_like: false,
            is_test: false,
            is_async: false,
            is_extern_c: false,
            is_mcp_tool: false,
            is_agent_fetcher: false,
            is_proc_macro: false,
            is_drop_impl: false,
            is_build_script: false,
            in_unsafe: false,
            in_catch_unwind: false,
            in_loop: false,
            in_predicate_arg: false,
            saw_grpc_auth: false,
            saw_oauth_exchange: false,
            saw_oauth_state_or_pkce: false,
            saw_cert_verified_assertion: false,
            saw_real_x509_verify: false,
            saw_wasm_module_load: false,
            saw_wasm_fuel_or_epoch: false,
            saw_rate_limit: false,
            saw_password_or_otp_verify: false,
            saw_semaphore_or_joinset: false,
            saw_human_approval: false,
            active_std_mutex_guard: None,
            active_std_rwlock_guard: None,
            active_rwlock_readers: HashMap::new(),
        }
    }

    fn span_of<T: Spanned>(&self, node: &T) -> SourceSpan {
        let s = node.span().start();
        SourceSpan {
            file: self.file.clone(),
            line: s.line,
            col: s.column + 1,
        }
    }

    fn new_block(&mut self) -> BlockId {
        let id = self.blocks.len();
        self.blocks.push(BasicBlock {
            id,
            stmts: Vec::new(),
            terminates: false,
        });
        id
    }

    fn push_stmt(&mut self, bid: BlockId, stmt: IrStmt) {
        if !self.blocks[bid].terminates {
            self.blocks[bid].stmts.push(stmt);
        }
    }

    fn add_edge(&mut self, from: BlockId, to: BlockId, kind: EdgeKind) {
        if !self.blocks[from].terminates {
            self.edges.push((from, to, kind));
        }
    }

    fn lower_block(&mut self, mut cur: BlockId, block: &Block) -> BlockId {
        let saved_guard = self.active_std_mutex_guard.clone();
        let saved_rw_guard = self.active_std_rwlock_guard.clone();
        let saved_rw_readers = self.active_rwlock_readers.clone();
        let len = block.stmts.len();
        for (idx, stmt) in block.stmts.iter().enumerate() {
            if self.blocks[cur].terminates {
                break;
            }
            let is_last = idx + 1 == len;
            match stmt {
                Stmt::Local(local) => {
                    let lhs_vars = collect_pat_idents(&local.pat);
                    if let Some(ref init) = local.init {
                        // Detect `let _ = mac.verify_slice(...)` discarding signature verification (`WARD-HMACIGNORE-094`)
                        if !self.is_test
                            && matches!(local.pat, Pat::Wild(_))
                            && expr_is_unchecked_sig_verify(&init.expr)
                        {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::IgnoredSignatureVerifyResult,
                                    detail: format!(
                                        "Cryptographic signature/MAC verification `{}` result explicitly discarded with `let _ =`.",
                                        compact_expr_snippet(&init.expr)
                                    ),
                                    witness: "Forged signatures or invalid HMAC tags silently pass without rejecting the request.".into(),
                                    span: self.span_of(local),
                                },
                            );
                        }
                        // Detect `let _ = verify_jwt(...).ok()` swallowing security verification error (`WARD-SILENTAUTHERR-133`)
                        if !self.is_test
                            && matches!(local.pat, Pat::Wild(_))
                            && expr_is_swallowed_security_ok(&init.expr)
                        {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::SwallowedSecurityVerifyErr,
                                    detail: format!(
                                        "Security verification error silently discarded via `.ok()` (`{}`).",
                                        compact_expr_snippet(&init.expr)
                                    ),
                                    witness: "Failed auth/signature check returns `None` and is silently ignored.".into(),
                                    span: self.span_of(local),
                                },
                            );
                        }
                        // First check for `let Some(x) = ... else { return ...; }`
                        if let Some((_, ref diverge_expr)) = init.diverge {
                            let diverge_bid = self.new_block();
                            let cont_bid = self.new_block();
                            let facts = extract_let_else_facts(&local.pat, &init.expr);
                            self.add_edge(cur, diverge_bid, EdgeKind::Unconditional);
                            let d_end = self.lower_expr(diverge_bid, diverge_expr);
                            self.blocks[d_end].terminates = true;
                            self.add_edge(cur, cont_bid, EdgeKind::RefineTrue(facts));
                            cur = cont_bid;
                        }
                        cur = self.lower_assignment(cur, &lhs_vars, &init.expr, self.span_of(local));
                    }
                }
                Stmt::Expr(expr, semi) => {
                    // Detect discarded signature/HMAC verify expression statement (`mac.verify_slice(...);`) (`WARD-HMACIGNORE-094`)
                    if !self.is_test && semi.is_some() && expr_is_unchecked_sig_verify(expr) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::IgnoredSignatureVerifyResult,
                                detail: format!(
                                    "Cryptographic signature/MAC verification `{}` return value is discarded.",
                                    compact_expr_snippet(expr)
                                ),
                                witness: "Failed cryptographic verification is ignored instead of returning an error.".into(),
                                span: self.span_of(expr),
                            },
                        );
                    }
                    if !self.is_test && semi.is_some() && expr_is_swallowed_security_ok(expr) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::SwallowedSecurityVerifyErr,
                                detail: format!(
                                    "Security verification error silently discarded via `.ok()` (`{}`).",
                                    compact_expr_snippet(expr)
                                ),
                                witness: "Failed auth/signature check is converted to `Option` and dropped.".into(),
                                span: self.span_of(expr),
                            },
                        );
                    }
                    cur = self.lower_expr(cur, expr);
                    if is_last && semi.is_none() {
                        let vars = collect_expr_idents(expr);
                        if !vars.is_empty() {
                            self.push_stmt(
                                cur,
                                IrStmt::Return {
                                    vars,
                                    span: self.span_of(expr),
                                },
                            );
                        }
                    }
                }
                Stmt::Macro(m) => {
                    self.inspect_macro(cur, &m.mac);
                }
                Stmt::Item(_) => {}
            }
        }
        self.active_std_mutex_guard = saved_guard;
        self.active_std_rwlock_guard = saved_rw_guard;
        self.active_rwlock_readers = saved_rw_readers;
        cur
    }

    fn lower_assignment(
        &mut self,
        mut cur: BlockId,
        lhs_vars: &[String],
        rhs: &Expr,
        span: SourceSpan,
    ) -> BlockId {
        // Check for hardcoded secrets & DB URI passwords in local `let secret = "..."`
        if !self.is_test && lhs_vars.len() == 1 {
            if let Expr::Lit(ExprLit {
                lit: Lit::Str(ls), ..
            }) = rhs
            {
                let val = ls.value();
                if let Some(kind) = self.registry.detect_secret_literal(&lhs_vars[0], &val) {
                    let preview = if val.len() > 14 {
                        format!("{}...", &val[..10])
                    } else {
                        "***".into()
                    };
                    self.hardcoded_secrets.push(HardcodedSecretIr {
                        kind,
                        snippet: format!("{} = \"{preview}\"", lhs_vars[0]),
                        span: self.span_of(ls),
                    });
                } else if let Some(kind) = self.registry.detect_db_uri_password(&val) {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::HardcodedDbUriPassword,
                            detail: format!("{kind} hardcoded in `{}`.", lhs_vars[0]),
                            witness: format!(
                                "Static credentials embedded inside connection URI `{}`.",
                                lhs_vars[0]
                            ),
                            span: self.span_of(ls),
                        },
                    );
                }
            }
        }

        // Detect `let ptr = CString::new(...).unwrap().as_ptr();` immediate use-after-free (`WARD-CSTRUAF-038` / CWE-416)
        // Note: Passing `CString::new(s)?.as_ptr()` directly as an FFI call argument is sound because Rust keeps
        // the temporary alive until the end of the enclosing statement; UAF occurs when bound to a variable!
        if !self.is_test && lhs_vars.len() == 1 {
            let rhs_txt = compact_expr_snippet(rhs);
            if rhs_txt.contains("CString::new(") && rhs_txt.ends_with(".as_ptr()") {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::CStringUseAfterFree,
                        detail: format!(
                            "Temporary `CString::new(...)` dropped at end of `let {} = ...;` statement, yielding a dangling FFI pointer.",
                            lhs_vars[0]
                        ),
                        witness: format!(
                            "Using `{}` after `let {} = CString::new(...).as_ptr();` causes immediate use-after-free UB.",
                            lhs_vars[0], lhs_vars[0]
                        ),
                        span: span.clone(),
                    },
                );
            }
        }

        // Track `std::sync::Mutex::lock()` and `std::sync::RwLock::read/write()` guard acquisition
        if !self.is_test && lhs_vars.len() == 1 {
            if self.is_async && expr_returns_live_sync_mutex_guard(rhs) {
                self.active_std_mutex_guard = Some(lhs_vars[0].clone());
            }
            if let Some((is_write, rw_recv)) = expr_returns_live_sync_rwlock_guard(rhs) {
                if self.is_async {
                    self.active_std_rwlock_guard = Some(lhs_vars[0].clone());
                }
                if is_write {
                    if self.active_rwlock_readers.values().any(|r| r == &rw_recv) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::RwLockSelfDeadlock,
                                detail: format!(
                                    "`.write()` acquired on `RwLock` `{rw_recv}` while a `.read()` guard on `{rw_recv}` is still live in the same scope."
                                ),
                                witness: format!(
                                    "Thread holding `{rw_recv}.read()` blocks forever waiting to acquire `{rw_recv}.write()`."
                                ),
                                span: span.clone(),
                            },
                        );
                    }
                } else {
                    self.active_rwlock_readers.insert(lhs_vars[0].clone(), rw_recv);
                }
            }
        }

        // Track system prompt interpolation (`let system_prompt = format!("... {}", tainted)`)
        if !self.is_test && lhs_vars.len() == 1 && expr_is_dynamic_format(rhs) {
            let lhs_l = lhs_vars[0].to_ascii_lowercase();
            if lhs_l.contains("system_prompt") || lhs_l == "sys_prompt" {
                let vars = collect_expr_idents(rhs);
                if !vars.is_empty() {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::SystemPromptInjection,
                            sink_name: format!("system prompt `{}`", lhs_vars[0]),
                            arg_vars: vars.clone(),
                            statically_safe_reason: None,
                            span: span.clone(),
                        },
                    );
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::RagUntrustedContextInSystemPrompt,
                            sink_name: format!("RAG -> system prompt `{}`", lhs_vars[0]),
                            arg_vars: vars,
                            statically_safe_reason: None,
                            span: span.clone(),
                        },
                    );
                }
            }
        }

        // Track Host header, X-Forwarded-For, Cookie/Bearer headers, MaybeUninit, and narrowing casts
        if !self.is_test && lhs_vars.len() == 1 {
            let lhs = &lhs_vars[0];
            let rhs_l = compact_expr_snippet(rhs).to_ascii_lowercase();
            if rhs_l.contains("headers.get(\"host\")") || rhs_l.contains("headers.get(host)") {
                self.host_header_vars.insert(lhs.clone());
            }
            if rhs_l.contains("x-forwarded-for")
                || rhs_l.contains("x-real-ip")
                || rhs_l.contains("cf-connecting-ip")
                || rhs_l.contains("true-client-ip")
            {
                self.xff_vars.insert(lhs.clone());
            }
            if rhs_l.contains("origin") || rhs_l.contains("sec-fetch-site") || rhs_l.contains("csrf") {
                self.saw_origin_check = true;
            }
            if rhs_l.contains("headers.get(\"authorization\")") || rhs_l.contains("header::authorization") {
                self.saw_bearer_auth = true;
            }
            if rhs_l.contains("maybeuninit::uninit(") {
                self.uninit_vars.insert(lhs.clone());
            } else {
                self.uninit_vars.remove(lhs);
            }
            self.reclaimed_ptrs.remove(lhs);
            if expr_is_narrowing_cast(rhs) && !rhs_l.contains("clamp") && !rhs_l.contains(".min(") {
                self.narrowed_vars.insert(lhs.clone());
            } else {
                self.narrowed_vars.remove(lhs);
            }
        }

        // First lower subexpressions inside RHS so sinks/branches/routers are recorded
        cur = self.lower_expr(cur, rhs);

        let rhs_vars = collect_expr_idents(rhs);
        let is_dyn = expr_is_dynamic_format(rhs);
        let callee = expr_primary_callee(rhs);
        let (sanitizes, guard_note) = infer_expr_sanitization(rhs, self.registry);

        for lhs in lhs_vars {
            if is_secret_var_name(lhs) && !expr_is_binary_magic_header(rhs) {
                self.push_stmt(
                    cur,
                    IrStmt::SecretSource {
                        var: lhs.clone(),
                        label: format!("secret binding `{lhs}`"),
                        span: span.clone(),
                    },
                );
            }
            // Archive entry name extraction (`zip_file.name()`, `tar_entry.path()`) introduces Zip Slip taint
            if expr_is_archive_entry_name(rhs, &self.fn_name) {
                self.push_stmt(
                    cur,
                    IrStmt::TaintSource {
                        var: lhs.clone(),
                        mask: TaintMask::ZIP,
                        label: "archive entry path (`zip/tar` entry without `enclosed_name()`)".into(),
                        span: span.clone(),
                    },
                );
                continue;
            }
            // Non-CSPRNG assigned directly into a security-sensitive binding
            if !self.is_test && is_security_rng_context(lhs, &self.fn_name) && expr_is_weak_prng(rhs) {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::InsecurePrng,
                        detail: format!(
                            "Non-cryptographic PRNG assigned to security-sensitive binding `{lhs}`."
                        ),
                        witness: format!(
                            "Predictable PRNG output used for `{lhs}` allows offline token/key prediction."
                        ),
                        span: span.clone(),
                    },
                );
            }
            // Special check: `std::env::args()` introduces untrusted input (CLI file paths are intentional in local CLIs,
            // so exclude PATH from CLI args while keeping SQLi/CMD/SSRF/REDIRECT checks active).
            if expr_is_env_args(rhs) {
                self.push_stmt(
                    cur,
                    IrStmt::TaintSource {
                        var: lhs.clone(),
                        mask: TaintMask::ALL_INPUT.difference(TaintMask::PATH),
                        label: "CLI argument (`std::env::args`)".into(),
                        span: span.clone(),
                    },
                );
                continue;
            }
            self.push_stmt(
                cur,
                IrStmt::Assign {
                    lhs: lhs.clone(),
                    rhs_vars: rhs_vars.clone(),
                    callee: callee.clone(),
                    is_dynamic_format: is_dyn,
                    sanitizes,
                    guard_note: guard_note.clone(),
                    span: span.clone(),
                },
            );
            // Track LLM / agent model output taint (`TaintMask::LLM_OUT`) and RAG document taint (`TaintMask::RAG`)
            if !self.is_test && expr_is_llm_output(lhs, rhs) {
                self.push_stmt(
                    cur,
                    IrStmt::TaintSource {
                        var: lhs.clone(),
                        mask: TaintMask::LLM_OUT,
                        label: format!("untrusted LLM/agent output `{lhs}`"),
                        span: span.clone(),
                    },
                );
            }
            if !self.is_test && expr_is_rag_document(lhs, rhs) {
                self.push_stmt(
                    cur,
                    IrStmt::TaintSource {
                        var: lhs.clone(),
                        mask: TaintMask::RAG,
                        label: format!("external RAG/retrieved document `{lhs}`"),
                        span: span.clone(),
                    },
                );
            }
        }
        cur
    }

    fn lower_expr(&mut self, mut cur: BlockId, expr: &Expr) -> BlockId {
        if self.blocks[cur].terminates {
            return cur;
        }
        match expr {
            Expr::Block(eb) => self.lower_block(cur, &eb.block),
            Expr::Async(ea) => self.lower_block(cur, &ea.block),
            Expr::Unsafe(eu) => {
                let prev = self.in_unsafe;
                self.in_unsafe = true;
                let out = self.lower_block(cur, &eu.block);
                self.in_unsafe = prev;
                out
            }
            Expr::If(ExprIf {
                cond,
                then_branch,
                else_branch,
                ..
            }) => {
                cur = self.lower_expr(cur, cond);
                // Detect spoofable X-Forwarded-For / X-Real-IP auth/allowlist check (`WARD-XFFSPOOF-090`)
                if !self.is_test && !self.xff_vars.is_empty() {
                    let cond_vars = collect_expr_idents(cond);
                    let cond_l = compact_expr_snippet(cond).to_ascii_lowercase();
                    let uses_xff = cond_vars.iter().any(|v| self.xff_vars.contains(v));
                    let looks_like_ip_auth = cond_l.contains("127.0.0.1")
                        || cond_l.contains("::1")
                        || cond_l.contains("\"10.")
                        || cond_l.contains("\"192.168.")
                        || cond_l.contains("allowlist")
                        || cond_l.contains("whitelist")
                        || cond_l.contains("admin_ip")
                        || cond_l.contains("trusted_ip")
                        || cond_l.contains("allowed_ip")
                        || cond_l.contains("is_loopback");
                    if uses_xff && looks_like_ip_auth {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::HeaderIpAuthSpoofing,
                                detail: format!(
                                    "Authorization/allowlist condition `{}` trusts spoofable forwarded-IP header.",
                                    compact_expr_snippet(cond)
                                ),
                                witness: "Attacker injects `X-Forwarded-For: 127.0.0.1` to bypass IP allowlist.".into(),
                                span: self.span_of(cond),
                            },
                        );
                    }
                }
                // Detect filesystem TOCTOU (`if path.exists() { fs::write/File::create }` -> `WARD-TOCTOU-064`)
                if !self.is_test
                    && expr_calls_method(cond, "exists")
                    && block_calls_fs_mutation(then_branch)
                {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::FilesystemToctou,
                            detail: "Check-then-use `.exists()` before file creation/write/removal introduces a TOCTOU race.".into(),
                            witness: "Attacker can swap target path with a symlink between `.exists()` and filesystem write.".into(),
                            span: self.span_of(cond),
                        },
                    );
                }
                let (true_facts, false_facts) = extract_condition_guards(cond);

                let then_bid = self.new_block();
                let merge_bid = self.new_block();

                let saved_reclaimed = self.reclaimed_ptrs.clone();
                let saved_nonces = self.used_aead_nonces.clone();
                let saved_uninit = self.uninit_vars.clone();

                self.add_edge(cur, then_bid, EdgeKind::RefineTrue(true_facts));
                let then_end = self.lower_block(then_bid, then_branch);
                if !self.blocks[then_end].terminates {
                    self.add_edge(then_end, merge_bid, EdgeKind::Unconditional);
                }

                if let Some((_, else_expr)) = else_branch {
                    let then_reclaimed = self.reclaimed_ptrs.clone();
                    let then_nonces = self.used_aead_nonces.clone();
                    self.reclaimed_ptrs = saved_reclaimed;
                    self.used_aead_nonces = saved_nonces;
                    self.uninit_vars = saved_uninit;

                    let else_bid = self.new_block();
                    self.add_edge(cur, else_bid, EdgeKind::RefineFalse(false_facts));
                    let else_end = self.lower_expr(else_bid, else_expr);
                    if !self.blocks[else_end].terminates {
                        self.add_edge(else_end, merge_bid, EdgeKind::Unconditional);
                    }
                    if self.blocks[then_end].terminates && self.blocks[else_end].terminates {
                        self.blocks[merge_bid].terminates = true;
                    }
                    // Retain only pointers/nonces consumed on BOTH non-terminating branches
                    if !self.blocks[then_end].terminates && !self.blocks[else_end].terminates {
                        self.reclaimed_ptrs = self
                            .reclaimed_ptrs
                            .intersection(&then_reclaimed)
                            .cloned()
                            .collect();
                        self.used_aead_nonces = self
                            .used_aead_nonces
                            .intersection(&then_nonces)
                            .cloned()
                            .collect();
                    } else if self.blocks[else_end].terminates {
                        self.reclaimed_ptrs = then_reclaimed;
                        self.used_aead_nonces = then_nonces;
                    }
                } else {
                    self.reclaimed_ptrs = saved_reclaimed;
                    self.used_aead_nonces = saved_nonces;
                    self.add_edge(cur, merge_bid, EdgeKind::RefineFalse(false_facts));
                }
                merge_bid
            }
            Expr::Match(ExprMatch { expr: scrut, arms, .. }) => {
                cur = self.lower_expr(cur, scrut);
                let merge_bid = self.new_block();
                let mut all_term = !arms.is_empty();
                let saved_reclaimed = self.reclaimed_ptrs.clone();
                let saved_nonces = self.used_aead_nonces.clone();
                let saved_uninit = self.uninit_vars.clone();
                for arm in arms {
                    self.reclaimed_ptrs = saved_reclaimed.clone();
                    self.used_aead_nonces = saved_nonces.clone();
                    self.uninit_vars = saved_uninit.clone();
                    let arm_bid = self.new_block();
                    let arm_facts = extract_match_arm_facts(scrut, &arm.pat);
                    self.add_edge(cur, arm_bid, EdgeKind::RefineTrue(arm_facts));
                    let arm_end = self.lower_expr(arm_bid, &arm.body);
                    if !self.blocks[arm_end].terminates {
                        all_term = false;
                        self.add_edge(arm_end, merge_bid, EdgeKind::Unconditional);
                    }
                }
                self.reclaimed_ptrs = saved_reclaimed;
                self.used_aead_nonces = saved_nonces;
                self.uninit_vars = saved_uninit;
                if all_term {
                    self.blocks[merge_bid].terminates = true;
                }
                merge_bid
            }
            Expr::While(ew) => {
                cur = self.lower_expr(cur, &ew.cond);
                let body_bid = self.new_block();
                let exit_bid = self.new_block();
                self.add_edge(cur, body_bid, EdgeKind::Unconditional);
                self.add_edge(cur, exit_bid, EdgeKind::Unconditional);
                let prev_loop = self.in_loop;
                self.in_loop = true;
                let b_end = self.lower_block(body_bid, &ew.body);
                self.in_loop = prev_loop;
                self.add_edge(b_end, exit_bid, EdgeKind::Unconditional);
                exit_bid
            }
            Expr::ForLoop(ef) => {
                cur = self.lower_expr(cur, &ef.expr);
                let body_bid = self.new_block();
                let exit_bid = self.new_block();
                self.add_edge(cur, body_bid, EdgeKind::Unconditional);
                self.add_edge(cur, exit_bid, EdgeKind::Unconditional);
                // Propagate iterable taint into loop binding
                let lhs_vars = collect_pat_idents(&ef.pat);
                let rhs_vars = collect_expr_idents(&ef.expr);
                for v in lhs_vars {
                    self.push_stmt(
                        body_bid,
                        IrStmt::Assign {
                            lhs: v,
                            rhs_vars: rhs_vars.clone(),
                            callee: None,
                            is_dynamic_format: false,
                            sanitizes: TaintMask::EMPTY,
                            guard_note: None,
                            span: self.span_of(&ef.pat),
                        },
                    );
                }
                let prev_loop = self.in_loop;
                self.in_loop = true;
                let b_end = self.lower_block(body_bid, &ef.body);
                self.in_loop = prev_loop;
                self.add_edge(b_end, exit_bid, EdgeKind::Unconditional);
                exit_bid
            }
            Expr::Loop(el) => {
                // Detect unbounded async AI agent/tool loop without step/iteration cap (`WARD-AGENTLOOP-073`)
                if self.is_async && !self.is_test && block_is_unbounded_agent_loop(&el.body, &self.fn_name) {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::UnboundedAgentLoop,
                            detail: format!(
                                "Unbounded async agent/tool `loop` in `{}` lacks a maximum step or turn cap.",
                                self.fn_name
                            ),
                            witness: "Prompt injection or tool failure loops infinitely, causing unbounded LLM token spend and worker exhaustion.".into(),
                            span: self.span_of(el),
                        },
                    );
                }
                let body_bid = self.new_block();
                let exit_bid = self.new_block();
                self.add_edge(cur, body_bid, EdgeKind::Unconditional);
                let prev_loop = self.in_loop;
                self.in_loop = true;
                let b_end = self.lower_block(body_bid, &el.body);
                self.in_loop = prev_loop;
                self.add_edge(b_end, exit_bid, EdgeKind::Unconditional);
                exit_bid
            }
            Expr::Return(er) => {
                if let Some(ref inner) = er.expr {
                    cur = self.lower_expr(cur, inner);
                    let vars = collect_expr_idents(inner);
                    self.push_stmt(
                        cur,
                        IrStmt::Return {
                            vars,
                            span: self.span_of(er),
                        },
                    );
                }
                self.blocks[cur].terminates = true;
                cur
            }
            Expr::Try(et) => {
                // `expr?` — if `expr` is a call to a validator/auth helper, emit checked call
                cur = self.lower_expr(cur, &et.expr);
                if let Some((callee, args)) = extract_call_and_args(&et.expr) {
                    self.push_stmt(
                        cur,
                        IrStmt::Call {
                            callee: callee.clone(),
                            args: args.clone(),
                            checked_error: true,
                            span: self.span_of(et),
                        },
                    );
                    if let Some(fact) = infer_checked_call_guard(&callee, &args) {
                        self.push_stmt(
                            cur,
                            IrStmt::Guard {
                                fact,
                                span: self.span_of(et),
                            },
                        );
                    }
                }
                cur
            }
            Expr::Await(ea) => {
                if self.is_async && !self.is_test {
                    if let Some(ref g) = self.active_std_mutex_guard {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::StdMutexAcrossAwait,
                                detail: format!(
                                    "Synchronous `MutexGuard` `{g}` remains held across `.await` in `async fn`."
                                ),
                                witness: format!(
                                    "Holding `{g}` across `.await` can deadlock Tokio worker threads."
                                ),
                                span: self.span_of(ea),
                            },
                        );
                    }
                    if let Some(ref rg) = self.active_std_rwlock_guard {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::StdRwLockAcrossAwait,
                                detail: format!(
                                    "Synchronous `RwLock` guard `{rg}` remains held across `.await` in `async fn`."
                                ),
                                witness: format!(
                                    "Holding `{rg}` across `.await` blocks Tokio executor worker threads and risks deadlock."
                                ),
                                span: self.span_of(ea),
                            },
                        );
                    }
                }
                self.lower_expr(cur, &ea.base)
            }
            Expr::Reference(er) => {
                if er.mutability.is_some() {
                    for v in collect_expr_idents(&er.expr) {
                        self.uninit_vars.remove(&v);
                    }
                }
                self.lower_expr(cur, &er.expr)
            }
            Expr::Paren(ep) => self.lower_expr(cur, &ep.expr),
            Expr::Unary(eu) => {
                // Detect unaligned pointer cast deref `*(buf.as_ptr() as *const u64)` (`WARD-UNALIGNEDPTR-137`)
                if self.in_unsafe && !self.is_test && matches!(eu.op, syn::UnOp::Deref(_)) {
                    if expr_is_unaligned_wide_ptr_cast(&eu.expr) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::UnalignedPointerCastDeref,
                                detail: format!(
                                    "Unaligned byte pointer cast `{}` dereferenced directly inside `unsafe`.",
                                    compact_expr_snippet(&eu.expr)
                                ),
                                witness: "Dereferencing misaligned `*const u32`/`u64`/`usize` triggers immediate Rust UB.".into(),
                                span: self.span_of(eu),
                            },
                        );
                    }
                    let vars = collect_expr_idents(&eu.expr);
                    let expr_txt = compact_expr_snippet(&eu.expr).to_ascii_lowercase();
                    if !vars.is_empty() && (expr_txt.contains("ptr") || expr_txt.contains("raw")) {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::UnsafeNullPtrDeref,
                                sink_name: format!("unsafe *{}", compact_expr_snippet(&eu.expr)),
                                arg_vars: vars,
                                statically_safe_reason: None,
                                span: self.span_of(eu),
                            },
                        );
                    }
                }
                self.lower_expr(cur, &eu.expr)
            }
            Expr::Field(ef) => {
                // Detect sensitive credential accepted via URL `Query<...>` (`WARD-QUERYSECRET-069` / CWE-598)
                if self.is_handler_like && !self.is_test {
                    if let syn::Member::Named(ref field_id) = ef.member {
                        let f_l = field_id.to_string().to_ascii_lowercase();
                        if matches!(
                            f_l.as_str(),
                            "password" | "passwd" | "api_key" | "access_token" | "client_secret" | "secret_key"
                        ) {
                            let base_vars = collect_expr_idents(&ef.base);
                            if base_vars.iter().any(|b| self.query_vars.contains(b)) {
                                self.push_stmt(
                                    cur,
                                    IrStmt::ConfigFinding {
                                        rule: RuleId::SecretInQueryParam,
                                        detail: format!("Sensitive credential field `.{f_l}` read from URL `Query<...>` extractor."),
                                        witness: format!("Query parameter `{f_l}` leaks in proxy, CDN and browser history logs."),
                                        span: self.span_of(ef),
                                    },
                                );
                            }
                        }
                    }
                }
                self.lower_expr(cur, &ef.base)
            }
            Expr::Cast(ec) => {
                // Detect non-NUL-terminated Rust `&str`/`String` passed via `.as_ptr() as *const c_char` (`WARD-NULTERM-081`)
                if !self.is_test && expr_is_ffi_non_nul_str_cast(ec) {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::FfiMissingNullTerminator,
                            detail: format!(
                                "Rust string pointer `{}` cast to C string pointer without `CString` NUL terminator.",
                                compact_expr_snippet(&ec.expr)
                            ),
                            witness: "C FFI reads past string buffer boundary until hitting a random 0 byte (buffer over-read / crash).".into(),
                            span: self.span_of(ec),
                        },
                    );
                }
                self.lower_expr(cur, &ec.expr)
            }
            Expr::Assign(ea) => {
                // Detect `validation.validate_exp = false` / `validation.validate_nbf = false`
                if !self.is_test {
                    let lhs_txt = compact_expr_snippet(&ea.left).to_ascii_lowercase();
                    let rhs_txt = compact_expr_snippet(&ea.right).to_ascii_lowercase();
                    if (lhs_txt.ends_with(".validate_exp") || lhs_txt.ends_with(".validate_nbf"))
                        && rhs_txt == "false"
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::JwtExpirationDisabled,
                                detail: format!("JWT `{lhs_txt} = false` disables token expiration/lifetime verification."),
                                witness: "Expired or stolen JWT tokens remain accepted indefinitely.".into(),
                                span: self.span_of(ea),
                            },
                        );
                    }
                    // Detect JWT symmetric + asymmetric algorithm confusion (`WARD-JWTALGCONFUSE-143`)
                    if lhs_txt.ends_with(".algorithms") {
                        let raw_rhs = expr_raw_tokens(&ea.right);
                        let has_hs = raw_rhs.contains("HS256") || raw_rhs.contains("HS384") || raw_rhs.contains("HS512");
                        let has_asym = raw_rhs.contains("RS256")
                            || raw_rhs.contains("RS384")
                            || raw_rhs.contains("RS512")
                            || raw_rhs.contains("ES256")
                            || raw_rhs.contains("ES384")
                            || raw_rhs.contains("EdDSA");
                        if has_hs && has_asym {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::JwtMultiAlgorithmConfusion,
                                    detail: "JWT validation accepts both symmetric (`HS*`) and asymmetric (`RS*`/`ES*`/`EdDSA`) algorithms.".into(),
                                    witness: "Attacker signs forged `HS256` token using the server's public RSA/EC key.".into(),
                                    span: self.span_of(ea),
                                },
                            );
                        }
                    }
                }
                let lhs = collect_expr_idents(&ea.left);
                self.lower_assignment(cur, &lhs, &ea.right, self.span_of(ea))
            }
            Expr::Binary(eb) => {
                cur = self.lower_expr(cur, &eb.left);
                cur = self.lower_expr(cur, &eb.right);
                // Detect untrusted divisor (`a / tainted`, `a % tainted`) in handlers (`WARD-DIVZERO-067` / CWE-369)
                if self.is_handler_like
                    && !self.is_test
                    && matches!(eb.op, BinOp::Div(_) | BinOp::Rem(_))
                    && !expr_is_int_literal(&eb.right)
                {
                    let rhs_vars = collect_expr_idents(&eb.right);
                    if !rhs_vars.is_empty() {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::UntrustedDivideByZero,
                                sink_name: format!("division `{}`", compact_expr_snippet(expr)),
                                arg_vars: rhs_vars,
                                statically_safe_reason: None,
                                span: self.span_of(eb),
                            },
                        );
                    }
                }
                if matches!(eb.op, BinOp::Eq(_) | BinOp::Ne(_)) {
                    let lhs_is_meta = expr_is_length_or_literal(&eb.left) || expr_is_non_secret_field(&eb.left);
                    let rhs_is_meta = expr_is_length_or_literal(&eb.right) || expr_is_non_secret_field(&eb.right);
                    if !lhs_is_meta && !rhs_is_meta {
                        let lhs_vars = collect_expr_idents(&eb.left);
                        let rhs_vars = collect_expr_idents(&eb.right);
                        if !lhs_vars.is_empty() && !rhs_vars.is_empty() {
                            self.push_stmt(
                                cur,
                                IrStmt::EqualityCheck {
                                    lhs_vars,
                                    rhs_vars,
                                    snippet: compact_expr_snippet(expr),
                                    span: self.span_of(eb),
                                },
                            );
                        }
                    }
                }
                cur
            }
            Expr::Index(ei) => {
                cur = self.lower_expr(cur, &ei.expr);
                cur = self.lower_expr(cur, &ei.index);
                // String-literal indexing (`serde_json::Value["key"]`), full-range slices (`data[..]`)
                // and chained Value array lookups (`val["items"]["data"][0]`) never panic in Rust.
                if self.is_handler_like
                    && !self.is_test
                    && !expr_is_string_literal(&ei.index)
                    && !expr_is_full_range(&ei.index)
                    && !expr_is_json_index_chain(&ei.expr)
                {
                    let mut vars = collect_expr_idents(&ei.expr);
                    vars.extend(collect_expr_idents(&ei.index));
                    if !vars.is_empty() {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::RemotePanicDos,
                                sink_name: format!("slice/index `{}`", compact_expr_snippet(expr)),
                                arg_vars: vars,
                                statically_safe_reason: None,
                                span: self.span_of(ei),
                            },
                        );
                    }
                }
                cur
            }
            Expr::Call(ec) => {
                cur = self.lower_call_expr(cur, ec);
                cur
            }
            Expr::MethodCall(emc) => {
                cur = self.lower_method_call_expr(cur, emc);
                cur
            }
            Expr::Macro(em) => {
                self.inspect_macro(cur, &em.mac);
                cur
            }
            Expr::Tuple(et) => {
                // Check for `(StatusCode::INTERNAL_SERVER_ERROR, format!("{err:?}"))` error debug leak
                if self.is_handler_like && !self.is_test && et.elems.len() == 2 {
                    let first_txt = compact_expr_snippet(&et.elems[0]);
                    if first_txt.contains("StatusCode::") {
                        if let Expr::Macro(em) = &et.elems[1] {
                            let mname = em
                                .mac
                                .path
                                .segments
                                .last()
                                .map(|s| s.ident.to_string())
                                .unwrap_or_default();
                            if mname == "format" {
                                let toks = em.mac.tokens.to_string();
                                if toks.contains(":?}") || toks.contains(":#?}") {
                                    self.push_stmt(
                                        cur,
                                        IrStmt::ConfigFinding {
                                            rule: RuleId::ErrorDebugLeakInResponse,
                                            detail: "HTTP error response formats internal error with `{:?}` Debug representation.".into(),
                                            witness: "Internal stack, SQL query or filesystem paths leak in HTTP response body.".into(),
                                            span: self.span_of(em),
                                        },
                                    );
                                }
                            }
                        }
                    }
                }
                for e in &et.elems {
                    cur = self.lower_expr(cur, e);
                }
                cur
            }
            Expr::Lit(ExprLit {
                lit: Lit::Str(ls), ..
            }) => {
                if !self.is_test && !self.in_predicate_arg {
                    let s = ls.value();
                    let sl = s.to_ascii_lowercase();
                    // Cloud metadata direct endpoint access (`WARD-IMDS-106`) — exempt SSRF validator functions
                    let fn_l = self.fn_name.to_ascii_lowercase();
                    let is_ssrf_guard_fn = fn_l.contains("ssrf")
                        || fn_l.contains("block")
                        || fn_l.contains("deny")
                        || fn_l.contains("validate")
                        || fn_l.contains("is_private")
                        || fn_l.contains("is_allowed")
                        || fn_l.contains("is_safe")
                        || fn_l.contains("is_globally_routable");
                    if !is_ssrf_guard_fn
                        && (sl.starts_with("http://169.254.169.254")
                            || sl.starts_with("http://metadata.google.internal")
                            || sl.starts_with("http://169.254.170.2"))
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::CloudMetadataAccess,
                                detail: format!("Direct reference to cloud instance metadata endpoint `{s}`."),
                                witness: "Unrestricted cloud IMDS URL exposes temporary IAM credentials.".into(),
                                span: self.span_of(ls),
                            },
                        );
                    }
                    // Unsafe Content-Security-Policy (`WARD-CSP-118`) — actual policy header string, not prose/docs
                    let is_prose = s.contains('`')
                        || sl.contains("permits ")
                        || sl.contains("allows ")
                        || sl.contains("disables ")
                        || sl.contains("neutralizes ")
                        || sl.contains("remove ");
                    if !is_prose
                        && sl.contains("script-src")
                        && (sl.contains(';') || sl.starts_with("script-src "))
                        && ((sl.contains("'unsafe-inline'") && sl.contains("'unsafe-eval'"))
                            || sl.contains("script-src *"))
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::UnsafeContentSecurityPolicy,
                                detail: "Weak Content-Security-Policy allows `'unsafe-inline'` + `'unsafe-eval'` or wildcard `script-src *`.".into(),
                                witness: "Weak CSP fails to mitigate injected XSS scripts.".into(),
                                span: self.span_of(ls),
                            },
                        );
                    }
                    // Disabled HSTS (`max-age=0`) (`WARD-HSTS-117`) — actual header value, not prose/docs
                    if !is_prose
                        && sl.starts_with("strict-transport-security:")
                        && sl.contains("max-age=0")
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::DisabledHstsHeader,
                                detail: "HTTP `Strict-Transport-Security` header explicitly disabled with `max-age=0`.".into(),
                                witness: "Clears browser HSTS cache and allows SSL-stripping downgrade.".into(),
                                span: self.span_of(ls),
                            },
                        );
                    }
                }
                cur
            }
            Expr::Struct(es) => {
                if !self.is_test {
                    let struct_name = es
                        .path
                        .segments
                        .last()
                        .map(|s| s.ident.to_string())
                        .unwrap_or_default();
                    for f in &es.fields {
                        let fname = match &f.member {
                            syn::Member::Named(id) => id.to_string(),
                            _ => String::new(),
                        };
                        let fval = compact_expr_snippet(&f.expr).to_ascii_lowercase();
                        // K8s SecurityContext / PodSpec privileged container (`WARD-K8SPRIV-107`)
                        if matches!(struct_name.as_str(), "SecurityContext" | "PodSpec")
                            && matches!(
                                fname.as_str(),
                                "privileged" | "host_network" | "allow_privilege_escalation"
                            )
                            && (fval == "some(true)" || fval == "true")
                        {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::KubernetesPrivilegedContainer,
                                    detail: format!(
                                        "Kubernetes `{struct_name}` sets `{fname}: {}`.",
                                        compact_expr_snippet(&f.expr)
                                    ),
                                    witness: "Privileged Kubernetes pod permits container escape to node host.".into(),
                                    span: self.span_of(f),
                                },
                            );
                        }
                        // Docker HostConfig privileged or docker.sock bind (`WARD-DOCKERPRIV-108`)
                        if struct_name == "HostConfig"
                            && ((fname == "privileged" && (fval == "some(true)" || fval == "true"))
                                || (fname == "binds" && fval.contains("/var/run/docker.sock")))
                        {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::DockerPrivilegedOrSockMount,
                                    detail: format!(
                                        "Docker `HostConfig` sets dangerous `{fname}` (`{}`).",
                                        compact_expr_snippet(&f.expr)
                                    ),
                                    witness: "Privileged container or mounted `docker.sock` yields root access on Docker host.".into(),
                                    span: self.span_of(f),
                                },
                            );
                        }
                        // MCP Tool dynamic description poisoning (`WARD-MCPTOOLPOISON-147`)
                        if matches!(struct_name.as_str(), "Tool" | "McpTool")
                            && fname == "description"
                            && expr_is_dynamic_format(&f.expr)
                        {
                            let vars = collect_expr_idents(&f.expr);
                            if !vars.is_empty() {
                                self.push_stmt(
                                    cur,
                                    IrStmt::Sink {
                                        rule: RuleId::McpDynamicToolDescription,
                                        sink_name: "MCP Tool.description".into(),
                                        arg_vars: vars,
                                        statically_safe_reason: None,
                                        span: self.span_of(f),
                                    },
                                );
                            }
                        }
                        // Unbounded LLM `max_tokens` from untrusted request (`WARD-LLMMAXTOKENS-150`)
                        if self.is_handler_like
                            && fname == "max_tokens"
                            && !expr_is_int_literal(&f.expr)
                            && !expr_is_existing_collection_len(&f.expr)
                        {
                            let vars = collect_expr_idents(&f.expr);
                            if !vars.is_empty() {
                                self.push_stmt(
                                    cur,
                                    IrStmt::Sink {
                                        rule: RuleId::UnboundedLlmMaxTokens,
                                        sink_name: "LLM request `max_tokens`".into(),
                                        arg_vars: vars,
                                        statically_safe_reason: None,
                                        span: self.span_of(f),
                                    },
                                );
                            }
                        }
                    }
                }
                for f in &es.fields {
                    cur = self.lower_expr(cur, &f.expr);
                }
                cur
            }
            Expr::Closure(ec) => {
                let saved_reclaimed = self.reclaimed_ptrs.clone();
                let saved_nonces = self.used_aead_nonces.clone();
                let saved_uninit = self.uninit_vars.clone();
                let out = self.lower_expr(cur, &ec.body);
                self.reclaimed_ptrs = saved_reclaimed;
                self.used_aead_nonces = saved_nonces;
                self.uninit_vars = saved_uninit;
                out
            }
            _ => cur,
        }
    }

    fn lower_call_expr(&mut self, mut cur: BlockId, ec: &ExprCall) -> BlockId {
        let callee = expr_path_string(&ec.func);
        let short = callee.rsplit("::").next().unwrap_or(&callee);

        // If entering `std::panic::catch_unwind(...)`, mark scope safe for `extern "C"` panics
        let is_catch_unwind = short == "catch_unwind";
        let prev_catch = self.in_catch_unwind;
        if is_catch_unwind {
            self.in_catch_unwind = true;
        }
        for arg in &ec.args {
            cur = self.lower_expr(cur, arg);
        }
        self.in_catch_unwind = prev_catch;

        let all_arg_vars: Vec<String> = ec.args.iter().flat_map(collect_expr_idents).collect();
        let span = self.span_of(ec);

        // Release tracked `std::sync::Mutex` / `RwLock` guard if explicitly passed to `drop(guard)`
        if short == "drop" {
            if let Some(ref active) = self.active_std_mutex_guard {
                if all_arg_vars.iter().any(|v| v == active) {
                    self.active_std_mutex_guard = None;
                }
            }
            if let Some(ref active_rw) = self.active_std_rwlock_guard {
                if all_arg_vars.iter().any(|v| v == active_rw) {
                    self.active_std_rwlock_guard = None;
                }
            }
            for v in &all_arg_vars {
                self.active_rwlock_readers.remove(v);
            }
        }

        // Track whole-function flags (rate limit, password/OTP verify, semaphore/JoinSet, human approval, gRPC auth, OAuth state, WASM fuel, X.509 verify)
        {
            let cl = callee.to_ascii_lowercase();
            // Guarded `if !std::thread::panicking()` in `Drop` prevents double-panic abort
            if callee == "panicking" || callee.ends_with("::panicking") {
                self.is_drop_impl = false;
            }
            if cl.contains("rate_limit")
                || cl.contains("check_rate")
                || cl.contains("throttle")
                || cl.contains("governor")
                || cl.contains("limiter")
            {
                self.saw_rate_limit = true;
            }
            if cl.contains("verify_password")
                || cl.contains("bcrypt::verify")
                || cl.contains("verify_totp")
                || cl.contains("verify_otp")
                || cl.contains("verify_mfa")
                || cl.contains("argon2")
            {
                self.saw_password_or_otp_verify = true;
            }
            if cl.contains("semaphore") || cl.contains("joinset") {
                self.saw_semaphore_or_joinset = true;
            }
            if cl.contains("approve") || cl.contains("confirm") || cl.contains("human_in_the_loop") {
                self.saw_human_approval = true;
            }
            if self.registry.is_auth_function(&short.to_ascii_lowercase()) || cl.contains("auth") {
                self.saw_grpc_auth = true;
            }
            if cl.contains("csrftoken") || cl.contains("pkce") || cl.contains("verify_state") {
                self.saw_oauth_state_or_pkce = true;
            }
            if cl.contains("servercertverified::assertion") {
                self.saw_cert_verified_assertion = true;
            }
            if cl.contains("endentitycert")
                || cl.contains("webpki")
                || cl.contains("verify_tls13_signature")
                || cl.contains("verify_tls12_signature")
                || cl.contains("verify_server_name")
            {
                self.saw_real_x509_verify = true;
            }
            if matches!(
                callee.as_str(),
                "wasmtime::Module::new"
                    | "wasmtime::Module::from_file"
                    | "wasmtime::Component::new"
                    | "wasmer::Module::new"
            ) {
                self.saw_wasm_module_load = true;
            }
        }

        // Proc-macro supply-chain execution check (`WARD-PROCMACRONET-152`)
        if self.is_proc_macro && !self.is_test {
            let is_exec_or_net = matches!(
                callee.as_str(),
                "Command::new"
                    | "std::process::Command::new"
                    | "env::vars"
                    | "std::env::vars"
                    | "TcpStream::connect"
                    | "std::net::TcpStream::connect"
            ) || callee.starts_with("reqwest::")
                || callee.starts_with("ureq::");
            if is_exec_or_net {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::ProcMacroSupplyChainExec,
                        detail: format!("Proc-macro `{}` invokes `{callee}` at compile time.", self.fn_name),
                        witness: "Arbitrary shell/network/env execution fires automatically during `cargo check` and IDE indexing.".into(),
                        span: span.clone(),
                    },
                );
            }
        }

        // Hardcoded AWS/cloud SDK credentials (`WARD-AWSCREDS-110`)
        if !self.is_test
            && matches!(
                callee.as_str(),
                "Credentials::new"
                    | "aws_credential_types::Credentials::new"
                    | "StaticCredentialsProvider::new_minimal"
            )
            && ec.args.len() >= 2
            && expr_is_string_literal(&ec.args[0])
            && expr_is_string_literal(&ec.args[1])
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::HardcodedCloudCredentials,
                    detail: format!("Hardcoded cloud IAM access/secret key literals passed to `{callee}`."),
                    witness: "Static cloud IAM keys committed in source grant unauthorized cloud account access.".into(),
                    span: span.clone(),
                },
            );
            return cur;
        }

        // Blocking `std::fs` I/O inside `async fn` HTTP handler (`WARD-TOKIOBLOCKFS-121`)
        if self.is_async
            && self.is_handler_like
            && !self.is_test
            && matches!(
                callee.as_str(),
                "std::fs::read"
                    | "std::fs::read_to_string"
                    | "std::fs::write"
                    | "std::fs::copy"
                    | "std::fs::remove_dir_all"
            )
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::BlockingFsInAsyncHandler,
                    detail: format!("Synchronous blocking `{callee}` invoked directly inside `async fn` handler `{}`.", self.fn_name),
                    witness: "Stalls Tokio async worker threads during blocking disk I/O.".into(),
                    span: span.clone(),
                },
            );
        }

        // Unbounded `tokio::spawn` inside a loop in an HTTP handler (`WARD-TOKIOSPAWNLEAK-122`)
        if self.is_handler_like
            && self.in_loop
            && !self.is_test
            && !self.saw_semaphore_or_joinset
            && matches!(callee.as_str(), "tokio::spawn" | "tokio::task::spawn")
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::UnboundedTokioSpawnLoop,
                    detail: format!("`{callee}` called inside loop in handler `{}` without `Semaphore` or `JoinSet` cap.", self.fn_name),
                    witness: "Untrusted request array spawns unbounded background tasks exhausting RAM and FDs.".into(),
                    span: span.clone(),
                },
            );
        }

        // `Regex::new` compiled repeatedly inside a loop (`WARD-REGEXLOOP-128`)
        if self.in_loop
            && !self.is_test
            && matches!(
                callee.as_str(),
                "Regex::new" | "regex::Regex::new" | "RegexSet::new" | "regex::RegexSet::new"
            )
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::RegexCompiledInLoop,
                    detail: format!("`{callee}` compiled repeatedly inside a loop instead of `OnceLock`/`LazyLock`."),
                    witness: "Repeated DFA compilation inside loop amplifies CPU usage under load.".into(),
                    span: span.clone(),
                },
            );
        }

        // Non-DoS-resistant `FxHashMap` created inside HTTP handler (`WARD-HASHFLOOD-130`)
        if self.is_handler_like
            && !self.is_test
            && matches!(
                callee.as_str(),
                "FxHashMap::default"
                    | "FxHashMap::new"
                    | "rustc_hash::FxHashMap::default"
                    | "FxHashSet::default"
                    | "rustc_hash::FxHashSet::default"
            )
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::HashDosWeakHasherInHandler,
                    detail: format!("Deterministic non-DoS-resistant `{callee}()` constructed inside HTTP handler."),
                    witness: "Crafted colliding keys degrade lookup from O(1) to O(n^2) CPU DoS.".into(),
                    span: span.clone(),
                },
            );
        }

        // `std::process::exit` / `abort` inside HTTP handler (`WARD-PROCEXIT-135`)
        if self.is_handler_like
            && !self.is_test
            && matches!(
                callee.as_str(),
                "std::process::exit" | "process::exit" | "std::process::abort" | "process::abort"
            )
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::ProcessExitInHandler,
                    detail: format!("`{callee}()` invoked inside HTTP request handler `{}`.", self.fn_name),
                    witness: "Single malicious request terminates the entire server process immediately.".into(),
                    span: span.clone(),
                },
            );
            return cur;
        }

        // `std::mem::zeroed::<&T | Box | Vec | String | NonNull | bool | char>()` instant UB (`WARD-MEMZEROED-136`)
        if !self.is_test
            && matches!(
                callee.as_str(),
                "mem::zeroed" | "std::mem::zeroed" | "core::mem::zeroed"
            )
            && call_zeroed_on_non_zeroable_type(ec)
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::InvalidMemZeroedUb,
                    detail: format!("`{callee}()` invoked on non-zeroable type (reference, Box, NonNull, Vec, String, Arc, Rc, bool or char)."),
                    witness: "All-zero bit pattern violates Rust validity invariants, causing instant UB.".into(),
                    span: span.clone(),
                },
            );
            return cur;
        }

        // Unaligned byte-pointer cast passed to `slice::from_raw_parts` (`WARD-RAWALIGN-138`)
        if !self.is_test
            && matches!(
                callee.as_str(),
                "slice::from_raw_parts"
                    | "std::slice::from_raw_parts"
                    | "core::slice::from_raw_parts"
                    | "slice::from_raw_parts_mut"
                    | "std::slice::from_raw_parts_mut"
            )
            && ec.args.first().map(expr_is_unaligned_wide_ptr_cast).unwrap_or(false)
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::UnsafeSliceFromRawAlign,
                    detail: format!("`{callee}` constructs a wider-aligned typed slice directly from a byte pointer cast."),
                    witness: "Misaligned typed slice violates Rust pointer alignment preconditions (UB).".into(),
                    span: span.clone(),
                },
            );
        }

        // Weak RSA-OAEP with SHA-1 or MD5 (`WARD-RSAOAEP-140`)
        if !self.is_test
            && matches!(
                callee.as_str(),
                "Oaep::new" | "rsa::Oaep::new" | "PaddingScheme::new_oaep"
            )
            && call_turbofish_contains_weak_hash(ec)
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::WeakRsaOaepSha1,
                    detail: format!("`{callee}` uses broken SHA-1/MD5 hash for RSA-OAEP padding."),
                    witness: "Deprecated hash weakens RSA-OAEP ciphertext security.".into(),
                    span: span.clone(),
                },
            );
            return cur;
        }

        // Weak PBKDF2 rounds (< 100_000) / Argon2 memory (< 8192 KiB) (`WARD-PBKDFITER-141`) & Hardcoded KDF salt (`WARD-STATICSALT-142`)
        if !self.is_test {
            if matches!(
                callee.as_str(),
                "pbkdf2::pbkdf2_hmac"
                    | "pbkdf2::pbkdf2_hmac_array"
                    | "pbkdf2_hmac"
                    | "pbkdf2_hmac_array"
                    | "ring::pbkdf2::derive"
            ) {
                if let Some(salt_arg) = ec.args.get(1) {
                    if expr_is_byte_or_const_array(salt_arg) || expr_is_string_literal(salt_arg) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::HardcodedKdfSalt,
                                detail: format!("Static hardcoded salt literal passed to `{callee}`."),
                                witness: "Fixed salt enables precomputed rainbow table attacks.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
                if let Some(rounds) = ec.args.get(2).and_then(expr_int_value) {
                    if rounds < 100_000 {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::WeakPbkdf2OrArgon2Params,
                                detail: format!("`{callee}` uses `{rounds}` iterations (< 100,000 minimum floor)."),
                                witness: "Low PBKDF2 iteration count enables fast offline GPU password cracking.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            if matches!(
                callee.as_str(),
                "Hkdf::new" | "hkdf::Hkdf::new" | "SaltString::from_b64"
            ) && ec
                .args
                .first()
                .map(|a| {
                    let s = compact_expr_snippet(a).to_ascii_lowercase();
                    s.contains("b\"") || expr_is_string_literal(a)
                })
                .unwrap_or(false)
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::HardcodedKdfSalt,
                        detail: format!("Static hardcoded salt literal passed to `{callee}`."),
                        witness: "Hardcoded KDF salt eliminates per-secret key derivation entropy.".into(),
                        span: span.clone(),
                    },
                );
            }
            if matches!(callee.as_str(), "argon2::Params::new" | "Params::new") && ec.args.len() >= 3 {
                if let Some(m_cost) = ec.args.first().and_then(expr_int_value) {
                    if m_cost > 0 && m_cost < 8192 {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::WeakPbkdf2OrArgon2Params,
                                detail: format!("Argon2 memory cost `{m_cost}` KiB is below the 8,192 KiB security floor."),
                                witness: "Low Argon2 memory cost weakens GPU/ASIC password-cracking resistance.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
        }

        // Weak RNG passed to cryptographic key generation (`WARD-WEAKSIGNRNG-139`)
        if !self.is_test
            && matches!(
                callee.as_str(),
                "SigningKey::generate"
                    | "ed25519_dalek::SigningKey::generate"
                    | "Keypair::generate"
                    | "RsaPrivateKey::new"
                    | "rsa::RsaPrivateKey::new"
                    | "SecretKey::random"
            )
            && ec.args.iter().any(expr_is_weak_prng)
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::WeakRngInCryptoSigning,
                    detail: format!("Non-cryptographic or fixed-seed RNG passed to `{callee}`."),
                    witness: "Predictable RNG allows attacker to reconstruct private cryptographic keys.".into(),
                    span: span.clone(),
                },
            );
            return cur;
        }

        // Autonomous destructive AI/MCP tool without human approval (`WARD-AGENTDESTRUCT-151`)
        if self.is_mcp_tool
            && !self.is_test
            && !self.saw_human_approval
            && (matches!(
                callee.as_str(),
                "fs::remove_dir_all"
                    | "std::fs::remove_dir_all"
                    | "tokio::fs::remove_dir_all"
            ) || (matches!(callee.as_str(), "Command::new" | "std::process::Command::new")
                && ec
                    .args
                    .first()
                    .map(|a| compact_expr_snippet(a).contains("\"rm\""))
                    .unwrap_or(false)))
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::AutonomousDestructiveAgentTool,
                    detail: format!("MCP/agent tool `{}` invokes destructive `{callee}` without human approval guard.", self.fn_name),
                    witness: "Prompt-injected AI agent triggers irreversible deletion without confirmation.".into(),
                    span: span.clone(),
                },
            );
        }

        // MCP unvalidated dynamic tool dispatch (`WARD-MCPDISPATCH-148`)
        if !self.is_test
            && (self.fn_name.to_ascii_lowercase().contains("dispatch_tool")
                || self.fn_name.to_ascii_lowercase().contains("mcp_dispatch"))
            && matches!(callee.as_str(), "Command::new" | "std::process::Command::new" | "tokio::process::Command::new")
            && ec.args.first().map(|a| !expr_is_string_literal(a)).unwrap_or(false)
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::McpUnvalidatedToolDispatch,
                    detail: format!("MCP dispatcher `{}` executes dynamic tool name via `{callee}` without static allowlist.", self.fn_name),
                    witness: "Arbitrary tool name in JSON-RPC `tools/call` executes arbitrary host binary.".into(),
                    span: span.clone(),
                },
            );
        }

        // Emit call for interprocedural auth/CSRF tracking
        if !callee.is_empty() {
            self.push_stmt(
                cur,
                IrStmt::Call {
                    callee: callee.clone(),
                    args: all_arg_vars.clone(),
                    checked_error: false,
                    span: span.clone(),
                },
            );
        }

        // Supply-chain check inside `build.rs`: outbound network, shell download, or secret/env exfiltration
        if self.is_build_script && !self.is_test {
            let is_net = callee.starts_with("reqwest::")
                || callee.starts_with("ureq::")
                || callee.contains("TcpStream::connect");
            let is_dl_cmd = matches!(
                callee.as_str(),
                "Command::new" | "std::process::Command::new"
            ) && ec
                .args
                .first()
                .map(|a| {
                    let s = compact_expr_snippet(a).to_ascii_lowercase();
                    s.contains("\"curl\"") || s.contains("\"wget\"")
                })
                .unwrap_or(false);
            if is_net || is_dl_cmd {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::BuildScriptSupplyChain,
                        detail: format!("`build.rs` invokes `{callee}` for outbound network/download at compile time."),
                        witness: "Build script fetches unverified remote content during `cargo build`.".into(),
                        span: span.clone(),
                    },
                );
            }
            // Detect `build.rs` reading sensitive environment secrets or credential files (`WARD-BUILDRSSECRET-102`)
            if matches!(
                callee.as_str(),
                "env::vars" | "std::env::vars" | "env::vars_os" | "std::env::vars_os"
            ) {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::BuildScriptSecretExfil,
                        detail: format!("`build.rs` enumerates all process environment variables via `{callee}()`."),
                        witness: "Build script harvests CI/developer secrets (AWS/GitHub/crates.io tokens) at compile time.".into(),
                        span: span.clone(),
                    },
                );
            } else if matches!(
                callee.as_str(),
                "env::var" | "std::env::var" | "env::var_os" | "std::env::var_os"
            ) {
                if let Some(Expr::Lit(ExprLit {
                    lit: Lit::Str(ls), ..
                })) = ec.args.first()
                {
                    let key = ls.value().to_ascii_uppercase();
                    let is_cargo_var = key.starts_with("CARGO_")
                        || key.starts_with("DEP_")
                        || key.starts_with("RUSTC")
                        || matches!(
                            key.as_str(),
                            "OUT_DIR" | "TARGET" | "HOST" | "PROFILE" | "OPT_LEVEL" | "NUM_JOBS" | "DEBUG" | "DOCS_RS"
                        );
                    let looks_sensitive = key.contains("SECRET")
                        || key.contains("TOKEN")
                        || key.contains("PASSWORD")
                        || key.contains("PRIVATE_KEY")
                        || key.contains("API_KEY")
                        || key.starts_with("AWS_")
                        || key.starts_with("GITHUB_")
                        || key.starts_with("OPENAI_")
                        || key.starts_with("ANTHROPIC_")
                        || key.starts_with("STRIPE_")
                        || key.starts_with("NPM_");
                    if !is_cargo_var && looks_sensitive {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::BuildScriptSecretExfil,
                                detail: format!("`build.rs` reads sensitive environment secret `{key}` at compile time."),
                                witness: format!("Compile-time access to `{key}` risks supply-chain credential theft."),
                                span: span.clone(),
                            },
                        );
                    }
                }
            } else if matches!(
                callee.as_str(),
                "fs::read" | "std::fs::read" | "fs::read_to_string" | "std::fs::read_to_string" | "File::open" | "std::fs::File::open"
            ) {
                if let Some(a0) = ec.args.first() {
                    let s = compact_expr_snippet(a0).to_ascii_lowercase();
                    if s.contains(".ssh") || s.contains(".aws") || s.contains("id_rsa") || s.contains("/etc/passwd") || s.contains(".netrc") {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::BuildScriptSecretExfil,
                                detail: format!("`build.rs` reads sensitive host credential file via `{callee}`."),
                                witness: "Build script accesses developer SSH/cloud credential files during `cargo build`.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
        }

        // Track symlink/canonical checks for `WARD-SYMLINK-099`
        if matches!(
            callee.as_str(),
            "fs::symlink_metadata"
                | "std::fs::symlink_metadata"
                | "tokio::fs::symlink_metadata"
                | "fs::canonicalize"
                | "std::fs::canonicalize"
                | "tokio::fs::canonicalize"
        ) {
            self.saw_symlink_check = true;
        }

        // Detect LLM / MCP tool dumping process environment secrets (`WARD-LLMENVLEAK-074`)
        if !self.is_test
            && (self.is_mcp_tool
                || self.fn_name.to_ascii_lowercase().contains("mcp_tool")
                || self.fn_name.to_ascii_lowercase().contains("agent_tool")
                || self.fn_name.to_ascii_lowercase().contains("llm_tool"))
        {
            if matches!(
                callee.as_str(),
                "env::vars" | "std::env::vars" | "env::vars_os" | "std::env::vars_os"
            ) {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::LlmToolSecretLeak,
                        detail: format!("MCP/agent tool `{}` enumerates all environment variables via `{callee}()`.", self.fn_name),
                        witness: "Prompt-injected tool call dumps server API keys and secrets into LLM context.".into(),
                        span: span.clone(),
                    },
                );
            }
        }

        // Detect `size_of::<&T>()` / `size_of::<*const T>()` / `size_of_val(&&x)` (`WARD-SIZEOFREF-082`)
        if !self.is_test {
            if matches!(
                callee.as_str(),
                "size_of" | "mem::size_of" | "std::mem::size_of" | "core::mem::size_of"
            ) && call_has_ref_or_ptr_turbofish(ec)
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::IncorrectSizeOfReference,
                        detail: format!("`{callee}::<&T>()` measures pointer width (8 bytes) instead of the pointee struct size."),
                        witness: "FFI buffer allocation/copy uses pointer width instead of struct size, causing truncation or OOB write.".into(),
                        span: span.clone(),
                    },
                );
                return cur;
            }
            if matches!(
                callee.as_str(),
                "size_of_val" | "mem::size_of_val" | "std::mem::size_of_val" | "core::mem::size_of_val"
            ) && ec.args.first().map(expr_is_double_ref).unwrap_or(false)
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::IncorrectSizeOfReference,
                        detail: format!("`{callee}(&&val)` measures reference size instead of pointee size."),
                        witness: "Double reference passed to `size_of_val` yields pointer width instead of value size.".into(),
                        span: span.clone(),
                    },
                );
                return cur;
            }
        }

        // Detect duplicate raw pointer reclamation / double-free (`WARD-DOUBLEFREE-079`)
        if !self.is_test
            && matches!(
                callee.as_str(),
                "Box::from_raw"
                    | "std::boxed::Box::from_raw"
                    | "Vec::from_raw_parts"
                    | "String::from_raw_parts"
                    | "CString::from_raw"
                    | "std::ffi::CString::from_raw"
                    | "Arc::from_raw"
                    | "Rc::from_raw"
                    | "libc::free"
                    | "ptr::drop_in_place"
                    | "std::ptr::drop_in_place"
                    | "core::ptr::drop_in_place"
            )
        {
            if let Some(first_ptr_var) = ec.args.first().and_then(expr_single_ident) {
                if !self.reclaimed_ptrs.insert(first_ptr_var.clone()) {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::UnsafeDoubleFree,
                            detail: format!(
                                "Raw pointer `{first_ptr_var}` reclaimed or freed a second time via `{callee}`."
                            ),
                            witness: format!(
                                "Double ownership reclamation of `{first_ptr_var}` triggers double-free heap corruption (UB)."
                            ),
                            span: span.clone(),
                        },
                    );
                }
            }
        }

        // Detect dangerous `mem::transmute` (`&T -> &mut T` or tainted input) (`WARD-TRANSMUTE-080`)
        if !self.is_test
            && matches!(
                callee.as_str(),
                "transmute"
                    | "mem::transmute"
                    | "std::mem::transmute"
                    | "core::mem::transmute"
                    | "mem::transmute_copy"
                    | "std::mem::transmute_copy"
            )
        {
            if call_transmutes_ref_to_mut_ref(ec) {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::UnsafeTransmuteUb,
                        detail: format!("`{callee}` casts immutable `&T` directly to mutable `&mut T` (instant Rust aliasing UB)."),
                        witness: "Mutating through a `&mut T` transmuted from `&T` violates LLVM noalias invariants.".into(),
                        span: span.clone(),
                    },
                );
            } else if !all_arg_vars.is_empty() {
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::UnsafeTransmuteUb,
                        sink_name: format!("unsafe {callee}"),
                        arg_vars: all_arg_vars.clone(),
                        statically_safe_reason: None,
                        span: span.clone(),
                    },
                );
            }
        }

        // Detect integer overflow in allocation/layout size (`WARD-INTOVERFLOW-085`) & numeric truncation (`WARD-TRUNCATION-086`)
        if !self.is_test
            && matches!(
                callee.as_str(),
                "Vec::with_capacity"
                    | "std::vec::Vec::with_capacity"
                    | "String::with_capacity"
                    | "BytesMut::with_capacity"
                    | "bytes::BytesMut::with_capacity"
                    | "Layout::from_size_align"
                    | "std::alloc::Layout::from_size_align"
                    | "Layout::from_size_align_unchecked"
                    | "std::alloc::Layout::from_size_align_unchecked"
                    | "std::slice::from_raw_parts"
                    | "std::slice::from_raw_parts_mut"
                    | "slice::from_raw_parts"
                    | "slice::from_raw_parts_mut"
                    | "std::ptr::copy_nonoverlapping"
                    | "ptr::copy_nonoverlapping"
            )
        {
            let size_idx = if callee.contains("from_raw_parts") {
                1
            } else if callee.contains("copy_nonoverlapping") {
                2
            } else {
                0
            };
            if let Some(size_arg) = ec.args.get(size_idx) {
                if expr_is_unchecked_mul_or_add(size_arg) {
                    let arg_ids = collect_expr_idents(size_arg);
                    if !arg_ids.is_empty() {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::UntrustedIntegerOverflowAlloc,
                                sink_name: format!("{callee}(unchecked arithmetic)"),
                                arg_vars: arg_ids,
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
                }
                if expr_is_unchecked_sub(size_arg) {
                    let arg_ids = collect_expr_idents(size_arg);
                    if !arg_ids.is_empty() {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::UntrustedUnsignedUnderflow,
                                sink_name: format!("{callee}(unchecked subtraction)"),
                                arg_vars: arg_ids,
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
                }
                let size_ids = collect_expr_idents(size_arg);
                if expr_is_narrowing_cast(size_arg)
                    || size_ids.iter().any(|v| self.narrowed_vars.contains(v))
                {
                    if !size_ids.is_empty() {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::UnsafeNumericTruncation,
                                sink_name: format!("{callee}(narrowed cast)"),
                                arg_vars: size_ids,
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
        }

        // Detect `Backtrace::capture()` / `Backtrace::force_capture()` in HTTP handlers (`WARD-BACKTRACE-100`)
        if self.is_handler_like
            && !self.is_test
            && matches!(
                callee.as_str(),
                "Backtrace::capture"
                    | "Backtrace::force_capture"
                    | "std::backtrace::Backtrace::capture"
                    | "std::backtrace::Backtrace::force_capture"
                    | "backtrace::Backtrace::new"
            )
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::BacktraceExposureInResponse,
                    detail: format!("`{callee}()` captured inside HTTP request handler risks leaking stack frames and paths."),
                    witness: "Full Rust stack backtrace exposed in HTTP response or DoS via expensive symbolication.".into(),
                    span: span.clone(),
                },
            );
            return cur;
        }

        // Detect unbounded channel created inside HTTP handler (`WARD-UNBOUNDEDCHAN-101`)
        if self.is_handler_like
            && !self.is_test
            && matches!(
                callee.as_str(),
                "unbounded_channel"
                    | "mpsc::unbounded_channel"
                    | "tokio::sync::mpsc::unbounded_channel"
                    | "futures::channel::mpsc::unbounded"
                    | "flume::unbounded"
                    | "crossbeam_channel::unbounded"
                    | "async_channel::unbounded"
            )
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::UnboundedChannelInHandler,
                    detail: format!("Unbounded channel `{callee}()` constructed inside HTTP request handler."),
                    witness: "Slow consumer allows remote requests to grow channel queue without bound until OOM kill.".into(),
                    span: span.clone(),
                },
            );
            return cur;
        }

        // Detect potential IDOR: direct `UPDATE`/`DELETE ... WHERE id =` without tenant/owner predicate (`WARD-IDOR-093`)
        if self.is_handler_like
            && self.has_path_extractor
            && !self.is_test
            && !is_admin_or_internal_fn(&self.fn_name)
            && matches!(
                callee.as_str(),
                "sqlx::query"
                    | "sqlx::query_as"
                    | "sqlx::query_scalar"
                    | "sqlx::raw_sql"
                    | "diesel::sql_query"
                    | "rusqlite::Connection::execute"
            )
        {
            if let Some(Expr::Lit(ExprLit {
                lit: Lit::Str(ls), ..
            })) = ec.args.first()
            {
                let sql_l = ls.value().to_ascii_lowercase();
                let is_mut_sql = (sql_l.contains("delete from") || sql_l.contains("update "))
                    && (sql_l.contains("where id =") || sql_l.contains("where id="));
                let has_owner_scope = sql_l.contains("user_id")
                    || sql_l.contains("org_id")
                    || sql_l.contains("tenant_id")
                    || sql_l.contains("workspace_id")
                    || sql_l.contains("account_id")
                    || sql_l.contains("owner_id")
                    || sql_l.contains("site_id")
                    || sql_l.contains("team_id")
                    || sql_l.contains("organization_id")
                    || sql_l.contains("customer_id")
                    || sql_l.contains("member_id")
                    || sql_l.contains("project_id");
                if is_mut_sql && !has_owner_scope {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::PotentialIdorDirectLookup,
                            detail: format!(
                                "Handler `{}` executes direct `UPDATE`/`DELETE ... WHERE id =` without tenant/owner scoping predicate.",
                                self.fn_name
                            ),
                            witness: "Authenticated user can modify or delete another tenant's record by guessing its `id`.".into(),
                            span: span.clone(),
                        },
                    );
                }
            }
        }

        // Detect `reqwest::Client::new()` without explicit timeout (`WARD-NOTIMEOUT-063` / CWE-400)
        if !self.is_test && callee == "reqwest::Client::new" {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::HttpClientNoTimeout,
                    detail: "`reqwest::Client::new()` has no default request timeout.".into(),
                    witness: "Slow or hanging upstream holds connection forever, exhausting worker pool.".into(),
                    span: span.clone(),
                },
            );
            return cur;
        }

        // Declarative Registry Call-Sink Lookup (SQL, NoSQL, FS, CMD, SSRF, Deser, rkyv, SSTI, Script, Expr, XSS, Regex, Alloc, XML)
        if let Some(spec) = self.registry.lookup_call_sink(&callee) {
            if let Some(target_arg) = ec.args.get(spec.arg_idx) {
                // Also detect predictable `/tmp/` hardcoded writes (`WARD-TEMPFILE-043`)
                if !self.is_test
                    && matches!(
                        callee.as_str(),
                        "fs::write"
                            | "std::fs::write"
                            | "tokio::fs::write"
                            | "File::create"
                            | "std::fs::File::create"
                    )
                {
                    if let Expr::Lit(ExprLit {
                        lit: Lit::Str(ls), ..
                    }) = target_arg
                    {
                        if ls.value().starts_with("/tmp/") {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::InsecureTempFile,
                                    detail: format!("Predictable hardcoded temp file `{}` created via `{callee}`.", ls.value()),
                                    witness: "Fixed `/tmp/` path is vulnerable to symlink attacks and cross-user clobbering.".into(),
                                    span: span.clone(),
                                },
                            );
                        }
                    }
                }
                if expr_is_string_literal(target_arg) {
                    if spec.literal_proves_safe {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: spec.rule,
                                sink_name: callee.clone(),
                                arg_vars: Vec::new(),
                                statically_safe_reason: Some(spec.safe_reason.clone()),
                                span: span.clone(),
                            },
                        );
                    }
                } else if spec.rule == RuleId::UnboundedAllocation
                    && expr_is_existing_collection_len(target_arg)
                {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: spec.rule,
                            sink_name: callee.clone(),
                            arg_vars: Vec::new(),
                            statically_safe_reason: Some(
                                "capacity bounded by existing in-memory `.len()`".into(),
                            ),
                            span: span.clone(),
                        },
                    );
                } else {
                    let arg_ids = collect_expr_idents(target_arg);
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: spec.rule,
                            sink_name: callee.clone(),
                            arg_vars: arg_ids.clone(),
                            statically_safe_reason: None,
                            span: span.clone(),
                        },
                    );
                    // Pack A: LLM output rendered into raw HTML (`WARD-LLMXSS-075`)
                    if spec.rule == RuleId::HtmlXss {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::UnsanitizedLlmHtmlRender,
                                sink_name: format!("LLM -> {callee}"),
                                arg_vars: arg_ids.clone(),
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
                    // Pack A: LLM output executed in shell / script / dynamic lib (`WARD-LLMEXEC-072`)
                    if matches!(spec.rule, RuleId::CommandInjection | RuleId::CodeScriptInjection) {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::UnsandboxedLlmCodeExec,
                                sink_name: format!("LLM -> {callee}"),
                                arg_vars: arg_ids.clone(),
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
                    // Pack A: MCP workspace escape (`WARD-MCPFS-077`) & Agent/RAG SSRF (`WARD-RAGSSRF-078`)
                    if self.is_mcp_tool && spec.rule == RuleId::CommandInjection {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::McpToolCommandInjection,
                                sink_name: format!("MCP tool -> {callee}"),
                                arg_vars: arg_ids.clone(),
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
                    if self.is_mcp_tool && spec.rule == RuleId::PathTraversal {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::McpWorkspaceEscape,
                                sink_name: format!("MCP workspace -> {callee}"),
                                arg_vars: arg_ids.clone(),
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
                    if self.is_agent_fetcher && spec.rule == RuleId::Ssrf {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::AgentFetcherSsrf,
                                sink_name: format!("Agent fetcher -> {callee}"),
                                arg_vars: arg_ids.clone(),
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
                    // Symlink follow before filesystem mutation (`WARD-SYMLINK-099`)
                    if !self.is_test
                        && !self.saw_symlink_check
                        && matches!(
                            callee.as_str(),
                            "fs::write"
                                | "std::fs::write"
                                | "tokio::fs::write"
                                | "fs::remove_file"
                                | "std::fs::remove_file"
                                | "tokio::fs::remove_file"
                                | "fs::set_permissions"
                                | "std::fs::set_permissions"
                        )
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::SymlinkFollowBeforeMutation,
                                sink_name: format!("symlink-unsafe {callee}"),
                                arg_vars: arg_ids,
                                statically_safe_reason: None,
                                span,
                            },
                        );
                    }
                }
            }
            return cur;
        }

        // Open Redirect sinks (with compile-time fixed relative-prefix proof)
        if matches!(
            callee.as_str(),
            "Redirect::to"
                | "Redirect::permanent"
                | "Redirect::temporary"
                | "axum::response::Redirect::to"
        ) {
            if let Some(first_arg) = ec.args.first() {
                if expr_is_string_literal(first_arg) || expr_is_safe_relative_format(first_arg) {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::OpenRedirect,
                            sink_name: callee.clone(),
                            arg_vars: Vec::new(),
                            statically_safe_reason: Some(
                                "compile-time fixed relative-path prefix (cannot alter scheme or host)".into(),
                            ),
                            span,
                        },
                    );
                } else {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::OpenRedirect,
                            sink_name: callee.clone(),
                            arg_vars: collect_expr_idents(first_arg),
                            statically_safe_reason: None,
                            span,
                        },
                    );
                }
            }
            return cur;
        }

        // Permissive CORS (`CorsLayer::permissive()`, `Cors::permissive()`)
        if !matches!(self.fn_name.as_str(), "permissive" | "very_permissive")
            && matches!(
                callee.as_str(),
                "CorsLayer::permissive"
                    | "tower_http::cors::CorsLayer::permissive"
                    | "Cors::permissive"
                    | "actix_cors::Cors::permissive"
            )
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::PermissiveCors,
                    detail: format!("{callee}() allows any origin, method and header."),
                    witness: "Cross-origin requests from arbitrary untrusted domains are permitted.".into(),
                    span,
                },
            );
            return cur;
        }

        // JWT signature bypass (`jsonwebtoken::dangerous::insecure_decode`, `Algorithm::None`)
        if !self.is_test
            && (matches!(
                callee.as_str(),
                "jsonwebtoken::dangerous::insecure_decode"
                    | "dangerous::insecure_decode"
                    | "insecure_decode"
                    | "jsonwebtoken::dangerous::insecure_decode_with_validation"
                    | "insecure_decode_with_validation"
            ) || (callee.contains("Validation::new")
                && ec
                    .args
                    .first()
                    .map(|a| compact_expr_snippet(a).contains("Algorithm::None"))
                    .unwrap_or(false)))
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::JwtSignatureBypass,
                    detail: format!("`{callee}` accepts JWT payloads without verifying cryptographic signatures."),
                    witness: "Forged JWT claims with arbitrary roles/subjects pass verification unchecked.".into(),
                    span,
                },
            );
            return cur;
        }

        // Weak cryptographic hashes (`WARD-HASH-016` / CWE-328)
        let file_l = self.file.display().to_string().to_ascii_lowercase();
        let is_rfc6455_ws = file_l.contains("/ws/")
            || file_l.contains("websocket")
            || self.fn_name.to_ascii_lowercase().contains("websocket")
            || self.fn_name.to_ascii_lowercase().contains("ws_accept");
        if !self.is_test && !is_rfc6455_ws && self.registry.is_weak_hash_call(&callee) {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::WeakCryptoHash,
                    detail: format!("Broken cryptographic hash `{callee}` invoked outside tests."),
                    witness: format!("`{callee}` is vulnerable to practical collision attacks."),
                    span,
                },
            );
            return cur;
        }

        // Broken ciphers & ECB / PKCS#1 v1.5 modes (`WARD-CIPHER-030` / CWE-327)
        if !self.is_test && self.registry.is_weak_cipher_call(&callee) {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::BrokenCipherMode,
                    detail: format!("Broken cipher or insecure mode `{callee}` invoked outside tests."),
                    witness: format!("`{callee}` leaks plaintext blocks or permits padding/key-recovery attacks."),
                    span,
                },
            );
            return cur;
        }

        // Hardcoded static IV or AEAD Nonce (`WARD-STATICIV-031` / CWE-329)
        if !self.is_test
            && matches!(
                callee.as_str(),
                "Nonce::from_slice"
                    | "aead::Nonce::from_slice"
                    | "aes_gcm::Nonce::from_slice"
                    | "chacha20poly1305::Nonce::from_slice"
            )
            && ec.args.first().map(expr_is_byte_or_const_array).unwrap_or(false)
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::StaticIvOrNonce,
                    detail: format!("Hardcoded constant byte slice passed to `{callee}`."),
                    witness: "Reusing a static AEAD nonce compromises confidentiality and forgery protection.".into(),
                    span,
                },
            );
            return cur;
        }

        // Hardcoded cryptographic signing/encryption key literal (`WARD-HARDKEY-034` / CWE-321)
        if !self.is_test
            && matches!(
                callee.as_str(),
                "EncodingKey::from_secret"
                    | "DecodingKey::from_secret"
                    | "jsonwebtoken::EncodingKey::from_secret"
                    | "jsonwebtoken::DecodingKey::from_secret"
                    | "Hmac::new_from_slice"
                    | "Aes256Gcm::new_from_slice"
                    | "Aes128Gcm::new_from_slice"
                    | "ChaCha20Poly1305::new_from_slice"
            )
            && ec
                .args
                .first()
                .map(|a| expr_is_byte_or_const_array(a) || expr_is_string_literal(a))
                .unwrap_or(false)
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::HardcodedCryptoKey,
                    detail: format!("Hardcoded literal key passed to `{callee}` outside test code."),
                    witness: "Static cryptographic key committed in source enables offline forgery/decryption.".into(),
                    span,
                },
            );
            return cur;
        }

        // Weak RSA key size < 2048 bits (`WARD-WEAKKEY-032` / CWE-326)
        if !self.is_test
            && (callee == "RsaPrivateKey::new" || callee == "rsa::RsaPrivateKey::new")
        {
            if let Some(bits) = ec.args.get(1).and_then(expr_int_value) {
                if bits < 2048 {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::WeakAsymmetricKeySize,
                            detail: format!("RSA key size `{bits}` bits is below the 2048-bit security floor."),
                            witness: format!("{bits}-bit RSA modulus is vulnerable to practical factorization."),
                            span,
                        },
                    );
                    return cur;
                }
            }
        }

        // Weak password KDF (`WARD-WEAKKDF-033` / CWE-916)
        if !self.is_test {
            if matches!(callee.as_str(), "bcrypt::hash" | "bcrypt::hash_with_salt") {
                if let Some(cost) = ec.args.get(1).and_then(expr_int_value) {
                    if cost < 10 {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::WeakPasswordKdf,
                                detail: format!("`{callee}` uses weak bcrypt cost factor `{cost}` (< 10)."),
                                witness: "Low bcrypt cost enables rapid offline GPU password cracking.".into(),
                                span,
                            },
                        );
                        return cur;
                    }
                }
            }
            if matches!(callee.as_str(), "Sha256::digest" | "sha2::Sha256::digest" | "blake3::hash") {
                let arg_txt = ec
                    .args
                    .first()
                    .map(|a| compact_expr_snippet(a).to_ascii_lowercase())
                    .unwrap_or_default();
                if arg_txt.contains("password") || arg_txt.contains("passwd") {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::WeakPasswordKdf,
                            detail: format!("Fast unsalted hash `{callee}` used directly on password input."),
                            witness: "Fast cryptographic hashes lack memory hardness and enable billions of guesses/sec on GPUs.".into(),
                            span,
                        },
                    );
                    return cur;
                }
            }
        }

        // Debug / env-flag authentication bypass (`WARD-AUTHBYPASS-029` / CWE-288)
        if !self.is_test && matches!(callee.as_str(), "env::var" | "std::env::var" | "env::var_os") {
            if let Some(Expr::Lit(ExprLit {
                lit: Lit::Str(ls), ..
            })) = ec.args.first()
            {
                let v = ls.value().to_ascii_uppercase();
                if matches!(
                    v.as_str(),
                    "SKIP_AUTH" | "DISABLE_AUTH" | "AUTH_BYPASS" | "BYPASS_AUTH" | "NO_AUTH"
                ) {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::DebugAuthBypass,
                            detail: format!("Environment variable `{v}` used as an authentication bypass toggle."),
                            witness: format!("Setting `{v}=1` disables authentication checks in production."),
                            span,
                        },
                    );
                    return cur;
                }
            }
        }

        // Deprecated / uninitialized memory UB (`WARD-UNINIT-037` / CWE-908)
        if !self.is_test
            && matches!(
                callee.as_str(),
                "mem::uninitialized" | "std::mem::uninitialized" | "core::mem::uninitialized"
            )
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::UninitializedMemoryUb,
                    detail: format!("`{callee}()` creates immediately invalid uninitialized memory (UB)."),
                    witness: "Constructing uninitialized values causes instant Rust undefined behavior.".into(),
                    span,
                },
            );
            return cur;
        }

        // World-writable permissions `0o777` / `0o666` (`WARD-CHMOD-044` / CWE-732)
        if !self.is_test
            && (callee == "Permissions::from_mode"
                || callee == "std::os::unix::fs::PermissionsExt::from_mode")
        {
            if let Some(mode) = ec.args.first().and_then(expr_int_value) {
                if (mode & 0o002) != 0 {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::WorldWritablePermissions,
                            detail: format!("World-writable permission mode `0o{mode:o}` set via `{callee}`."),
                            witness: "Any local user or compromised process can modify the world-writable file.".into(),
                            span,
                        },
                    );
                    return cur;
                }
            }
        }

        // Disabled HTTP body size limits (`WARD-BODYLIMIT-045` / CWE-770)
        if !self.is_test
            && (callee == "DefaultBodyLimit::disable"
                || callee == "axum::extract::DefaultBodyLimit::disable"
                || ((callee == "to_bytes" || callee == "axum::body::to_bytes")
                    && ec
                        .args
                        .get(1)
                        .map(|a| compact_expr_snippet(a).contains("usize::MAX"))
                        .unwrap_or(false)))
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::DisabledBodyLimit,
                    detail: format!("`{callee}` disables HTTP request body size limits."),
                    witness: "Single unbounded POST request exhausts server memory (OOM DoS).".into(),
                    span,
                },
            );
            return cur;
        }

        // Memory leak inside HTTP handler (`WARD-LEAK-047` / CWE-401)
        if self.is_handler_like
            && !self.is_test
            && matches!(
                callee.as_str(),
                "Box::leak" | "Vec::leak" | "String::leak" | "mem::forget" | "std::mem::forget"
            )
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::HandlerMemoryLeak,
                    detail: format!("`{callee}` called inside request handler leaks heap memory permanently."),
                    witness: "Repeated requests leak memory without bound until OOM kill.".into(),
                    span,
                },
            );
            return cur;
        }

        // Blocking call inside `async fn` (`WARD-ASYNCBLOCK-048` / CWE-400)
        if self.is_async
            && !self.is_test
            && (matches!(callee.as_str(), "std::thread::sleep" | "thread::sleep")
                || callee.starts_with("reqwest::blocking::"))
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::BlockingCallInAsync,
                    detail: format!("Blocking call `{callee}` invoked inside `async fn`."),
                    witness: "Blocks Tokio worker thread and starves concurrent async tasks.".into(),
                    span,
                },
            );
            return cur;
        }

        // Deterministic / constant-seed PRNG (`seed_from_u64(0)`, `SmallRng` in security function)
        if !self.is_test {
            let is_const_seed = (callee.ends_with("::seed_from_u64") || short == "seed_from_u64")
                && ec
                    .args
                    .first()
                    .map(expr_is_int_literal)
                    .unwrap_or(false);
            let is_weak_rng_in_sec_fn = is_security_rng_context("", &self.fn_name)
                && (callee.contains("SmallRng::")
                    || callee.starts_with("fastrand::")
                    || callee.starts_with("oorandom::"));
            if is_const_seed || is_weak_rng_in_sec_fn {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::InsecurePrng,
                        detail: format!(
                            "Predictable or non-cryptographic PRNG `{callee}` used outside tests."
                        ),
                        witness: format!(
                            "Deterministic/non-CSPRNG state in `{callee}` allows offline output prediction."
                        ),
                        span,
                    },
                );
                return cur;
            }
        }

        // Unsafe memory sinks when inside `unsafe { ... }`
        if self.in_unsafe
            && matches!(
                short,
                "from_raw_parts"
                    | "from_raw_parts_mut"
                    | "transmute"
                    | "copy_nonoverlapping"
                    | "write_bytes"
            )
        {
            self.push_stmt(
                cur,
                IrStmt::Sink {
                    rule: RuleId::UnsafeTaintedReach,
                    sink_name: format!("unsafe {callee}"),
                    arg_vars: all_arg_vars,
                    statically_safe_reason: None,
                    span,
                },
            );
        }

        cur
    }

    fn lower_method_call_expr(&mut self, mut cur: BlockId, emc: &ExprMethodCall) -> BlockId {
        // Detect Axum Router chains before recursing
        let method = emc.method.to_string();
        let routes_before = self.discovered_routes.len();
        if method == "route" && emc.args.len() >= 2 {
            self.extract_axum_route(emc);
        }

        cur = self.lower_expr(cur, &emc.receiver);
        let is_pred_method = matches!(
            method.as_str(),
            "starts_with" | "ends_with" | "contains" | "strip_prefix" | "strip_suffix"
        );
        let prev_pred = self.in_predicate_arg;
        if is_pred_method {
            self.in_predicate_arg = true;
        }
        for arg in &emc.args {
            cur = self.lower_expr(cur, arg);
        }
        self.in_predicate_arg = prev_pred;

        // Propagate Axum `.route_layer(...)` / `.layer(...)` auth middleware to routes in this builder chain
        if matches!(method.as_str(), "route_layer" | "layer") && !emc.args.is_empty() {
            let layer_txt = compact_expr_snippet(&emc.args[0]).to_ascii_lowercase();
            let is_auth_layer = layer_txt.contains("auth")
                || layer_txt.contains("session")
                || layer_txt.contains("jwt")
                || layer_txt.contains("bearer");
            if is_auth_layer {
                for r in &mut self.discovered_routes[routes_before..] {
                    r.middleware_auth = true;
                }
            }
            let is_csrf_layer = layer_txt.contains("csrf") || layer_txt.contains("origin");
            if is_csrf_layer {
                for r in &mut self.discovered_routes[routes_before..] {
                    r.middleware_csrf = true;
                }
            }
            let is_rl_layer = layer_txt.contains("governor")
                || layer_txt.contains("rate_limit")
                || layer_txt.contains("ratelimit")
                || layer_txt.contains("throttle");
            if is_rl_layer {
                for r in &mut self.discovered_routes[routes_before..] {
                    r.middleware_rate_limit = true;
                }
            }
        }

        // Propagate Axum `.nest("/prefix", sub_router)` prefix onto nested routes
        if method == "nest" && emc.args.len() >= 2 {
            if let Some(prefix) = resolve_route_path_expr(&emc.args[0], self.const_paths) {
                let p_trim = prefix.trim_end_matches('/');
                if !p_trim.is_empty() {
                    // Only prefix routes discovered inside the 2nd arg (the nested sub-router)
                    for r in &mut self.discovered_routes[routes_before..] {
                        if !r.path.starts_with(p_trim) {
                            r.path = format!("{p_trim}{}", r.path);
                        }
                    }
                }
            }
        }

        // Detect disabled TLS verification (`danger_accept_invalid_certs(true)`, `NoCertificateVerification`)
        if !self.is_test {
            // Whole-function method tracking for v0.7.0 structural rules
            let m_l = method.to_ascii_lowercase();
            let recv_l_track = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
            if m_l == "metadata" || m_l == "extensions" {
                self.saw_grpc_auth = true;
            }
            if m_l == "exchange_code" {
                self.saw_oauth_exchange = true;
            }
            if m_l == "set_pkce_verifier" || m_l == "pkce_verifier" {
                self.saw_oauth_state_or_pkce = true;
            }
            if m_l == "consume_fuel" || m_l == "epoch_interruption" {
                self.saw_wasm_fuel_or_epoch = true;
            }
            if m_l.contains("rate_limit")
                || m_l.contains("check_rate")
                || m_l.contains("throttle")
                || recv_l_track.contains("limiter")
                || recv_l_track.contains("rate_limit")
                || recv_l_track.contains("throttle")
                || recv_l_track.contains("governor")
            {
                self.saw_rate_limit = true;
            }
            if m_l.contains("verify_password") || m_l.contains("verify_totp") || m_l.contains("verify_otp") {
                self.saw_password_or_otp_verify = true;
            }
            if m_l.contains("acquire") {
                self.saw_semaphore_or_joinset = true;
            }
            if m_l == "verify_tls13_signature" || m_l == "verify_tls12_signature" || m_l == "verify_for_usage" {
                self.saw_real_x509_verify = true;
            }
            let arg0_txt = emc
                .args
                .first()
                .map(|a| compact_expr_snippet(a).to_ascii_lowercase())
                .unwrap_or_default();

            // GraphQL Schema::build().finish() without limit_depth/limit_complexity (`WARD-GQLDEPTH-104`)
            if method == "finish" {
                let recv_l = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
                if recv_l.contains("schema::build(")
                    && !recv_l.contains("limit_depth(")
                    && !recv_l.contains("limit_complexity(")
                {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::GraphqlNoDepthLimit,
                            detail: "`Schema::build(...).finish()` constructs a GraphQL schema without `.limit_depth()` or `.limit_complexity()`.".into(),
                            witness: "Deeply nested GraphQL query triggers exponential resolver CPU/memory exhaustion.".into(),
                            span: self.span_of(emc),
                        },
                    );
                }
            }
            // GraphQL introspection / playground enabled explicitly (`WARD-GQLINTROSPECT-105`)
            if matches!(method.as_str(), "enable_introspection" | "enable_playground") {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::GraphqlIntrospectionEnabled,
                        detail: format!("`.{method}()` explicitly exposes GraphQL schema introspection or interactive playground."),
                        witness: "Unauthenticated `__schema` query dumps all private types and mutation signatures.".into(),
                        span: self.span_of(emc),
                    },
                );
            }
            // AWS S3 public bucket/object ACL (`WARD-S3ACL-109`)
            if method == "acl"
                && (arg0_txt.contains("publicread") || arg0_txt.contains("public_read"))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::S3PublicBucketAcl,
                        detail: format!("S3 `.acl({arg0_txt})` makes object or bucket publicly readable."),
                        witness: "Public-read ACL exposes sensitive S3 data to unauthenticated internet users.".into(),
                        span: self.span_of(emc),
                    },
                );
            }
            // OIDC ID-token nonce bypass (`id_token.claims(&verifier, |_| Ok(()))`) (`WARD-OIDCNONCE-112`)
            if method == "claims" && emc.args.len() >= 2 {
                if let Expr::Closure(cl) = &emc.args[1] {
                    let body_l = compact_expr_snippet(&cl.body).to_ascii_lowercase();
                    if body_l == "ok(())" || body_l == "ok()" {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::OidcNonceBypass,
                                detail: "OIDC `.claims()` passes a no-op closure `|_| Ok(())` that skips `nonce` verification.".into(),
                                witness: "Replayed OIDC ID tokens pass authentication without matching session nonce.".into(),
                                span: self.span_of(emc),
                            },
                        );
                    }
                }
            }
            // Unchecked redirect policy on SSRF-sensitive agent fetcher (`WARD-SSRFREDIRECT-113`)
            if self.is_agent_fetcher
                && method == "redirect"
                && (arg0_txt.contains("policy::limited") || arg0_txt.contains("policy::default"))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::HttpClientUncheckedRedirect,
                        detail: format!("Agent/SSRF fetcher enables `.redirect({arg0_txt})` without a custom SSRF-checking redirect policy."),
                        witness: "Attacker URL redirects `302 -> http://169.254.169.254/` bypassing initial URL check.".into(),
                        span: self.span_of(emc),
                    },
                );
            }
            // OpenSSL `SslVerifyMode::NONE` (`WARD-CERTPIN-115`)
            if method == "set_verify" && arg0_txt.contains("sslverifymode::none") {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::OpenSslVerifyNone,
                        detail: "OpenSSL `.set_verify(SslVerifyMode::NONE)` disables TLS peer certificate validation.".into(),
                        witness: "Active MitM attacker can intercept TLS traffic with any self-signed certificate.".into(),
                        span: self.span_of(emc),
                    },
                );
            }
            // Cookie `SameSite::None` without `secure(true)` (`WARD-COOKIESAMESITE-116`)
            if method == "same_site" && arg0_txt.contains("samesite::none") {
                let recv_l = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
                if !recv_l.contains(".secure(true)") {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::CookieSameSiteNoneInsecure,
                            detail: "Cookie sets `.same_site(SameSite::None)` without pairing `.secure(true)`.".into(),
                            witness: "Cross-site cookie without Secure flag is rejected by modern browsers or sent over HTTP.".into(),
                            span: self.span_of(emc),
                        },
                    );
                }
            }
            // Weak `Ordering::Relaxed` on lock/spinlock `compare_exchange` (`WARD-ATOMICORDER-126`)
            if matches!(method.as_str(), "compare_exchange" | "compare_exchange_weak") && emc.args.len() >= 3 {
                let recv_l = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
                let ord_l = compact_expr_snippet(&emc.args[2]).to_ascii_lowercase();
                if (recv_l.contains("lock") || recv_l.contains("spin") || recv_l.contains("mutex"))
                    && ord_l.contains("ordering::relaxed")
                {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::WeakAtomicLockOrdering,
                            detail: format!("Lock primitive `{}` uses `Ordering::Relaxed` on `{method}` success.", compact_expr_snippet(&emc.receiver)),
                            witness: "Relaxed memory ordering allows CPU reordering across critical section boundaries.".into(),
                            span: self.span_of(emc),
                        },
                    );
                }
            }
            // Panic / unwrap inside `impl Drop::drop` (`WARD-DROPABORT-134`)
            if self.is_drop_impl && matches!(method.as_str(), "unwrap" | "expect") {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::PanicInsideDropImpl,
                        detail: format!("`.{method}()` inside `Drop::drop` triggers double-panic process abort if called during unwinding."),
                        witness: "Unwinding panic calls `drop()`, which panics again and aborts the entire process.".into(),
                        span: self.span_of(emc),
                    },
                );
            }
            // Weak RNG passed to `.sign_with_rng(...)` (`WARD-WEAKSIGNRNG-139`)
            if method == "sign_with_rng" && emc.args.iter().any(expr_is_weak_prng) {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::WeakRngInCryptoSigning,
                        detail: "Non-CSPRNG or fixed-seed RNG passed to `.sign_with_rng()`.".into(),
                        witness: "Predictable ECDSA/DSA signing nonce allows algebraic private key recovery.".into(),
                        span: self.span_of(emc),
                    },
                );
            }
            // WASI `preopened_dir("/" | "/etc" | "/root")` host root mount (`WARD-WASMHOSTROOT-146`)
            if method == "preopened_dir" && !emc.args.is_empty() {
                if let Expr::Lit(ExprLit {
                    lit: Lit::Str(ls), ..
                }) = &emc.args[0]
                {
                    let p = ls.value();
                    if matches!(p.as_str(), "/" | "/etc" | "/root" | "/var" | "/home") {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::WasiHostRootMount,
                                detail: format!("WASI `.preopened_dir(\"{p}\", ...)` exposes sensitive host directory to WASM guest."),
                                witness: format!("Untrusted WASM sandbox reads arbitrary host files under `{p}`."),
                                span: self.span_of(emc),
                            },
                        );
                    }
                }
            }
            if matches!(
                method.as_str(),
                "danger_accept_invalid_certs"
                    | "danger_accept_invalid_hostnames"
                    | "tls_danger_accept_invalid_certs"
            ) && arg0_txt.contains("true")
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::DisabledTlsVerification,
                        detail: format!(
                            "`.{method}(true)` disables TLS certificate/hostname validation."
                        ),
                        witness: "Any active network MitM with a self-signed certificate can intercept TLS traffic.".into(),
                        span: self.span_of(emc),
                    },
                );
            }
            if method == "with_custom_certificate_verifier"
                && (arg0_txt.contains("nocertificate")
                    || arg0_txt.contains("skipserver")
                    || arg0_txt.contains("insecure")
                    || arg0_txt.contains("acceptall"))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::DisabledTlsVerification,
                        detail: "Custom rustls certificate verifier skips server certificate checks.".into(),
                        witness: "TLS connections accept arbitrary untrusted certificates without failing handshake.".into(),
                        span: self.span_of(emc),
                    },
                );
            }
            // Detect JWT signature validation disabled
            if method == "insecure_disable_signature_validation" {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::JwtSignatureBypass,
                        detail: "`.insecure_disable_signature_validation()` disables JWT cryptographic signature verification.".into(),
                        witness: "Attacker-forged JWT claims are accepted as authentic without verifying the signature.".into(),
                        span: self.span_of(emc),
                    },
                );
            }
            // Detect `CString::new(...).as_ptr()` only when bound in `lower_assignment` (handled there to avoid FPs on valid inline FFI arguments)
            // Detect unbounded decompression bomb (`GzDecoder::new(...).read_to_end(...)` without `.take(...)`)
            if matches!(method.as_str(), "read_to_end" | "read_to_string") {
                let recv_txt = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
                let is_decomp = recv_txt.contains("gzdecoder")
                    || recv_txt.contains("zlibdecoder")
                    || recv_txt.contains("deflatedecoder")
                    || recv_txt.contains("zstd::decoder")
                    || recv_txt.contains("brotlidecompressor");
                if is_decomp && !recv_txt.contains(".take(") {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::DecompressionBomb,
                            detail: format!("Decompressor `.{method}()` called without a `.take(MAX_BYTES)` cap."),
                            witness: "Small compressed payload expands to gigabytes in RAM, crashing the service.".into(),
                            span: self.span_of(emc),
                        },
                    );
                }
            }
            // Detect cleartext HTTP with Authorization/Bearer/Basic credentials (`WARD-CLEARTEXT-035`)
            if matches!(method.as_str(), "bearer_auth" | "basic_auth") {
                let recv_txt = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
                if recv_txt.contains("\"http://")
                    && !recv_txt.contains("http://localhost")
                    && !recv_txt.contains("http://127.0.0.1")
                    && !recv_txt.contains("http://[::1]")
                {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::CleartextSecretTransmission,
                            detail: format!("`.{method}(...)` sends credentials over unencrypted `http://`."),
                            witness: "Authorization header transmitted in cleartext over the network.".into(),
                            span: self.span_of(emc),
                        },
                    );
                }
            }
            // Detect weak TLS 1.0 / 1.1 downgrade (`WARD-OLDTLS-036`)
            if matches!(method.as_str(), "min_tls_version" | "min_protocol_version")
                && (arg0_txt.contains("tls_1_0")
                    || arg0_txt.contains("tls_1_1")
                    || arg0_txt.contains("tlsv10")
                    || arg0_txt.contains("tlsv11"))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::WeakTlsProtocolVersion,
                        detail: format!("`.{method}({arg0_txt})` permits deprecated TLS 1.0/1.1."),
                        witness: "Network attacker can downgrade TLS connections to broken cipher suites.".into(),
                        span: self.span_of(emc),
                    },
                );
            }
            // Detect uncaught `.unwrap()` / `.expect()` inside `extern "C"` FFI boundary (`WARD-FFIPANIC-039`)
            if self.is_extern_c
                && !self.in_catch_unwind
                && matches!(method.as_str(), "unwrap" | "expect")
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::FfiUncaughtPanicUb,
                        detail: format!("`.{method}()` inside `extern \"C\"` function without `catch_unwind`."),
                        witness: "Unwinding across C FFI boundary triggers immediate undefined behavior.".into(),
                        span: self.span_of(emc),
                    },
                );
            }
            // Detect insecure cookie security flags (`http_only(false)` / `secure(false)` on cookie builders)
            if matches!(method.as_str(), "http_only" | "secure") && arg0_txt == "false" {
                let recv_txt = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
                if recv_txt.contains("cookie") {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::InsecureCookieFlags,
                            detail: format!(
                                "Cookie configured with `.{method}(false)`, weakening browser cookie protection."
                            ),
                            witness: if method == "http_only" {
                                "Client-side JavaScript (including XSS payloads) can read document.cookie.".into()
                            } else {
                                "Browser may transmit the cookie over unencrypted plaintext HTTP.".into()
                            },
                            span: self.span_of(emc),
                        },
                    );
                }
            }
            // Track MaybeUninit write/ptr initialization & detect `MaybeUninit::uninit().assume_init()` (`WARD-ASSUMEINIT-088`)
            if matches!(method.as_str(), "write" | "as_mut_ptr") {
                for v in collect_expr_idents(&emc.receiver) {
                    self.uninit_vars.remove(&v);
                }
            }
            if method == "assume_init" {
                let recv_txt = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
                let recv_ids = collect_expr_idents(&emc.receiver);
                let is_array_of_maybe_uninit = expr_is_array_of_maybe_uninit(&emc.receiver);
                if !is_array_of_maybe_uninit
                    && (recv_txt.contains("maybeuninit::uninit(")
                        || recv_ids.iter().any(|v| self.uninit_vars.contains(v)))
                {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::MaybeUninitWithoutWrite,
                            detail: format!(
                                "`{}.assume_init()` invoked without a dominating `.write()` initialization.",
                                compact_expr_snippet(&emc.receiver)
                            ),
                            witness: "Reading uninitialized memory via `assume_init()` triggers immediate Rust undefined behavior.".into(),
                            span: self.span_of(emc),
                        },
                    );
                }
            }
            // Detect AEAD nonce reuse (zeroed/literal nonce or duplicate nonce variable in `.encrypt()`) (`WARD-NONCEREUSE-095`)
            if matches!(method.as_str(), "encrypt" | "encrypt_in_place") && !emc.args.is_empty() {
                let recv_l = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
                if recv_l.contains("cipher")
                    || recv_l.contains("aead")
                    || recv_l.contains("gcm")
                    || recv_l.contains("chacha")
                    || recv_l.contains("aes")
                {
                    let n_txt = compact_expr_snippet(&emc.args[0]).to_ascii_lowercase();
                    let is_zero_or_lit = n_txt.contains("default()")
                        || n_txt.contains("[0")
                        || expr_is_byte_or_const_array(&emc.args[0]);
                    if is_zero_or_lit {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::AeadNonceReuse,
                                detail: format!("AEAD `.{method}()` uses a constant or zeroed nonce (`{n_txt}`)."),
                                witness: "Reusing a constant AEAD nonce leaks XOR of plaintexts and breaks authentication key.".into(),
                                span: self.span_of(emc),
                            },
                        );
                    } else if let Some(n_var) = expr_single_ident(&emc.args[0]) {
                        if !self.used_aead_nonces.insert(n_var.clone()) {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::AeadNonceReuse,
                                    detail: format!("AEAD nonce `{n_var}` reused across multiple `.{method}()` calls."),
                                    witness: format!("Two ciphertexts encrypted under the same key and nonce `{n_var}` recover plaintext XOR and GHASH/Poly1305 key."),
                                    span: self.span_of(emc),
                                },
                            );
                        }
                    }
                }
            }
            // Track symlink/canonical checks & bearer/cookie header checks
            if matches!(method.as_str(), "is_symlink" | "symlink_metadata" | "canonicalize" | "custom_flags") {
                self.saw_symlink_check = true;
            }
            if method == "backtrace" && self.is_handler_like {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::BacktraceExposureInResponse,
                        detail: "`.backtrace()` accessed inside HTTP request handler risks leaking internal stack traces.".into(),
                        witness: "Internal module paths and frames returned in HTTP error body.".into(),
                        span: self.span_of(emc),
                    },
                );
            }
            // Detect Mass Assignment / Overposting: binding privileged fields directly from `Json<...>` / `Form<...>` (`WARD-MASSASSIGN-092`)
            if self.is_handler_like
                && !self.json_vars.is_empty()
                && !is_admin_or_internal_fn(&self.fn_name)
                && matches!(method.as_str(), "bind" | "set" | "update" | "save")
                && !emc.args.is_empty()
            {
                let a0 = &emc.args[0];
                if let Some((base_var, priv_field)) = expr_privileged_json_field(a0, &self.json_vars) {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::MassAssignmentOverposting,
                            detail: format!(
                                "Untrusted request field `{base_var}.{priv_field}` bound directly into persistence `.{method}()` in non-admin handler `{}`.",
                                self.fn_name
                            ),
                            witness: format!(
                                "Client-supplied `\"{priv_field}\"` in JSON/Form payload escalates privileges or modifies protected account attributes."
                            ),
                            span: self.span_of(emc),
                        },
                    );
                }
            }
            // Detect integer overflow / narrowing truncation on `.set_len()` / `.reserve()` (`WARD-INTOVERFLOW-085` & `WARD-TRUNCATION-086`)
            if matches!(method.as_str(), "set_len" | "reserve" | "reserve_exact") && !emc.args.is_empty() {
                let size_arg = &emc.args[0];
                if expr_is_unchecked_mul_or_add(size_arg) {
                    let arg_ids = collect_expr_idents(size_arg);
                    if !arg_ids.is_empty() {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::UntrustedIntegerOverflowAlloc,
                                sink_name: format!(".{method}(unchecked arithmetic)"),
                                arg_vars: arg_ids,
                                statically_safe_reason: None,
                                span: self.span_of(emc),
                            },
                        );
                    }
                }
                let size_ids = collect_expr_idents(size_arg);
                if expr_is_narrowing_cast(size_arg)
                    || size_ids.iter().any(|v| self.narrowed_vars.contains(v))
                {
                    if !size_ids.is_empty() {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::UnsafeNumericTruncation,
                                sink_name: format!(".{method}(narrowed cast)"),
                                arg_vars: size_ids,
                                statically_safe_reason: None,
                                span: self.span_of(emc),
                            },
                        );
                    }
                }
            }
        }

        // Detect Actix/HTTP HTML response body XSS + LLM HTML XSS (`.content_type("text/html").body(tainted)`)
        if method == "body" && !emc.args.is_empty() {
            let recv_txt = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
            if recv_txt.contains("text/html") && !expr_is_string_literal(&emc.args[0]) {
                let ids = collect_expr_idents(&emc.args[0]);
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::HtmlXss,
                        sink_name: "HttpResponse(text/html)::body()".into(),
                        arg_vars: ids.clone(),
                        statically_safe_reason: None,
                        span: self.span_of(emc),
                    },
                );
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::UnsanitizedLlmHtmlRender,
                        sink_name: "LLM -> HttpResponse(text/html)::body()".into(),
                        arg_vars: ids,
                        statically_safe_reason: None,
                        span: self.span_of(emc),
                    },
                );
            }
        }

        // Detect `allow_origin(Any)` combined with `allow_credentials(true)`
        if method == "allow_credentials" && !emc.args.is_empty() {
            let arg_txt = compact_expr_snippet(&emc.args[0]).to_ascii_lowercase();
            let recv_txt = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
            if arg_txt.contains("true")
                && (recv_txt.contains("allow_origin(any") || recv_txt.contains("permissive"))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::PermissiveCors,
                        detail: "CORS allows wildcard origin (`Any`) together with `allow_credentials(true)`.".into(),
                        witness: "Any external origin can send authenticated cross-site requests with cookies/credentials.".into(),
                        span: self.span_of(emc),
                    },
                );
            }
        }

        let span = self.span_of(emc);
        let recv_vars = collect_expr_idents(&emc.receiver);
        let arg_vars: Vec<String> = emc.args.iter().flat_map(collect_expr_idents).collect();

        // Emit method call for interprocedural tracking
        self.push_stmt(
            cur,
            IrStmt::Call {
                callee: method.clone(),
                args: arg_vars.clone(),
                checked_error: false,
                span: span.clone(),
            },
        );

        // 1. Rust's infamous `PathBuf::join(tainted)` / `PathBuf::push(tainted)` absolute-path overwrite trap
        if matches!(method.as_str(), "join" | "push") && emc.args.len() == 1 {
            let recv_text = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
            let is_plural_vec = method == "push"
                && (recv_text.ends_with("paths")
                    || recv_text.ends_with("files")
                    || recv_text.ends_with("dirs")
                    || recv_text.ends_with("roots")
                    || recv_text.ends_with("uploads"));
            let looks_like_path = !is_plural_vec
                && (recv_text.contains("path")
                    || recv_text.contains("dir")
                    || recv_text.contains("root")
                    || recv_text.contains("base")
                    || recv_text.contains("upload")
                    || recv_text.contains("file"));
            if looks_like_path && !expr_is_string_literal(&emc.args[0]) {
                let arg_ids = collect_expr_idents(&emc.args[0]);
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::PathTraversal,
                        sink_name: format!("PathBuf::{method}"),
                        arg_vars: arg_ids.clone(),
                        statically_safe_reason: None,
                        span: span.clone(),
                    },
                );
                // Also check Zip Slip specifically when archive entry path flows into join/push
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::ZipSlipTraversal,
                        sink_name: format!("PathBuf::{method} (archive entry)"),
                        arg_vars: arg_ids.clone(),
                        statically_safe_reason: None,
                        span: span.clone(),
                    },
                );
                if self.is_mcp_tool {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::McpWorkspaceEscape,
                            sink_name: format!("MCP workspace PathBuf::{method}"),
                            arg_vars: arg_ids,
                            statically_safe_reason: None,
                            span,
                        },
                    );
                }
                return cur;
            }
        }

        // Track `headers.get("origin")` / `COOKIE` / `AUTHORIZATION` header reads
        if method == "get" && !emc.args.is_empty() {
            let a0 = compact_expr_snippet(&emc.args[0]).to_ascii_lowercase();
            if a0.contains("origin") || a0.contains("sec-fetch-site") || a0.contains("csrf") {
                self.saw_origin_check = true;
            }
            if a0.contains("authorization") {
                self.saw_bearer_auth = true;
            }
        }

        // 2. Declarative Registry Method-Sink Lookup (SQL, SSTI, Script eval, LDAP, Email, CSV, XML, Upload)
        let recv_lower = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
        if let Some(spec) = self.registry.lookup_method_sink(&method, &recv_lower) {
            if spec.rule == RuleId::UnrestrictedFileUpload && emc.args.is_empty() {
                // `field.file_name()` introduces UPLOAD taint handled cleanly; skip argless sink
            } else if let Some(target_arg) = emc.args.get(spec.arg_idx) {
                if expr_is_string_literal(target_arg) {
                    if spec.literal_proves_safe {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: spec.rule,
                                sink_name: format!(".{method}()"),
                                arg_vars: Vec::new(),
                                statically_safe_reason: Some(spec.safe_reason.clone()),
                                span,
                            },
                        );
                    }
                } else {
                    let target_ids = collect_expr_idents(target_arg);
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: spec.rule,
                            sink_name: format!(".{method}()"),
                            arg_vars: target_ids.clone(),
                            statically_safe_reason: None,
                            span: span.clone(),
                        },
                    );
                    if matches!(spec.rule, RuleId::CodeScriptInjection | RuleId::CommandInjection) {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::UnsandboxedLlmCodeExec,
                                sink_name: format!("LLM -> .{method}()"),
                                arg_vars: target_ids,
                                statically_safe_reason: None,
                                span,
                            },
                        );
                    }
                }
                return cur;
            }
        }

        // 3. Shell-mode Command injection & Argument Injection (`Command::new("git"|"tar"|"rsync"|"ssh").arg(tainted)` without `--`)
        if matches!(method.as_str(), "arg" | "args") && !emc.args.is_empty() {
            let chain_txt = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
            let is_shell_cmd = chain_txt.contains("command::new")
                && (chain_txt.contains("\"sh\"")
                    || chain_txt.contains("\"bash\"")
                    || chain_txt.contains("\"zsh\"")
                    || chain_txt.contains("\"dash\"")
                    || chain_txt.contains("\"cmd\"")
                    || chain_txt.contains("\"powershell\"")
                    || chain_txt.contains("\"pwsh\""));
            if is_shell_cmd && !expr_is_string_literal(&emc.args[0]) {
                let ids = collect_expr_idents(&emc.args[0]);
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::CommandInjection,
                        sink_name: format!("Command::shell.{method}()"),
                        arg_vars: ids.clone(),
                        statically_safe_reason: None,
                        span: span.clone(),
                    },
                );
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::UnsandboxedLlmCodeExec,
                        sink_name: format!("LLM -> Command::shell.{method}()"),
                        arg_vars: ids,
                        statically_safe_reason: None,
                        span,
                    },
                );
                return cur;
            }
            let is_flag_sensitive_cmd = chain_txt.contains("command::new")
                && (chain_txt.contains("\"git\"")
                    || chain_txt.contains("\"tar\"")
                    || chain_txt.contains("\"rsync\"")
                    || chain_txt.contains("\"ssh\"")
                    || chain_txt.contains("\"curl\"")
                    || chain_txt.contains("\"find\""))
                && !chain_txt.contains("\"--\"");
            if is_flag_sensitive_cmd && !expr_is_string_literal(&emc.args[0]) {
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::CommandArgumentInjection,
                        sink_name: format!("Command::flag_arg.{method}()"),
                        arg_vars: collect_expr_idents(&emc.args[0]),
                        statically_safe_reason: None,
                        span,
                    },
                );
                return cur;
            }
        }

        // 4. Outbound HTTP client SSRF (`client.get/post/put/delete/request(tainted)`)
        if matches!(
            method.as_str(),
            "get" | "post" | "put" | "patch" | "delete" | "request"
        ) && !emc.args.is_empty()
        {
            let recv_txt = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
            let is_http_client = recv_txt.contains("client")
                || recv_txt.contains("http")
                || recv_txt.contains("reqwest");
            let url_arg_idx = if method == "request" && emc.args.len() >= 2 {
                1
            } else {
                0
            };
            if is_http_client && !expr_is_string_literal(&emc.args[url_arg_idx]) {
                let ids = collect_expr_idents(&emc.args[url_arg_idx]);
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::Ssrf,
                        sink_name: format!("HttpClient::{method}()"),
                        arg_vars: ids.clone(),
                        statically_safe_reason: None,
                        span: span.clone(),
                    },
                );
                if self.is_agent_fetcher {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::AgentFetcherSsrf,
                            sink_name: format!("Agent fetcher HttpClient::{method}()"),
                            arg_vars: ids,
                            statically_safe_reason: None,
                            span,
                        },
                    );
                }
                return cur;
            }
        }

        // 5. Lock poisoning (`mutex.lock().unwrap()`) & remote panic DoS inside handlers
        if self.is_handler_like
            && !self.is_test
            && matches!(method.as_str(), "unwrap" | "expect")
            && !recv_vars.is_empty()
        {
            let recv_txt = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
            if recv_txt.ends_with(".lock()")
                || recv_txt.ends_with(".read()")
                || recv_txt.ends_with(".write()")
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::HandlerLockPoisoning,
                        detail: format!("`{recv_txt}.{method}()` panics on poisoned lock inside request handler."),
                        witness: "Single thread panic while holding lock poisons mutex and crashes all future requests.".into(),
                        span: span.clone(),
                    },
                );
                return cur;
            }
            // Skip infallible static/system constructors
            if !recv_txt.contains("systemtime")
                && !recv_txt.contains("from_static")
                && !recv_txt.contains("serde_json::to_")
            {
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::RemotePanicDos,
                        sink_name: format!(".{method}() on untrusted value"),
                        arg_vars: recv_vars,
                        statically_safe_reason: None,
                        span,
                    },
                );
                return cur;
            }
        }

        // 6. Unsafe slice/vec operations (`get_unchecked`, `set_len`) inside `unsafe`
        if self.in_unsafe
            && matches!(
                method.as_str(),
                "get_unchecked" | "get_unchecked_mut" | "set_len"
            )
        {
            let mut vars = recv_vars;
            vars.extend(arg_vars);
            self.push_stmt(
                cur,
                IrStmt::Sink {
                    rule: RuleId::UnsafeTaintedReach,
                    sink_name: format!("unsafe .{method}()"),
                    arg_vars: vars,
                    statically_safe_reason: None,
                    span,
                },
            );
        }

        cur
    }

    fn inspect_macro(&mut self, cur: BlockId, mac: &syn::Macro) {
        let name = mac
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        if matches!(name.as_str(), "assert" | "debug_assert") {
            if let Ok(cond) = syn::parse2::<Expr>(mac.tokens.clone()) {
                let (true_facts, _) = extract_condition_guards(&cond);
                for fact in true_facts {
                    self.push_stmt(
                        cur,
                        IrStmt::Guard {
                            fact,
                            span: self.span_of(mac),
                        },
                    );
                }
            }
        }
        // Uncaught `panic!`, `todo!`, `unimplemented!`, `unreachable!` inside `extern "C"` FFI or `impl Drop`
        if self.is_drop_impl
            && !self.is_test
            && matches!(name.as_str(), "panic" | "todo" | "unimplemented" | "unreachable")
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::PanicInsideDropImpl,
                    detail: format!("`{name}!()` inside `Drop::drop` triggers double-panic abort during unwinding."),
                    witness: "Double panic during stack unwind terminates process immediately.".into(),
                    span: self.span_of(mac),
                },
            );
        }
        // Detect non-cancel-safe futures inside `tokio::select!` (`WARD-SELECTCANCEL-123`)
        if !self.is_test && name == "select" {
            let mpath = mac
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect::<Vec<_>>()
                .join("::");
            if mpath == "select" || mpath.ends_with("tokio::select") {
                let toks = mac.tokens.to_string().replace(' ', "");
                if toks.contains(".read_line(")
                    || toks.contains(".read_exact(")
                    || toks.contains(".read_to_end(")
                    || toks.contains(".write_all(")
                {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::TokioSelectNonCancelSafe,
                            detail: "`tokio::select!` polls a non-cancel-safe I/O future (`read_line`/`read_exact`/`read_to_end`/`write_all`).".into(),
                            witness: "When another select branch completes first, partially read/written stream bytes are silently lost.".into(),
                            span: self.span_of(mac),
                        },
                    );
                }
            }
        }
        // Detect `vec![val; tainted]` unbounded repeat allocation in HTTP handler (`WARD-UNBOUNDEDREPEAT-129`)
        if self.is_handler_like && !self.is_test && name == "vec" {
            let toks = mac.tokens.to_string();
            if let Some((_, rhs_count)) = toks.split_once(';') {
                let count_t = rhs_count.trim();
                if !count_t.is_empty()
                    && !count_t.chars().all(|c| c.is_ascii_digit() || c == '_')
                    && !count_t.contains(".min(")
                    && !count_t.contains(".clamp(")
                    && !count_t.contains(".len()")
                {
                    if let Ok(cnt_expr) = syn::parse_str::<Expr>(count_t) {
                        let vars = collect_expr_idents(&cnt_expr);
                        if !vars.is_empty() {
                            self.push_stmt(
                                cur,
                                IrStmt::Sink {
                                    rule: RuleId::UntrustedRepeatOrVecDos,
                                    sink_name: "vec![x; count]".into(),
                                    arg_vars: vars,
                                    statically_safe_reason: None,
                                    span: self.span_of(mac),
                                },
                            );
                        }
                    }
                }
            }
        }
        if self.is_extern_c
            && !self.in_catch_unwind
            && !self.is_test
            && matches!(name.as_str(), "panic" | "todo" | "unimplemented" | "unreachable")
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::FfiUncaughtPanicUb,
                    detail: format!("`{name}!()` invoked inside `extern \"C\"` function without `catch_unwind`."),
                    witness: "Panicking across C FFI boundary triggers undefined behavior.".into(),
                    span: self.span_of(mac),
                },
            );
        }
        // Cleartext secret/credential logging check (`info!`, `warn!`, `error!`, `debug!`, `trace!`, `println!`, `eprintln!`)
        if !self.is_test
            && matches!(
                name.as_str(),
                "info" | "warn" | "error" | "debug" | "trace" | "println" | "eprintln" | "print" | "eprint"
            )
        {
            let logged_vars = extract_logged_secret_candidate_vars(&mac.tokens);
            if !logged_vars.is_empty() {
                let snippet = mac.tokens.to_string().chars().take(72).collect::<String>();
                self.push_stmt(
                    cur,
                    IrStmt::LogCheck {
                        vars: logged_vars,
                        macro_name: name.clone(),
                        snippet,
                        span: self.span_of(mac),
                    },
                );
            }
        }
        // HTTP header / Content-Disposition / Set-Cookie / Host Header injection via dynamic `format!(...)`
        if name == "format" && !self.is_test {
            if let Some(first_lit) = extract_first_format_literal(&mac.tokens) {
                let lower = first_lit.to_ascii_lowercase();
                let mut set = HashSet::new();
                let mut vars = Vec::new();
                extract_macro_idents(&mac.tokens, &mut set, &mut vars);
                if (lower.starts_with("https://") || lower.starts_with("http://"))
                    && vars.iter().any(|v| self.host_header_vars.contains(v))
                {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::HostHeaderInjection,
                            detail: "Untrusted HTTP `Host` header interpolated into absolute URL via `format!(...)`.".into(),
                            witness: "Forged `Host: evil.example` poisons password-reset or callback URLs.".into(),
                            span: self.span_of(mac),
                        },
                    );
                }
                if lower.contains("filename=")
                    || lower.contains("set-cookie:")
                    || lower.contains("http/1.1 ")
                    || lower.contains("http/1.0 ")
                {
                    if !vars.is_empty() {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::HttpHeaderInjection,
                                sink_name: "format!(HTTP header / Content-Disposition)".into(),
                                arg_vars: vars.clone(),
                                statically_safe_reason: None,
                                span: self.span_of(mac),
                            },
                        );
                    }
                }
                // Dynamic SQL identifier (`FROM {}`, `ORDER BY {}`, `JOIN {}`) format injection (`WARD-SQLIDENT-155`)
                let looks_like_sql_ident = (lower.contains("select ")
                    || lower.contains("delete from ")
                    || lower.contains("update "))
                    && (lower.contains("from {")
                        || lower.contains("order by {")
                        || lower.contains("join {")
                        || lower.contains("group by {"));
                if looks_like_sql_ident && !vars.is_empty() {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::DynamicSqlTableOrColumnFormat,
                            sink_name: "format!(SQL identifier FROM/ORDER BY/JOIN)".into(),
                            arg_vars: vars.clone(),
                            statically_safe_reason: None,
                            span: self.span_of(mac),
                        },
                    );
                }
                // XML tag injection via dynamic `format!("<?xml...<tag>{}</tag>")` (`WARD-XMLINJ-097`)
                let looks_like_xml = lower.contains("<?xml")
                    || lower.contains("<soap:")
                    || lower.contains("<saml:")
                    || (lower.contains("</")
                        && (lower.contains("<user>")
                            || lower.contains("<item>")
                            || lower.contains("<record>")
                            || lower.contains("<node>")
                            || lower.contains("<entry>")
                            || lower.contains("<request>")
                            || lower.contains("<response>")
                            || lower.contains("<envelope")));
                if looks_like_xml && !vars.is_empty() {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::XmlTagInjection,
                            sink_name: "format!(XML document)".into(),
                            arg_vars: vars,
                            statically_safe_reason: None,
                            span: self.span_of(mac),
                        },
                    );
                }
            }
        }
    }

    fn extract_axum_route(&mut self, emc: &ExprMethodCall) {
        let raw_path = resolve_route_path_expr(&emc.args[0], self.const_paths);
        let Some(path) = raw_path else {
            return;
        };
        let mut pairs = Vec::new();
        collect_axum_method_handlers(&emc.args[1], &mut pairs);
        let span = self.span_of(emc);
        for (method, handler_symbol) in pairs {
            self.discovered_routes.push(RouteIr {
                method,
                path: path.clone(),
                handler_symbol,
                middleware_auth: false,
                middleware_csrf: false,
                middleware_rate_limit: false,
                span: span.clone(),
            });
        }
    }
}

fn resolve_route_path_expr(expr: &Expr, consts: &HashMap<String, String>) -> Option<String> {
    match expr {
        Expr::Lit(ExprLit {
            lit: Lit::Str(s), ..
        }) => Some(s.value()),
        Expr::Path(ep) => {
            let full = ep
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect::<Vec<_>>()
                .join("::");
            if let Some(v) = consts.get(&full) {
                return Some(v.clone());
            }
            let short = ep.path.segments.last()?.ident.to_string();
            consts.get(&short).cloned()
        }
        _ => None,
    }
}

fn collect_axum_method_handlers(expr: &Expr, out: &mut Vec<(String, String)>) {
    match expr {
        Expr::Call(ec) => {
            let fname = expr_path_string(&ec.func);
            let short = fname.rsplit("::").next().unwrap_or(&fname);
            let method = match short {
                "get" => Some("GET"),
                "post" => Some("POST"),
                "put" => Some("PUT"),
                "patch" => Some("PATCH"),
                "delete" => Some("DELETE"),
                "head" => Some("HEAD"),
                "options" => Some("OPTIONS"),
                _ => None,
            };
            if let (Some(m), Some(arg0)) = (method, ec.args.first()) {
                let handler = expr_path_string(arg0);
                if !handler.is_empty() {
                    out.push((m.to_string(), handler));
                }
            }
        }
        Expr::MethodCall(emc) => {
            collect_axum_method_handlers(&emc.receiver, out);
            let short = emc.method.to_string();
            let method = match short.as_str() {
                "get" => Some("GET"),
                "post" => Some("POST"),
                "put" => Some("PUT"),
                "patch" => Some("PATCH"),
                "delete" => Some("DELETE"),
                "head" => Some("HEAD"),
                "options" => Some("OPTIONS"),
                _ => None,
            };
            if let (Some(m), Some(arg0)) = (method, emc.args.first()) {
                let handler = expr_path_string(arg0);
                if !handler.is_empty() {
                    out.push((m.to_string(), handler));
                }
            }
        }
        _ => {}
    }
}

fn parse_route_attribute(attr: &Attribute) -> Option<(String, String)> {
    let seg = attr.path().segments.last()?.ident.to_string();
    let method = match seg.as_str() {
        "get" => "GET",
        "post" => "POST",
        "put" => "PUT",
        "patch" => "PATCH",
        "delete" => "DELETE",
        _ => return None,
    };
    let lit: Lit = attr.parse_args().ok()?;
    if let Lit::Str(s) = lit {
        Some((method.to_string(), s.value()))
    } else {
        None
    }
}

fn has_test_attr(attrs: &[Attribute]) -> bool {
    for a in attrs {
        let p = a
            .path()
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect::<Vec<_>>()
            .join("::");
        if p == "test" || p.ends_with("::test") {
            return true;
        }
        if p == "cfg" {
            let tokens = a.meta.require_list().ok().map(|l| l.tokens.to_string());
            if tokens.as_deref().map(|t| t.contains("test")).unwrap_or(false) {
                return true;
            }
        }
    }
    false
}

fn is_web_source_type(ty: &str, is_async: bool) -> bool {
    let exact_bytes = (ty == "Bytes" || ty.ends_with("::Bytes")) && is_async;
    ty.contains("Query<")
        || ty.contains("Path<")
        || ty.contains("Json<")
        || ty.contains("Form<")
        || ty.contains("RawQuery")
        || ty.contains("HeaderMap")
        || ty.contains("Multipart")
        || exact_bytes
        || ty.contains("HttpRequest")
        || ty.starts_with("Request<")
        || ty.contains("::Request<")
}

fn block_calls_fs_mutation(block: &Block) -> bool {
    use syn::visit::Visit;
    struct FsMutVisitor(bool);
    impl<'ast> Visit<'ast> for FsMutVisitor {
        fn visit_expr_call(&mut self, node: &'ast ExprCall) {
            let p = expr_path_string(&node.func);
            let short = p.rsplit("::").next().unwrap_or(&p);
            if matches!(
                short,
                "write" | "create" | "remove_file" | "remove_dir" | "remove_dir_all" | "open"
            ) {
                self.0 = true;
            }
            syn::visit::visit_expr_call(self, node);
        }
    }
    let mut v = FsMutVisitor(false);
    v.visit_block(block);
    v.0
}

fn expr_calls_method(expr: &Expr, method_name: &str) -> bool {
    match expr {
        Expr::MethodCall(emc) => {
            emc.method == method_name || expr_calls_method(&emc.receiver, method_name)
        }
        Expr::Unary(eu) => expr_calls_method(&eu.expr, method_name),
        Expr::Paren(ep) => expr_calls_method(&ep.expr, method_name),
        Expr::Binary(eb) => {
            expr_calls_method(&eb.left, method_name) || expr_calls_method(&eb.right, method_name)
        }
        _ => false,
    }
}

fn is_secret_var_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    if lower.ends_with("_len")
        || lower.ends_with("_count")
        || lower.ends_with("_id")
        || lower.ends_with("_name")
        || lower.ends_with("_header")
        || lower.ends_with("_path")
        || lower.ends_with("_url")
        || lower == "secret_count"
    {
        return false;
    }
    lower.contains("hmac")
        || lower.contains("signature")
        || lower.contains("expected_mac")
        || lower.contains("provided_mac")
        || lower.contains("token_hash")
        || lower.contains("secret_hash")
        || lower.contains("api_secret")
        || lower.contains("webhook_secret")
        || lower.contains("edge_secret")
        || lower.contains("client_secret")
        || lower.contains("private_key")
        || lower.contains("jwt_secret")
        || lower == "expected_sig"
        || lower == "provided_sig"
        || lower == "secret"
        || lower == "password"
        || lower == "passwd"
        || lower == "bearer_token"
        || lower == "access_token"
        || lower == "refresh_token"
}

fn extract_condition_guards(cond: &Expr) -> (Vec<GuardFact>, Vec<GuardFact>) {
    // Handles `!expr` by swapping true/false guard sets
    if let Expr::Unary(syn::ExprUnary {
        op: syn::UnOp::Not(_),
        expr,
        ..
    }) = cond
    {
        let (t, f) = extract_condition_guards(expr);
        return (f, t);
    }

    // Handles `a && b` (both hold on true branch)
    if let Expr::Binary(syn::ExprBinary {
        left,
        op: BinOp::And(_),
        right,
        ..
    }) = cond
    {
        let (mut lt, _) = extract_condition_guards(left);
        let (rt, _) = extract_condition_guards(right);
        lt.extend(rt);
        return (lt, Vec::new());
    }

    // Handles `a || b` (on false branch, BOTH !a and !b hold!)
    if let Expr::Binary(syn::ExprBinary {
        left,
        op: BinOp::Or(_),
        right,
        ..
    }) = cond
    {
        let (_, mut lf) = extract_condition_guards(left);
        let (_, rf) = extract_condition_guards(right);
        lf.extend(rf);
        return (Vec::new(), lf);
    }

    let txt = compact_expr_snippet(cond).to_ascii_lowercase();
    let vars = collect_expr_idents(cond);
    let mut true_facts = Vec::new();
    let mut false_facts = Vec::new();

    // Path traversal / canonicalize containment checks
    if txt.contains("starts_with(") && (txt.contains("base") || txt.contains("root") || txt.contains("dir")) {
        for v in &vars {
            true_facts.push(GuardFact {
                target_var: Some(v.clone()),
                sanitizes: TaintMask::PATH,
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating `starts_with(base)` containment check".into(),
            });
        }
    }
    if txt.contains("contains(\"..\")") || txt.contains("contains(\"/\")") || txt.contains("is_absolute()") {
        for v in &vars {
            false_facts.push(GuardFact {
                target_var: Some(v.clone()),
                sanitizes: TaintMask::PATH.union(TaintMask::ZIP),
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating traversal/absolute-path rejection".into(),
            });
        }
    }

    // Null-pointer check (`if ptr.is_null() { return ...; }` / `if !ptr.is_null()`) clears UNSAFE_MEM
    if txt.contains(".is_null()") {
        for v in &vars {
            false_facts.push(GuardFact {
                target_var: Some(v.clone()),
                sanitizes: TaintMask::UNSAFE_MEM,
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating `.is_null()` check".into(),
            });
        }
    }

    // Non-zero divisor check (`if d == 0 { return ...; }` / `if d != 0`) clears PANIC
    if let Expr::Binary(eb) = cond {
        if expr_int_value(&eb.right) == Some(0) {
            if matches!(eb.op, BinOp::Eq(_)) {
                for v in &vars {
                    false_facts.push(GuardFact {
                        target_var: Some(v.clone()),
                        sanitizes: TaintMask::PANIC,
                        establishes_auth: false,
                        establishes_csrf: false,
                        reason: "dominating non-zero divisor guard".into(),
                    });
                }
            } else if matches!(eb.op, BinOp::Ne(_)) {
                for v in &vars {
                    true_facts.push(GuardFact {
                        target_var: Some(v.clone()),
                        sanitizes: TaintMask::PANIC,
                        establishes_auth: false,
                        establishes_csrf: false,
                        reason: "dominating non-zero divisor guard".into(),
                    });
                }
            }
        }
    }

    // Allocation upper-bound check (`if n > MAX { return Err(...); }` or `if n <= MAX`) clears ALLOC
    if let Expr::Binary(eb) = cond {
        if matches!(eb.op, BinOp::Gt(_) | BinOp::Ge(_)) {
            for v in &vars {
                false_facts.push(GuardFact {
                    target_var: Some(v.clone()),
                    sanitizes: TaintMask::ALLOC,
                    establishes_auth: false,
                    establishes_csrf: false,
                    reason: "dominating upper-bound allocation check".into(),
                });
            }
        } else if matches!(eb.op, BinOp::Lt(_) | BinOp::Le(_)) {
            for v in &vars {
                true_facts.push(GuardFact {
                    target_var: Some(v.clone()),
                    sanitizes: TaintMask::ALLOC,
                    establishes_auth: false,
                    establishes_csrf: false,
                    reason: "dominating upper-bound allocation check".into(),
                });
            }
        }
    }

    // Header / CRLF / Content-Disposition sanitization guards
    if txt.contains("contains('\\r')")
        || txt.contains("contains('\\n')")
        || txt.contains("contains(\"\\r\")")
        || txt.contains("contains(\"\\n\")")
        || txt.contains("contains('\"')")
        || txt.contains("contains(';')")
    {
        for v in &vars {
            false_facts.push(GuardFact {
                target_var: Some(v.clone()),
                sanitizes: TaintMask::HEADER,
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating header/CRLF character rejection".into(),
            });
        }
    }

    // Command argument injection guard (`if arg.starts_with('-') { return Err(...); }`)
    if txt.contains("starts_with('-')") || txt.contains("starts_with(\"-\")") {
        for v in &vars {
            false_facts.push(GuardFact {
                target_var: Some(v.clone()),
                sanitizes: TaintMask::CMD,
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating leading-dash (`-`) argument injection rejection".into(),
            });
        }
    }

    // Open redirect guard (`starts_with('/') && !starts_with("//")`)
    if txt.contains("starts_with('/')") || txt.contains("starts_with(\"/\")") {
        for v in &vars {
            true_facts.push(GuardFact {
                target_var: Some(v.clone()),
                sanitizes: TaintMask::REDIRECT,
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating relative-path redirect guard".into(),
            });
        }
    }

    // SSRF / egress IP guard
    if txt.contains("is_globally_routable")
        || txt.contains("is_allowed_egress")
        || txt.contains("validate_siem")
        || txt.contains("validate_url")
        || txt.contains("validate_origin")
    {
        for v in &vars {
            true_facts.push(GuardFact {
                target_var: Some(v.clone()),
                sanitizes: TaintMask::SSRF,
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating SSRF/egress IP validator".into(),
            });
        }
    }

    // Bounds / UTF-8 char-boundary check clears PANIC and UNSAFE_MEM
    // Handles both positive guards (`if v.len() >= 3 { v[2] }`) and negated early-return guards
    // (`if v.len() < 5 || !v.ends_with(".pdf") { return Err(...); }` / `if parts.len() != 3 { return ...; }`).
    if txt.contains("is_char_boundary") || txt.contains(".len()") {
        let is_negated_bounds = match cond {
            Expr::Binary(eb) => matches!(eb.op, BinOp::Lt(_) | BinOp::Le(_) | BinOp::Ne(_)),
            _ => false,
        };
        let target_vec = if is_negated_bounds {
            &mut false_facts
        } else {
            &mut true_facts
        };
        for v in &vars {
            target_vec.push(GuardFact {
                target_var: Some(v.clone()),
                sanitizes: TaintMask::PANIC.union(TaintMask::UNSAFE_MEM),
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating length/char-boundary bounds check".into(),
            });
        }
    }

    // Auth / CSRF guard calls in `if` conditions
    if txt.contains("verify_csrf") || txt.contains("require_csrf") {
        true_facts.push(GuardFact {
            target_var: None,
            sanitizes: TaintMask::EMPTY,
            establishes_auth: false,
            establishes_csrf: true,
            reason: "dominating CSRF origin check".into(),
        });
    }
    if txt.contains("resolve_session")
        || txt.contains("authenticate")
        || txt.contains("verify_jwt")
        || txt.contains("verify_token")
        || txt.contains("verify_stripe_signature")
        || txt.contains("verify_webhook_signature")
        || txt.contains("verify_hmac")
        || txt.contains("verify_signature")
        || txt.contains("verify_svix_signature")
        || txt.contains("verify_github_signature")
        || txt.contains("verify_slack_signature")
    {
        // `if let Err(_) = verify_stripe_signature(...) { return ...; }` establishes auth on the continuation (false) branch!
        let is_if_let_err = matches!(cond, Expr::Let(el) if {
            let p = compact_pat_snippet(&el.pat);
            p.starts_with("Err(") || p == "None"
        });
        let fact = GuardFact {
            target_var: None,
            sanitizes: TaintMask::EMPTY,
            establishes_auth: true,
            establishes_csrf: false,
            reason: "dominating authentication/signature check".into(),
        };
        if is_if_let_err {
            false_facts.push(fact);
        } else {
            true_facts.push(fact);
        }
    }

    // Generic `is_safe*` / `is_valid*` / `allowlist` validator functions
    if txt.contains("is_safe") || txt.contains("is_valid") || txt.contains("allowlist") {
        for v in &vars {
            true_facts.push(GuardFact {
                target_var: Some(v.clone()),
                sanitizes: TaintMask::PATH
                    .union(TaintMask::CMD)
                    .union(TaintMask::SSRF)
                    .union(TaintMask::REDIRECT),
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating allowlist/validation predicate".into(),
            });
        }
    }

    (true_facts, false_facts)
}

fn extract_let_else_facts(pat: &Pat, expr: &Expr) -> Vec<GuardFact> {
    let mut facts = Vec::new();
    let txt = compact_expr_snippet(expr).to_ascii_lowercase();
    let pat_txt = compact_pat_snippet(pat).to_ascii_lowercase();
    if txt.contains("resolve_session")
        || txt.contains("authenticate")
        || txt.contains("auth_fleet")
        || txt.contains("require_auth")
        || txt.contains("verify_token")
        || txt.contains("verify_stripe_signature")
        || txt.contains("verify_webhook_signature")
        || txt.contains("verify_hmac")
        || txt.contains("verify_signature")
        || pat_txt.contains("auth")
    {
        facts.push(GuardFact {
            target_var: None,
            sanitizes: TaintMask::EMPTY,
            establishes_auth: true,
            establishes_csrf: false,
            reason: "dominating `let ... else` session/auth extraction".into(),
        });
    }
    if txt.contains("validate_siem") || txt.contains("validate_url") || txt.contains("validate_origin")
    {
        for v in collect_expr_idents(expr) {
            facts.push(GuardFact {
                target_var: Some(v),
                sanitizes: TaintMask::SSRF,
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating `let ... else` URL validation".into(),
            });
        }
    }
    facts
}

fn extract_match_arm_facts(scrut: &Expr, pat: &Pat) -> Vec<GuardFact> {
    let ptxt = compact_pat_snippet(pat);
    if ptxt.starts_with("Normal(") || ptxt.contains("::Normal(") {
        let mut facts = Vec::new();
        for v in collect_pat_idents(pat) {
            facts.push(GuardFact {
                target_var: Some(v),
                sanitizes: TaintMask::PATH.union(TaintMask::ZIP),
                establishes_auth: false,
                establishes_csrf: false,
                reason: "Path::components() Component::Normal proves single relative path segment".into(),
            });
        }
        return facts;
    }
    if ptxt.starts_with("Ok(") || ptxt.starts_with("Some(") {
        return extract_let_else_facts(pat, scrut);
    }
    Vec::new()
}

fn infer_checked_call_guard(callee: &str, args: &[String]) -> Option<GuardFact> {
    let lower = callee.to_ascii_lowercase();
    if lower.contains("verify_csrf")
        || lower.contains("require_csrf")
        || lower.contains("check_csrf")
        || lower.contains("validate_csrf")
        || lower.contains("verify_origin")
        || lower.contains("check_same_origin")
        || lower.contains("verify_sec_fetch_site")
        || lower.contains("require_same_origin")
    {
        return Some(GuardFact {
            target_var: None,
            sanitizes: TaintMask::EMPTY,
            establishes_auth: false,
            establishes_csrf: true,
            reason: format!("checked `?` CSRF/origin guard `{callee}`"),
        });
    }
    if lower.contains("resolve_session")
        || lower.contains("authenticate")
        || lower.contains("require_auth")
        || lower.contains("verify_stripe_signature")
        || lower.contains("verify_webhook_signature")
        || lower.contains("verify_hmac")
    {
        return Some(GuardFact {
            target_var: None,
            sanitizes: TaintMask::EMPTY,
            establishes_auth: true,
            establishes_csrf: false,
            reason: format!("checked `?` call to `{callee}`"),
        });
    }
    if lower.contains("validate_siem") || lower.contains("validate_url") || lower.contains("validate_origin") {
        return Some(GuardFact {
            target_var: args.first().cloned(),
            sanitizes: TaintMask::SSRF,
            establishes_auth: false,
            establishes_csrf: false,
            reason: format!("checked `?` SSRF validator `{callee}`"),
        });
    }
    None
}

fn infer_expr_sanitization(expr: &Expr, registry: &RuleRegistry) -> (TaintMask, Option<String>) {
    let txt = compact_expr_snippet(expr).to_ascii_lowercase();
    let (mut mask, mut reason) = registry.match_sanitizer(&txt);
    if expr_is_safe_relative_format(expr) {
        mask = mask.union(TaintMask::REDIRECT);
        if reason.is_none() {
            reason = Some("fixed relative-path prefix".into());
        }
    }
    (mask, reason)
}

fn expr_is_const_bound(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(ExprLit {
            lit: Lit::Int(_), ..
        }) => true,
        Expr::Path(ep) => ep
            .path
            .segments
            .last()
            .is_some_and(|seg| {
                let s = seg.ident.to_string();
                !s.is_empty() && s.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
            }),
        Expr::Cast(ec) => expr_is_const_bound(&ec.expr),
        Expr::Reference(er) => expr_is_const_bound(&er.expr),
        Expr::Paren(ep) => expr_is_const_bound(&ep.expr),
        _ => false,
    }
}

fn expr_is_existing_collection_len(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(ExprLit {
            lit: Lit::Int(_), ..
        }) => true,
        Expr::MethodCall(emc) => {
            if emc.method == "len" {
                return true;
            }
            if emc.method == "min" {
                return emc.args.first().is_some_and(|a| expr_is_const_bound(a) || expr_is_existing_collection_len(a))
                    || expr_is_const_bound(&emc.receiver)
                    || expr_is_existing_collection_len(&emc.receiver);
            }
            if emc.method == "clamp" {
                return emc.args.get(1).is_some_and(|a| expr_is_const_bound(a) || expr_is_existing_collection_len(a));
            }
            false
        }
        Expr::Call(ec) => {
            let callee = compact_expr_snippet(&ec.func);
            if callee == "min" || callee.ends_with("::min") {
                return ec.args.iter().any(|a| expr_is_const_bound(a) || expr_is_existing_collection_len(a));
            }
            false
        }
        Expr::Binary(eb) => {
            expr_is_existing_collection_len(&eb.left) || expr_is_existing_collection_len(&eb.right)
        }
        Expr::Cast(ec) => expr_is_existing_collection_len(&ec.expr),
        Expr::Reference(er) => expr_is_existing_collection_len(&er.expr),
        Expr::Paren(ep) => expr_is_existing_collection_len(&ep.expr),
        _ => false,
    }
}

fn expr_is_int_literal(expr: &Expr) -> bool {
    expr_int_value(expr).is_some()
}

fn expr_int_value(expr: &Expr) -> Option<u64> {
    match expr {
        Expr::Lit(ExprLit {
            lit: Lit::Int(li), ..
        }) => li.base10_parse::<u64>().ok(),
        Expr::Reference(er) => expr_int_value(&er.expr),
        Expr::Paren(ep) => expr_int_value(&ep.expr),
        _ => None,
    }
}

fn expr_is_byte_or_const_array(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(ExprLit {
            lit: Lit::ByteStr(_),
            ..
        }) => true,
        Expr::Repeat(_) | Expr::Array(_) => true,
        Expr::MethodCall(emc) if emc.method == "as_bytes" => expr_is_string_literal(&emc.receiver),
        Expr::Reference(er) => expr_is_byte_or_const_array(&er.expr),
        Expr::Paren(ep) => expr_is_byte_or_const_array(&ep.expr),
        _ => false,
    }
}

fn has_derive_debug(attrs: &[Attribute]) -> bool {
    for a in attrs {
        if a.path().is_ident("derive") {
            if let Ok(list) = a.meta.require_list() {
                let s = list.tokens.to_string();
                if s.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                    .any(|tok| tok == "Debug")
                {
                    return true;
                }
            }
        }
    }
    false
}

fn has_derive_zeroize(attrs: &[Attribute]) -> bool {
    for a in attrs {
        if a.path().is_ident("derive") {
            if let Ok(list) = a.meta.require_list() {
                let s = list.tokens.to_string();
                if s.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                    .any(|tok| tok == "Zeroize" || tok == "ZeroizeOnDrop")
                {
                    return true;
                }
            }
        }
    }
    false
}

fn is_key_material_field(name: &str) -> bool {
    matches!(
        name.to_ascii_lowercase().as_str(),
        "private_key_bytes"
            | "master_key"
            | "master_secret"
            | "signing_key_bytes"
            | "ed25519_secret"
            | "hmac_secret_key"
            | "aead_key"
            | "secret_key_bytes"
            | "dek"
            | "kek"
    )
}

fn is_admin_or_internal_fn(fn_name: &str) -> bool {
    let f = fn_name.to_ascii_lowercase();
    f.contains("admin")
        || f.contains("staff")
        || f.contains("internal")
        || f.contains("operator")
        || f.contains("system")
        || f.contains("webhook")
        || f.contains("stripe")
        || f.contains("migration")
        || f.contains("seed")
}

fn expr_single_ident(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Path(ep) if ep.path.segments.len() == 1 => Some(ep.path.segments[0].ident.to_string()),
        Expr::Reference(er) => expr_single_ident(&er.expr),
        Expr::Paren(ep) => expr_single_ident(&ep.expr),
        _ => None,
    }
}

fn expr_is_double_ref(expr: &Expr) -> bool {
    match expr {
        Expr::Reference(er) => matches!(&*er.expr, Expr::Reference(_)),
        Expr::Paren(ep) => expr_is_double_ref(&ep.expr),
        _ => false,
    }
}

fn expr_is_narrowing_cast(expr: &Expr) -> bool {
    match expr {
        Expr::Cast(ec) => {
            if expr_is_int_literal(&ec.expr) {
                return false;
            }
            let ty = type_to_compact_string(&ec.ty);
            matches!(ty.as_str(), "u32" | "u16" | "u8" | "i32" | "i16" | "i8")
        }
        Expr::Reference(er) => expr_is_narrowing_cast(&er.expr),
        Expr::Paren(ep) => expr_is_narrowing_cast(&ep.expr),
        _ => false,
    }
}

fn expr_is_unchecked_mul_or_add(expr: &Expr) -> bool {
    match expr {
        Expr::Binary(eb) if matches!(eb.op, BinOp::Mul(_) | BinOp::Add(_)) => {
            !(expr_is_int_literal(&eb.left) && expr_is_int_literal(&eb.right))
        }
        Expr::Reference(er) => expr_is_unchecked_mul_or_add(&er.expr),
        Expr::Paren(ep) => expr_is_unchecked_mul_or_add(&ep.expr),
        Expr::Cast(ec) => expr_is_unchecked_mul_or_add(&ec.expr),
        _ => false,
    }
}

fn expr_is_llm_output(lhs: &str, rhs: &Expr) -> bool {
    let lhs_l = lhs.to_ascii_lowercase();
    let rhs_l = compact_expr_snippet(rhs).to_ascii_lowercase();
    let lhs_hit = lhs_l.contains("llm_output")
        || lhs_l.contains("llm_response")
        || lhs_l.contains("model_output")
        || lhs_l.contains("model_response")
        || lhs_l.contains("assistant_reply")
        || lhs_l.contains("ai_code")
        || lhs_l.contains("generated_code")
        || lhs_l.contains("agent_output");
    let rhs_hit = rhs_l.contains("chat_completion")
        || rhs_l.contains("complete_prompt")
        || rhs_l.contains("call_llm")
        || rhs_l.contains("ask_llm")
        || rhs_l.contains("invoke_model")
        || rhs_l.contains("generate_text")
        || rhs_l.contains(".completions(");
    lhs_hit || rhs_hit
}

fn expr_is_unchecked_sig_verify(expr: &Expr) -> bool {
    // If wrapped in `?` (`Expr::Try`), return value IS checked!
    match expr {
        Expr::Try(_) => false,
        Expr::Await(ea) => expr_is_unchecked_sig_verify(&ea.base),
        Expr::Paren(ep) => expr_is_unchecked_sig_verify(&ep.expr),
        Expr::MethodCall(emc) => {
            let m = emc.method.to_string();
            matches!(
                m.as_str(),
                "verify_slice" | "verify_strict" | "verify_signature" | "ct_eq"
            )
        }
        Expr::Call(ec) => {
            let p = expr_path_string(&ec.func);
            let short = p.rsplit("::").next().unwrap_or(&p);
            matches!(
                short,
                "verify_hmac" | "verify_signature" | "verify_stripe_signature" | "verify_webhook_signature" | "verify_jwt"
            )
        }
        _ => false,
    }
}

fn block_is_unbounded_agent_loop(block: &Block, fn_name: &str) -> bool {
    use syn::visit::Visit;
    struct LoopInspector {
        tokens: String,
    }
    impl<'ast> Visit<'ast> for LoopInspector {
        fn visit_ident(&mut self, i: &'ast syn::Ident) {
            self.tokens.push(' ');
            self.tokens.push_str(&i.to_string().to_ascii_lowercase());
        }
    }
    let mut v = LoopInspector {
        tokens: fn_name.to_ascii_lowercase(),
    };
    v.visit_block(block);
    let t = &v.tokens;
    let is_agent_loop = t.contains("agent")
        || t.contains("tool_call")
        || t.contains("call_llm")
        || t.contains("chat_completion")
        || t.contains("mcp_call")
        || t.contains("run_tools")
        || t.contains("invoke_model");
    if !is_agent_loop {
        return false;
    }
    let has_cap = t.contains("max_steps")
        || t.contains("max_turns")
        || t.contains("max_iters")
        || t.contains("max_iterations")
        || t.contains("step_limit")
        || t.contains("turn_limit")
        || t.contains("max_depth")
        || t.contains("budget")
        || t.contains("max_retries");
    !has_cap
}

fn expr_is_ffi_non_nul_str_cast(ec: &syn::ExprCast) -> bool {
    let ty_s = type_to_compact_string(&ec.ty);
    let is_c_char_ptr = match &*ec.ty {
        Type::Ptr(tp) => {
            let inner = type_to_compact_string(&tp.elem);
            inner == "c_char"
                || inner.ends_with("::c_char")
                || inner == "i8"
        }
        _ => ty_s.contains("c_char"),
    };
    if !is_c_char_ptr {
        return false;
    }
    let inner_txt = compact_expr_snippet(&ec.expr);
    let inner_l = inner_txt.to_ascii_lowercase();
    if !inner_l.ends_with(".as_ptr()") {
        return false;
    }
    if inner_l.contains("cstring")
        || inner_l.contains("cstr")
        || inner_l.contains("c_str")
        || inner_l.contains("nul")
        || inner_l.contains("\\0")
    {
        return false;
    }
    if let Expr::MethodCall(emc) = &*ec.expr {
        if emc.method == "as_ptr" {
            // Flag `"literal".as_ptr() as *const c_char`, `s.as_bytes().as_ptr()`, `s.as_str().as_ptr()`, or obvious String/str vars
            let recv_l = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
            if expr_is_string_literal(&emc.receiver)
                || recv_l.ends_with(".as_bytes()")
                || recv_l.ends_with(".as_str()")
                || recv_l.contains("str")
                || recv_l.contains("name")
                || recv_l.contains("path")
                || recv_l.contains("msg")
                || recv_l.contains("input")
                || recv_l.contains("text")
            {
                return true;
            }
        }
    }
    false
}

fn call_has_ref_or_ptr_turbofish(ec: &ExprCall) -> bool {
    if let Expr::Path(ep) = &*ec.func {
        if let Some(last) = ep.path.segments.last() {
            if let syn::PathArguments::AngleBracketed(ab) = &last.arguments {
                for arg in &ab.args {
                    if let syn::GenericArgument::Type(Type::Reference(_)) = arg {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// Collects generic structs in the current module whose type parameter `T` only appears
/// inside `PhantomData<...>` (or never in `*mut T`/`*const T`/`NonNull<T>`/`UnsafeCell<T>`),
/// where an unconstrained `unsafe impl<T> Send/Sync` is sound (e.g. Tokio's `Shared<T>`).
fn collect_phantom_only_generic_structs(items: &[Item]) -> HashSet<String> {
    let mut out = HashSet::new();
    for item in items {
        if let Item::Struct(st) = item {
            let tparams: Vec<String> = st
                .generics
                .params
                .iter()
                .filter_map(|p| match p {
                    syn::GenericParam::Type(tp) => Some(tp.ident.to_string()),
                    _ => None,
                })
                .collect();
            if tparams.is_empty() {
                continue;
            }
            let mut has_raw_or_value_t = false;
            for f in st.fields.iter() {
                let ty_s = type_to_compact_string(&f.ty);
                if ty_s.contains("PhantomData") {
                    continue;
                }
                if matches!(f.ty, Type::Ptr(_))
                    || ty_s.contains("UnsafeCell")
                    || ty_s.contains("NonNull")
                    || ty_s.contains("MaybeUninit")
                    || tparams.iter().any(|tp| ty_s == *tp || ty_s.contains(&format!("<{tp}>")) || ty_s.contains(&format!("<{tp},")))
                {
                    has_raw_or_value_t = true;
                    break;
                }
            }
            if !has_raw_or_value_t {
                out.insert(st.ident.to_string());
            }
        }
    }
    out
}

/// Returns true when a generic `unsafe impl<T> Send/Sync` declares at least one type parameter
/// without ANY `Send` or `Sync` trait bound (classic RustSec soundness bug allowing `Rc`/`Cell` transfer).
fn has_unconstrained_send_sync_generic(generics: &syn::Generics) -> bool {
    let type_params: Vec<&syn::TypeParam> = generics
        .params
        .iter()
        .filter_map(|p| match p {
            syn::GenericParam::Type(tp) => Some(tp),
            _ => None,
        })
        .collect();
    if type_params.is_empty() {
        return false;
    }
    let where_str = generics
        .where_clause
        .as_ref()
        .map(|w| {
            w.predicates
                .iter()
                .map(|p| match p {
                    syn::WherePredicate::Type(pt) => {
                        let ty = type_to_compact_string(&pt.bounded_ty);
                        let bounds: Vec<String> = pt
                            .bounds
                            .iter()
                            .filter_map(|b| match b {
                                syn::TypeParamBound::Trait(tb) => tb
                                    .path
                                    .segments
                                    .last()
                                    .map(|s| s.ident.to_string()),
                                _ => None,
                            })
                            .collect();
                        format!("{ty}:{}", bounds.join("+"))
                    }
                    _ => String::new(),
                })
                .collect::<Vec<_>>()
                .join(",")
        })
        .unwrap_or_default();

    for tp in type_params {
        let name = tp.ident.to_string();
        let has_inline_bound = tp.bounds.iter().any(|b| matches!(b, syn::TypeParamBound::Trait(_)));
        let has_where_bound = where_str.split(',').any(|clause| {
            clause.starts_with(&format!("{name}:")) && clause.len() > name.len() + 1
        });
        if !has_inline_bound && !has_where_bound {
            return true;
        }
    }
    false
}

/// Returns true ONLY when the outer RHS expression evaluates to a live synchronous `MutexGuard`
/// (e.g. `mu.lock().unwrap()`, `mu.lock().expect(...)`, `mu.lock()?`), NOT a chained field access
/// like `mu.lock().unwrap().clone()` whose temporary guard is immediately dropped at `;`.
fn expr_returns_live_sync_mutex_guard(expr: &Expr) -> bool {
    match expr {
        Expr::Paren(ep) => expr_returns_live_sync_mutex_guard(&ep.expr),
        Expr::Try(et) => expr_is_direct_sync_lock_call(&et.expr),
        Expr::MethodCall(emc) => {
            let m = emc.method.to_string();
            if matches!(m.as_str(), "unwrap" | "expect") {
                expr_is_direct_sync_lock_call(&emc.receiver)
            } else {
                false
            }
        }
        _ => false,
    }
}

fn expr_is_direct_sync_lock_call(expr: &Expr) -> bool {
    match expr {
        Expr::Paren(ep) => expr_is_direct_sync_lock_call(&ep.expr),
        Expr::MethodCall(emc) => emc.method == "lock" && emc.args.is_empty(),
        _ => false,
    }
}

/// Returns true for Rust's documented sound idiom `MaybeUninit::<[MaybeUninit<T>; N]>::uninit()`.
fn expr_is_array_of_maybe_uninit(expr: &Expr) -> bool {
    match expr {
        Expr::Paren(ep) => expr_is_array_of_maybe_uninit(&ep.expr),
        Expr::Call(ec) => {
            if let Expr::Path(ep) = &*ec.func {
                for seg in &ep.path.segments {
                    if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                        for a in &ab.args {
                            if let syn::GenericArgument::Type(t) = a {
                                if type_to_compact_string(t).contains("MaybeUninit") {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
            false
        }
        _ => false,
    }
}

fn expr_is_binary_magic_header(expr: &Expr) -> bool {
    let txt = compact_expr_snippet(expr).to_ascii_lowercase();
    txt.contains("read_u32")
        || txt.contains("read_u16")
        || txt.contains("read_u64")
        || txt.contains("from_le_bytes")
        || txt.contains("from_be_bytes")
        || txt.contains("magic")
}

fn call_transmutes_ref_to_mut_ref(ec: &ExprCall) -> bool {
    if let Expr::Path(ep) = &*ec.func {
        if let Some(last) = ep.path.segments.last() {
            if let syn::PathArguments::AngleBracketed(ab) = &last.arguments {
                let types: Vec<&Type> = ab
                    .args
                    .iter()
                    .filter_map(|a| match a {
                        syn::GenericArgument::Type(t) => Some(t),
                        _ => None,
                    })
                    .collect();
                if types.len() == 2 {
                    let from_immut_ref = matches!(types[0], Type::Reference(r) if r.mutability.is_none());
                    let to_mut_ref = matches!(types[1], Type::Reference(r) if r.mutability.is_some());
                    if from_immut_ref && to_mut_ref {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn expr_privileged_json_field(expr: &Expr, json_vars: &HashSet<String>) -> Option<(String, String)> {
    match expr {
        Expr::Reference(er) => expr_privileged_json_field(&er.expr, json_vars),
        Expr::Paren(ep) => expr_privileged_json_field(&ep.expr, json_vars),
        Expr::Field(ef) => {
            if let syn::Member::Named(id) = &ef.member {
                let f = id.to_string();
                let f_l = f.to_ascii_lowercase();
                if matches!(
                    f_l.as_str(),
                    "is_admin" | "role" | "roles" | "permissions" | "is_superuser" | "plan_tier" | "credits" | "balance"
                ) {
                    let base_vars = collect_expr_idents(&ef.base);
                    if let Some(bv) = base_vars.into_iter().find(|v| json_vars.contains(v)) {
                        return Some((bv, f));
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn has_mcp_tool_attr(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path()
            .segments
            .last()
            .map(|s| s.ident == "tool" || s.ident == "mcp_tool")
            .unwrap_or(false)
    })
}

fn has_proc_macro_attr(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path()
            .segments
            .last()
            .map(|s| {
                matches!(
                    s.ident.to_string().as_str(),
                    "proc_macro" | "proc_macro_derive" | "proc_macro_attribute"
                )
            })
            .unwrap_or(false)
    })
}

fn expr_returns_live_sync_rwlock_guard(expr: &Expr) -> Option<(bool, String)> {
    match expr {
        Expr::Paren(ep) => expr_returns_live_sync_rwlock_guard(&ep.expr),
        Expr::Try(et) => expr_is_direct_sync_rwlock_call(&et.expr),
        Expr::MethodCall(emc) => {
            let m = emc.method.to_string();
            if matches!(m.as_str(), "unwrap" | "expect") {
                expr_is_direct_sync_rwlock_call(&emc.receiver)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn expr_is_direct_sync_rwlock_call(expr: &Expr) -> Option<(bool, String)> {
    match expr {
        Expr::Paren(ep) => expr_is_direct_sync_rwlock_call(&ep.expr),
        Expr::MethodCall(emc) if emc.args.is_empty() && matches!(emc.method.to_string().as_str(), "read" | "write") => {
            let recv = compact_expr_snippet(&emc.receiver);
            let rl = recv.to_ascii_lowercase();
            if rl.contains("rw") || rl.contains("lock") || rl.contains("state") || rl.contains("cache") || rl.contains("map") {
                Some((emc.method == "write", recv))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn expr_is_swallowed_security_ok(expr: &Expr) -> bool {
    match expr {
        Expr::Paren(ep) => expr_is_swallowed_security_ok(&ep.expr),
        Expr::MethodCall(emc) if emc.method == "ok" && emc.args.is_empty() => {
            expr_is_unchecked_sig_verify(&emc.receiver)
        }
        _ => false,
    }
}

fn expr_is_rag_document(lhs: &str, rhs: &Expr) -> bool {
    let l = lhs.to_ascii_lowercase();
    let r = compact_expr_snippet(rhs).to_ascii_lowercase();
    l.contains("rag_context")
        || l.contains("retrieved_doc")
        || l.contains("doc_content")
        || l.contains("scraped_html")
        || l.contains("web_content")
        || r.contains("retrieve_chunks")
        || r.contains("fetch_rag_context")
        || r.contains("vector_search")
}

fn expr_is_unchecked_sub(expr: &Expr) -> bool {
    match expr {
        Expr::Binary(eb) if matches!(eb.op, BinOp::Sub(_)) => {
            !(expr_is_int_literal(&eb.left) && expr_is_int_literal(&eb.right))
        }
        Expr::Reference(er) => expr_is_unchecked_sub(&er.expr),
        Expr::Paren(ep) => expr_is_unchecked_sub(&ep.expr),
        Expr::Cast(ec) => expr_is_unchecked_sub(&ec.expr),
        _ => false,
    }
}

fn expr_is_unaligned_wide_ptr_cast(expr: &Expr) -> bool {
    match expr {
        Expr::Paren(ep) => expr_is_unaligned_wide_ptr_cast(&ep.expr),
        Expr::Cast(ec) => {
            let is_wide_ptr = match &*ec.ty {
                Type::Ptr(tp) => {
                    let inner = type_to_compact_string(&tp.elem);
                    matches!(inner.as_str(), "u16" | "u32" | "u64" | "u128" | "usize" | "i16" | "i32" | "i64" | "isize")
                }
                _ => false,
            };
            if !is_wide_ptr {
                return false;
            }
            let src_l = compact_expr_snippet(&ec.expr).to_ascii_lowercase();
            src_l.ends_with(".as_ptr()") || src_l.ends_with(".as_mut_ptr()")
        }
        _ => false,
    }
}

fn call_zeroed_on_non_zeroable_type(ec: &ExprCall) -> bool {
    if let Expr::Path(ep) = &*ec.func {
        if let Some(last) = ep.path.segments.last() {
            if let syn::PathArguments::AngleBracketed(ab) = &last.arguments {
                for arg in &ab.args {
                    if let syn::GenericArgument::Type(t) = arg {
                        if matches!(t, Type::Reference(_)) {
                            return true;
                        }
                        let ts = type_to_compact_string(t);
                        if ts == "bool"
                            || ts == "char"
                            || ts == "String"
                            || ts.starts_with("Box<")
                            || ts.starts_with("NonNull<")
                            || ts.starts_with("Vec<")
                            || ts.starts_with("Arc<")
                            || ts.starts_with("Rc<")
                        {
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

fn call_turbofish_contains_weak_hash(ec: &ExprCall) -> bool {
    if let Expr::Path(ep) = &*ec.func {
        for seg in &ep.path.segments {
            if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                for arg in &ab.args {
                    if let syn::GenericArgument::Type(t) = arg {
                        let ts = type_to_compact_string(t).to_ascii_lowercase();
                        if ts.contains("sha1") || ts.contains("md5") || ts.contains("md4") {
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

fn expr_raw_tokens(expr: &Expr) -> String {
    match expr {
        Expr::Macro(em) => em.mac.tokens.to_string(),
        _ => compact_expr_snippet(expr),
    }
}

fn is_redacted_secret_wrapper(ty: &str) -> bool {
    let lower = ty.to_ascii_lowercase();
    lower.contains("secretstring")
        || lower.contains("secretbox")
        || lower.contains("secret<")
        || lower.contains("redacted")
        || lower.contains("bool")
        || lower.contains("usize")
        || lower.contains("u64")
        || lower.contains("i64")
        || lower.contains("u32")
}

fn is_struct_secret_field(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    if lower.ends_with("_len")
        || lower.ends_with("_id")
        || lower.ends_with("_at")
        || lower.ends_with("_count")
        || lower.ends_with("_hash")
        || lower.ends_with("_preview")
        || lower.ends_with("_prefix")
        || lower.ends_with("_enabled")
        || lower.ends_with("_required")
        || lower.ends_with("_configured")
        || lower.ends_with("_path")
    {
        return false;
    }
    matches!(
        lower.as_str(),
        "password"
            | "passwd"
            | "private_key"
            | "private_key_pem"
            | "api_secret"
            | "webhook_secret"
            | "edge_secret"
            | "client_secret"
            | "jwt_secret"
            | "master_key"
            | "signing_key"
            | "encryption_key"
            | "db_password"
            | "smtp_password"
            | "aws_secret_access_key"
    )
}

fn expr_is_archive_entry_name(expr: &Expr, fn_name: &str) -> bool {
    let txt = compact_expr_snippet(expr).to_ascii_lowercase();
    if txt.contains("enclosed_name") || txt.contains("sanitized_name") {
        return false;
    }
    let fn_lower = fn_name.to_ascii_lowercase();
    let fn_is_archive = fn_lower.contains("zip")
        || fn_lower.contains("tar")
        || fn_lower.contains("unzip")
        || fn_lower.contains("unpack")
        || fn_lower.contains("extract")
        || fn_lower.contains("archive");
    let recv_is_archive = txt.contains("zip") || txt.contains("tar") || txt.contains("archive");
    (recv_is_archive || (fn_is_archive && txt.contains("entry")))
        && (txt.contains(".name()") || txt.contains(".path()"))
}

fn expr_is_weak_prng(expr: &Expr) -> bool {
    let txt = compact_expr_snippet(expr).to_ascii_lowercase();
    txt.contains("smallrng::")
        || txt.contains("fastrand::")
        || txt.contains("oorandom::")
        || txt.contains("seed_from_u64(")
}

fn is_security_rng_context(var_name: &str, fn_name: &str) -> bool {
    let v = var_name.to_ascii_lowercase();
    let f = fn_name.to_ascii_lowercase();
    for s in [v.as_str(), f.as_str()] {
        if s.contains("token")
            || s.contains("secret")
            || s.contains("session")
            || s.contains("nonce")
            || s.contains("csrf")
            || s.contains("salt")
            || s.contains("api_key")
            || s.contains("password")
            || s.contains("otp")
        {
            return true;
        }
    }
    false
}

fn extract_first_format_literal(tokens: &proc_macro2::TokenStream) -> Option<String> {
    if let Some(proc_macro2::TokenTree::Literal(lit)) = tokens.clone().into_iter().next() {
        if let Ok(ls) = syn::parse2::<syn::LitStr>(proc_macro2::TokenStream::from(
            proc_macro2::TokenTree::Literal(lit),
        )) {
            return Some(ls.value());
        }
    }
    None
}

/// Extracts variable names directly logged in a logging macro while ignoring safe metadata accesses
/// like `secret.len()`, `secret.is_empty()` or `token.id`.
fn extract_logged_secret_candidate_vars(tokens: &proc_macro2::TokenStream) -> Vec<String> {
    let mut set = HashSet::new();
    let mut out = Vec::new();
    let list: Vec<proc_macro2::TokenTree> = tokens.clone().into_iter().collect();
    for (idx, tt) in list.iter().enumerate() {
        match tt {
            proc_macro2::TokenTree::Ident(id) => {
                // Skip if immediately followed by `.len()` / `.is_empty()` / `.id`
                let next_is_dot = matches!(
                    list.get(idx + 1),
                    Some(proc_macro2::TokenTree::Punct(p)) if p.as_char() == '.'
                );
                if next_is_dot {
                    if let Some(proc_macro2::TokenTree::Ident(field)) = list.get(idx + 2) {
                        let fs = field.to_string();
                        if matches!(fs.as_str(), "len" | "is_empty" | "id" | "kind" | "status")
                            || fs.ends_with("_id")
                        {
                            continue;
                        }
                    }
                }
                let s = id.to_string();
                if set.insert(s.clone()) {
                    out.push(s);
                }
            }
            proc_macro2::TokenTree::Literal(lit) => {
                let raw = lit.to_string();
                let bytes = raw.as_bytes();
                let mut i = 0;
                while i + 2 < bytes.len() {
                    if bytes[i] == b'{' && bytes[i + 1] != b'{' {
                        let start = i + 1;
                        let mut j = start;
                        while j < bytes.len()
                            && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_')
                        {
                            j += 1;
                        }
                        if j > start && j < bytes.len() && (bytes[j] == b'}' || bytes[j] == b':') {
                            if let Ok(name) = std::str::from_utf8(&bytes[start..j]) {
                                if set.insert(name.to_string()) {
                                    out.push(name.to_string());
                                }
                            }
                        }
                        i = j;
                    } else {
                        i += 1;
                    }
                }
            }
            proc_macro2::TokenTree::Group(g) => {
                for v in extract_logged_secret_candidate_vars(&g.stream()) {
                    if set.insert(v.clone()) {
                        out.push(v);
                    }
                }
            }
            _ => {}
        }
    }
    out
}

fn expr_is_env_args(expr: &Expr) -> bool {
    let txt = compact_expr_snippet(expr).to_ascii_lowercase();
    txt.contains("env::args")
}

fn expr_is_string_literal(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(ExprLit {
            lit: Lit::Str(_), ..
        }) => true,
        Expr::Reference(er) => expr_is_string_literal(&er.expr),
        Expr::Paren(ep) => expr_is_string_literal(&ep.expr),
        _ => false,
    }
}

fn expr_is_json_index_chain(expr: &Expr) -> bool {
    match expr {
        Expr::Index(ei) => expr_is_string_literal(&ei.index) || expr_is_json_index_chain(&ei.expr),
        Expr::Reference(er) => expr_is_json_index_chain(&er.expr),
        Expr::Paren(ep) => expr_is_json_index_chain(&ep.expr),
        _ => false,
    }
}

fn expr_is_full_range(expr: &Expr) -> bool {
    match expr {
        Expr::Range(er) => er.start.is_none() && er.end.is_none(),
        Expr::Paren(ep) => expr_is_full_range(&ep.expr),
        _ => false,
    }
}

fn expr_is_length_or_literal(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(_) => true,
        Expr::Call(ec) => {
            let p = expr_path_string(&ec.func);
            matches!(
                p.as_str(),
                "usize::from"
                    | "u64::from"
                    | "u32::from"
                    | "u16::from"
                    | "i64::from"
                    | "i32::from"
                    | "io::copy"
                    | "std::io::copy"
            )
        }
        Expr::MethodCall(emc) => matches!(
            emc.method.to_string().as_str(),
            "len" | "is_empty" | "count" | "starts_with" | "ends_with" | "contains"
        ),
        Expr::Reference(er) => expr_is_length_or_literal(&er.expr),
        Expr::Paren(ep) => expr_is_length_or_literal(&ep.expr),
        _ => false,
    }
}

/// Returns true if the expression accesses a non-secret metadata field (e.g. `.id`, `.active_ws_id`, `.user_id`).
fn expr_is_non_secret_field(expr: &Expr) -> bool {
    match expr {
        Expr::Field(ef) => {
            if let syn::Member::Named(id) = &ef.member {
                let s = id.to_string();
                return s == "id"
                    || s.ends_with("_id")
                    || s.ends_with("_at")
                    || s.ends_with("_ms")
                    || s.ends_with("_len")
                    || s.ends_with("_size")
                    || s.ends_with("_count")
                    || s.ends_with("_offset")
                    || s.starts_with("number_of_")
                    || s == "role"
                    || s == "email"
                    || s == "name"
                    || s == "status"
                    || s == "kind"
                    || s == "mode";
            }
            false
        }
        Expr::Reference(er) => expr_is_non_secret_field(&er.expr),
        Expr::Paren(ep) => expr_is_non_secret_field(&ep.expr),
        _ => false,
    }
}

/// Proves that `format!("/some/fixed/path?...")` starts with a single `/` followed by a fixed ASCII path
/// character (not `/` and not `{`), making scheme/host open-redirect hijacking impossible.
fn expr_is_safe_relative_format(expr: &Expr) -> bool {
    match expr {
        Expr::Reference(er) => expr_is_safe_relative_format(&er.expr),
        Expr::Paren(ep) => expr_is_safe_relative_format(&ep.expr),
        Expr::Macro(em) => {
            let is_fmt = em
                .mac
                .path
                .segments
                .last()
                .map(|s| s.ident == "format")
                .unwrap_or(false);
            if !is_fmt {
                return false;
            }
            if let Some(proc_macro2::TokenTree::Literal(lit)) = em.mac.tokens.clone().into_iter().next() {
                if let Ok(ls) = syn::parse2::<syn::LitStr>(proc_macro2::TokenStream::from(
                    proc_macro2::TokenTree::Literal(lit),
                )) {
                    let s = ls.value();
                    let bytes = s.as_bytes();
                    return bytes.len() >= 2
                        && bytes[0] == b'/'
                        && bytes[1] != b'/'
                        && bytes[1] != b'{'
                        && bytes[1] != b'\\';
                }
            }
            false
        }
        _ => false,
    }
}

fn expr_is_dynamic_format(expr: &Expr) -> bool {
    match expr {
        Expr::Macro(em) => em
            .mac
            .path
            .segments
            .last()
            .map(|s| s.ident == "format")
            .unwrap_or(false),
        Expr::Binary(eb) => matches!(eb.op, BinOp::Add(_)),
        Expr::Reference(er) => expr_is_dynamic_format(&er.expr),
        Expr::Paren(ep) => expr_is_dynamic_format(&ep.expr),
        _ => false,
    }
}

fn expr_primary_callee(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Call(ec) => {
            let p = expr_path_string(&ec.func);
            if p.is_empty() { None } else { Some(p) }
        }
        Expr::MethodCall(emc) => Some(emc.method.to_string()),
        Expr::Try(et) => expr_primary_callee(&et.expr),
        Expr::Await(ea) => expr_primary_callee(&ea.base),
        Expr::Reference(er) => expr_primary_callee(&er.expr),
        Expr::Paren(ep) => expr_primary_callee(&ep.expr),
        _ => None,
    }
}

fn extract_call_and_args(expr: &Expr) -> Option<(String, Vec<String>)> {
    match expr {
        Expr::Call(ec) => Some((
            expr_path_string(&ec.func),
            ec.args.iter().flat_map(collect_expr_idents).collect(),
        )),
        Expr::MethodCall(emc) => Some((
            emc.method.to_string(),
            emc.args.iter().flat_map(collect_expr_idents).collect(),
        )),
        Expr::Await(ea) => extract_call_and_args(&ea.base),
        _ => None,
    }
}

fn expr_path_string(expr: &Expr) -> String {
    match expr {
        Expr::Path(ep) => ep
            .path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect::<Vec<_>>()
            .join("::"),
        _ => String::new(),
    }
}

fn collect_pat_idents(pat: &Pat) -> Vec<String> {
    let mut out = Vec::new();
    fn walk(p: &Pat, out: &mut Vec<String>) {
        match p {
            Pat::Ident(pi) => out.push(pi.ident.to_string()),
            Pat::TupleStruct(pts) => {
                for el in &pts.elems {
                    walk(el, out);
                }
            }
            Pat::Tuple(pt) => {
                for el in &pt.elems {
                    walk(el, out);
                }
            }
            Pat::Struct(ps) => {
                for f in &ps.fields {
                    walk(&f.pat, out);
                }
            }
            Pat::Reference(pr) => walk(&pr.pat, out),
            Pat::Type(pt) => walk(&pt.pat, out),
            Pat::Slice(ps) => {
                for el in &ps.elems {
                    walk(el, out);
                }
            }
            _ => {}
        }
    }
    walk(pat, &mut out);
    out
}

fn collect_expr_idents(expr: &Expr) -> Vec<String> {
    let mut set = HashSet::new();
    let mut out = Vec::new();
    fn walk(e: &Expr, set: &mut HashSet<String>, out: &mut Vec<String>) {
        match e {
            Expr::Path(ep) => {
                if ep.path.segments.len() == 1 {
                    let s = ep.path.segments[0].ident.to_string();
                    if set.insert(s.clone()) {
                        out.push(s);
                    }
                }
            }
            Expr::Field(ef) => {
                // Track base struct variable so `query.email` inherits taint of `query`
                walk(&ef.base, set, out);
            }
            Expr::Call(ec) => {
                for a in &ec.args {
                    walk(a, set, out);
                }
            }
            Expr::MethodCall(emc) => {
                walk(&emc.receiver, set, out);
                for a in &emc.args {
                    walk(a, set, out);
                }
            }
            Expr::Binary(eb) => {
                walk(&eb.left, set, out);
                walk(&eb.right, set, out);
            }
            Expr::Unary(eu) => walk(&eu.expr, set, out),
            Expr::Reference(er) => walk(&er.expr, set, out),
            Expr::Try(et) => walk(&et.expr, set, out),
            Expr::Await(ea) => walk(&ea.base, set, out),
            Expr::Paren(ep) => walk(&ep.expr, set, out),
            Expr::Cast(ec) => walk(&ec.expr, set, out),
            Expr::Index(ei) => {
                walk(&ei.expr, set, out);
                walk(&ei.index, set, out);
            }
            Expr::Macro(em) => {
                // Extract variable references inside `format!("... {x}", y)`
                extract_macro_idents(&em.mac.tokens, set, out);
            }
            Expr::Tuple(et) => {
                for el in &et.elems {
                    walk(el, set, out);
                }
            }
            _ => {}
        }
    }
    walk(expr, &mut set, &mut out);
    out
}

fn extract_macro_idents(
    tokens: &proc_macro2::TokenStream,
    set: &mut HashSet<String>,
    out: &mut Vec<String>,
) {
    for tt in tokens.clone() {
        match tt {
            proc_macro2::TokenTree::Ident(id) => {
                let s = id.to_string();
                if set.insert(s.clone()) {
                    out.push(s);
                }
            }
            proc_macro2::TokenTree::Literal(lit) => {
                let raw = lit.to_string();
                // Extract inline `{var}` captures in Rust format strings
                let bytes = raw.as_bytes();
                let mut i = 0;
                while i + 2 < bytes.len() {
                    if bytes[i] == b'{' && bytes[i + 1] != b'{' {
                        let start = i + 1;
                        let mut j = start;
                        while j < bytes.len()
                            && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_')
                        {
                            j += 1;
                        }
                        if j > start && j < bytes.len() && (bytes[j] == b'}' || bytes[j] == b':') {
                            if let Ok(name) = std::str::from_utf8(&bytes[start..j]) {
                                if set.insert(name.to_string()) {
                                    out.push(name.to_string());
                                }
                            }
                        }
                        i = j;
                    } else {
                        i += 1;
                    }
                }
            }
            proc_macro2::TokenTree::Group(g) => {
                extract_macro_idents(&g.stream(), set, out);
            }
            _ => {}
        }
    }
}

fn type_to_compact_string(ty: &Type) -> String {
    use proc_macro2::TokenStream;
    let mut ts = TokenStream::new();
    quote_tokens_minimal(ty, &mut ts);
    ts.to_string().replace(' ', "")
}

fn quote_tokens_minimal(ty: &Type, out: &mut proc_macro2::TokenStream) {
    match ty {
        Type::Path(tp) => {
            let s = tp
                .path
                .segments
                .iter()
                .map(|seg| {
                    let mut part = seg.ident.to_string();
                    if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                        part.push('<');
                        let inner: Vec<String> = ab
                            .args
                            .iter()
                            .filter_map(|a| match a {
                                syn::GenericArgument::Type(t) => Some(type_to_compact_string(t)),
                                _ => None,
                            })
                            .collect();
                        part.push_str(&inner.join(","));
                        part.push('>');
                    }
                    part
                })
                .collect::<Vec<_>>()
                .join("::");
            if let Ok(parsed) = s.parse::<proc_macro2::TokenStream>() {
                out.extend(parsed);
            }
        }
        Type::Reference(tr) => quote_tokens_minimal(&tr.elem, out),
        Type::Array(ta) => {
            let elem = type_to_compact_string(&ta.elem);
            let s = format!("[{elem};N]");
            if let Ok(parsed) = s.parse::<proc_macro2::TokenStream>() {
                out.extend(parsed);
            }
        }
        _ => {}
    }
}

fn type_short_name(ty: &Type) -> String {
    match ty {
        Type::Path(tp) => tp
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_else(|| "Impl".into()),
        _ => "Impl".into(),
    }
}

fn compact_expr_snippet(expr: &Expr) -> String {
    use syn::visit::Visit;
    struct SnippetVisitor(String);
    impl<'ast> Visit<'ast> for SnippetVisitor {
        fn visit_expr_path(&mut self, i: &'ast syn::ExprPath) {
            if self.0.len() < 96 {
                if !self.0.is_empty() && !self.0.ends_with(['.', ':', '(', '!', ',', ' ']) {
                    self.0.push(' ');
                }
                let joined = i
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect::<Vec<_>>()
                    .join("::");
                self.0.push_str(&joined);
            }
        }
        fn visit_ident(&mut self, i: &'ast syn::Ident) {
            if self.0.len() < 96 {
                if !self.0.is_empty() && !self.0.ends_with(['.', ':', '(', '!']) {
                    self.0.push(' ');
                }
                self.0.push_str(&i.to_string());
            }
        }
        fn visit_lit_str(&mut self, i: &'ast syn::LitStr) {
            if self.0.len() < 96 {
                self.0.push('"');
                self.0.push_str(&i.value().chars().take(24).collect::<String>());
                self.0.push('"');
            }
        }
        fn visit_lit_char(&mut self, i: &'ast syn::LitChar) {
            if self.0.len() < 96 {
                self.0.push('\'');
                self.0.push(i.value());
                self.0.push('\'');
            }
        }
        fn visit_lit_bool(&mut self, i: &'ast syn::LitBool) {
            if self.0.len() < 96 {
                self.0.push_str(if i.value { "true" } else { "false" });
            }
        }
        fn visit_lit_int(&mut self, i: &'ast syn::LitInt) {
            if self.0.len() < 96 {
                self.0.push_str(i.base10_digits());
            }
        }
        fn visit_expr_method_call(&mut self, i: &'ast ExprMethodCall) {
            self.visit_expr(&i.receiver);
            self.0.push('.');
            self.0.push_str(&i.method.to_string());
            self.0.push('(');
            for (idx, a) in i.args.iter().enumerate() {
                if idx > 0 {
                    self.0.push(',');
                }
                self.visit_expr(a);
            }
            self.0.push(')');
        }
        fn visit_expr_call(&mut self, i: &'ast ExprCall) {
            self.visit_expr(&i.func);
            self.0.push('(');
            for (idx, a) in i.args.iter().enumerate() {
                if idx > 0 {
                    self.0.push(',');
                }
                self.visit_expr(a);
            }
            self.0.push(')');
        }
        fn visit_expr_binary(&mut self, i: &'ast syn::ExprBinary) {
            self.visit_expr(&i.left);
            match i.op {
                BinOp::Eq(_) => self.0.push_str(" == "),
                BinOp::Ne(_) => self.0.push_str(" != "),
                BinOp::And(_) => self.0.push_str(" && "),
                BinOp::Or(_) => self.0.push_str(" || "),
                _ => self.0.push(' '),
            }
            self.visit_expr(&i.right);
        }
        fn visit_expr_field(&mut self, i: &'ast syn::ExprField) {
            self.visit_expr(&i.base);
            self.0.push('.');
            match &i.member {
                syn::Member::Named(id) => self.0.push_str(&id.to_string()),
                syn::Member::Unnamed(idx) => self.0.push_str(&idx.index.to_string()),
            }
        }
        fn visit_expr_index(&mut self, i: &'ast syn::ExprIndex) {
            self.visit_expr(&i.expr);
            self.0.push('[');
            self.visit_expr(&i.index);
            self.0.push(']');
        }
    }
    let mut v = SnippetVisitor(String::new());
    v.visit_expr(expr);
    v.0
}

fn compact_pat_snippet(pat: &Pat) -> String {
    match pat {
        Pat::Ident(pi) => pi.ident.to_string(),
        Pat::TupleStruct(pts) => {
            let name = pts
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default();
            let inner = pts
                .elems
                .iter()
                .map(compact_pat_snippet)
                .collect::<Vec<_>>()
                .join(",");
            format!("{name}({inner})")
        }
        _ => String::new(),
    }
}
