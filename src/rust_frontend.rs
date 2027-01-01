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
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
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
const MAX_AST_DEPTH: usize = 256;
const MAX_PARSE_DELIM_DEPTH: usize = 384;
// Unoptimized debug builds produce larger stack frames for giant match arms (`lower_expr_body`
// + `syn::parse_file`), so reserve extra virtual stack in debug builds while keeping 8 MiB in release.
#[cfg(debug_assertions)]
const WORKER_STACK_BYTES: usize = 32 * 1024 * 1024;
#[cfg(not(debug_assertions))]
const WORKER_STACK_BYTES: usize = 8 * 1024 * 1024;

pub fn parse_workspace_with_opts(
    root: &Path,
    config: &WardConfig,
    registry: &RuleRegistry,
    include_tests: bool,
) -> ProgramIr {
    let mut program = ProgramIr::default();
    let mut const_paths: HashMap<String, String> = HashMap::new();
    let mut regex_patterns: HashMap<String, String> = HashMap::new();
    let mut candidate_rs_files: Vec<PathBuf> = Vec::new();
    let mut cargo_tomls: Vec<PathBuf> = Vec::new();
    let mut mcp_configs: Vec<PathBuf> = Vec::new();

    if root.is_file()
        && (crate::mcp_config::is_mcp_config_file(root)
            || root.extension().and_then(|s| s.to_str()) == Some("json"))
    {
        let parent = root.parent().unwrap_or(root);
        crate::mcp_config::audit_mcp_config_file(root, parent, &mut program, registry);
        return program;
    }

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
        if config.check_mcp_configs && crate::mcp_config::is_mcp_config_file(path) {
            mcp_configs.push(path.to_path_buf());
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
    mcp_configs.sort();
    let mut panic_abort_dirs: HashMap<PathBuf, String> = HashMap::new();
    for toml_path in &cargo_tomls {
        audit_cargo_toml(toml_path, root, &mut program);
        if let Some(prof) = extract_cargo_toml_panic_abort_profile(toml_path) {
            if let Some(dir) = toml_path.parent() {
                panic_abort_dirs.insert(dir.to_path_buf(), prof);
            }
        }
    }
    let start_anc = if root.is_file() {
        root.parent().unwrap_or(root)
    } else {
        root
    };
    let root_has_cargo_toml = start_anc.join("Cargo.toml").is_file();
    for anc in start_anc.ancestors().skip(1).take(4) {
        let cand = anc.join("Cargo.toml");
        if cand.is_file() {
            let is_ws = cargo_toml_has_workspace_section(&cand);
            if is_ws || !root_has_cargo_toml {
                if let Some(prof) = extract_cargo_toml_panic_abort_profile(&cand) {
                    panic_abort_dirs.insert(anc.to_path_buf(), prof);
                }
            }
            if is_ws {
                break;
            }
        }
    }
    for mcp_path in &mcp_configs {
        crate::mcp_config::audit_mcp_config_file(mcp_path, root, &mut program, registry);
    }

    // Pass 1: Parallel file read + SHA-256 + suppression extraction + fast const-path/regex collection
    struct LoadedFile {
        path: PathBuf,
        rel: String,
        src: String,
        hash: String,
        sup: HashMap<usize, HashSet<String>>,
        consts: Vec<(String, String)>,
        regexes: Vec<(String, String)>,
    }

    let n_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .min(candidate_rs_files.len().max(1));

    let load_one = |path: &PathBuf| -> Option<LoadedFile> {
        let src = std::fs::read_to_string(path).ok()?;
        let sup = if src.contains("ward:allow") {
            parse_inline_suppressions(&src)
        } else {
            HashMap::new()
        };
        let rel = path.strip_prefix(root).unwrap_or(path).display().to_string();
        let hash = hex::encode(Sha256::digest(src.as_bytes()));
        let consts = fast_extract_const_str_defs(&src);
        let regexes = fast_extract_static_regex_defs(&src);
        Some(LoadedFile {
            path: path.clone(),
            rel,
            src,
            hash,
            sup,
            consts,
            regexes,
        })
    };

    let loaded_files: Vec<LoadedFile> = if n_threads <= 1 || candidate_rs_files.len() < 8 {
        candidate_rs_files.iter().filter_map(load_one).collect()
    } else {
        let next_pos = AtomicUsize::new(0);
        let paths_slice = candidate_rs_files.as_slice();
        let mut results: Vec<Vec<(usize, LoadedFile)>> = Vec::with_capacity(n_threads);
        std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(n_threads);
            let next_ref = &next_pos;
            let load_ref = &load_one;
            for _ in 0..n_threads {
                handles.push(
                    std::thread::Builder::new()
                        .stack_size(WORKER_STACK_BYTES)
                        .spawn_scoped(scope, move || {
                            let mut local = Vec::new();
                            loop {
                                let start = next_ref.fetch_add(8, Ordering::Relaxed);
                                if start >= paths_slice.len() {
                                    break;
                                }
                                let end = (start + 8).min(paths_slice.len());
                                for (off, p) in paths_slice[start..end].iter().enumerate() {
                                    if let Some(lf) = load_ref(p) {
                                        local.push((start + off, lf));
                                    }
                                }
                            }
                            local
                        })
                        .expect("failed to spawn Pass 1 worker thread"),
                );
            }
            for h in handles {
                if let Ok(part) = h.join() {
                    results.push(part);
                }
            }
        });
        let mut indexed: Vec<(usize, LoadedFile)> = results.into_iter().flatten().collect();
        indexed.sort_unstable_by_key(|(idx, _)| *idx);
        indexed.into_iter().map(|(_, lf)| lf).collect()
    };

    for lf in &loaded_files {
        if !lf.sup.is_empty() {
            program.inline_suppressions.insert(lf.path.clone(), lf.sup.clone());
        }
        program.file_hashes.insert((lf.rel.clone(), lf.hash.clone()));
        for (k, v) in &lf.consts {
            const_paths.insert(k.clone(), v.clone());
        }
        for (k, v) in &lf.regexes {
            regex_patterns.insert(k.clone(), v.clone());
        }
    }

    // Pass 2: Parallel `syn::parse_file` + AST-to-IR lowering with dynamic work-stealing
    // scheduled largest-files-first so multi-core tail latency is eliminated while merging back
    // in exact deterministic original file order.
    let lower_one = |lf: &LoadedFile,
                     const_ref: &HashMap<String, String>,
                     regex_ref: &HashMap<String, String>,
                     abort_dirs_ref: &HashMap<PathBuf, String>|
     -> ProgramIr {
        let mut local_prog = ProgramIr::default();
        if let Some(depth) = exceeds_max_delimiter_depth(&lf.src, MAX_PARSE_DELIM_DEPTH) {
            local_prog.parse_errors.push(format!(
                "{}: delimiter nesting depth ({depth}) exceeds safety limit ({MAX_PARSE_DELIM_DEPTH})",
                lf.path.display()
            ));
            return local_prog;
        }
        match syn::parse_file(&lf.src) {
            Ok(ast) => {
                local_prog.files_parsed += 1;
                let is_build_script = lf
                    .path
                    .file_name()
                    .and_then(|s| s.to_str())
                    .map(|n| n == "build.rs")
                    .unwrap_or(false);
                let panic_abort_profile =
                    resolve_panic_abort_profile_for_file(&lf.path, abort_dirs_ref);
                let mut ctx = FileLoweringCtx {
                    file: lf.path.clone(),
                    const_paths: const_ref,
                    regex_patterns: regex_ref,
                    registry,
                    program: &mut local_prog,
                    is_build_script,
                    panic_abort_profile,
                    file_mut_statics: HashSet::new(),
                    file_extern_mut_statics: HashSet::new(),
                    global_agent_memory_statics: HashSet::new(),
                    depth: 0,
                };
                ctx.visit_items(&ast.items, "", false);
            }
            Err(err) => {
                local_prog
                    .parse_errors
                    .push(format!("{}: {}", lf.path.display(), err));
            }
        }
        local_prog
    };

    let lowered_parts: Vec<ProgramIr> = if loaded_files.is_empty() {
        Vec::new()
    } else if n_threads <= 1 || loaded_files.len() < 8 {
        // Run small workspaces on an 8 MiB scoped thread as well so callers on 2 MiB
        // test/worker stacks never stack-overflow when `syn::parse_file` parses adversarial
        // deeply-nested Rust syntax.
        std::thread::scope(|scope| {
            let files_slice = loaded_files.as_slice();
            let const_ref = &const_paths;
            let regex_ref = &regex_patterns;
            let abort_dirs_ref = &panic_abort_dirs;
            let lower_ref = &lower_one;
            std::thread::Builder::new()
                .stack_size(WORKER_STACK_BYTES)
                .spawn_scoped(scope, move || {
                    files_slice
                        .iter()
                        .map(|lf| lower_ref(lf, const_ref, regex_ref, abort_dirs_ref))
                        .collect::<Vec<_>>()
                })
                .expect("failed to spawn Pass 2 single worker thread")
                .join()
                .unwrap_or_default()
        })
    } else {
        // Schedule largest files first to eliminate single-thread tail stragglers!
        let mut order: Vec<usize> = (0..loaded_files.len()).collect();
        order.sort_unstable_by(|&a, &b| {
            loaded_files[b]
                .src
                .len()
                .cmp(&loaded_files[a].src.len())
                .then_with(|| a.cmp(&b))
        });
        let next_pos = AtomicUsize::new(0);
        let files_slice = loaded_files.as_slice();
        let order_slice = order.as_slice();
        let mut parts: Vec<Vec<(usize, ProgramIr)>> = Vec::with_capacity(n_threads);
        std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(n_threads);
            let const_ref = &const_paths;
            let regex_ref = &regex_patterns;
            let abort_dirs_ref = &panic_abort_dirs;
            let next_ref = &next_pos;
            let lower_ref = &lower_one;
            for _ in 0..n_threads {
                handles.push(
                    std::thread::Builder::new()
                        .stack_size(WORKER_STACK_BYTES)
                        .spawn_scoped(scope, move || {
                            let mut local = Vec::new();
                            loop {
                                let pos = next_ref.fetch_add(1, Ordering::Relaxed);
                                if pos >= order_slice.len() {
                                    break;
                                }
                                let orig_idx = order_slice[pos];
                                let p = lower_ref(
                                    &files_slice[orig_idx],
                                    const_ref,
                                    regex_ref,
                                    abort_dirs_ref,
                                );
                                local.push((orig_idx, p));
                            }
                            local
                        })
                        .expect("failed to spawn Pass 2 worker thread"),
                );
            }
            for h in handles {
                if let Ok(p) = h.join() {
                    parts.push(p);
                }
            }
        });
        let mut indexed: Vec<(usize, ProgramIr)> = parts.into_iter().flatten().collect();
        indexed.sort_unstable_by_key(|(idx, _)| *idx);
        indexed.into_iter().map(|(_, p)| p).collect()
    };

    for part in lowered_parts {
        program.files_parsed += part.files_parsed;
        program.functions.extend(part.functions);
        program.routes.extend(part.routes);
        program.hardcoded_secrets.extend(part.hardcoded_secrets);
        program.module_findings.extend(part.module_findings);
        program.module_proofs.extend(part.module_proofs);
        program.redacted_debug_types.extend(part.redacted_debug_types);
        program.parse_errors.extend(part.parse_errors);
    }

    program
}

/// Fast linear pass extracting `const NAME: &str = "/path";` definitions before parallel lowering
/// so cross-file Axum route constants resolve accurately without waiting on sequential `syn` parses.
fn fast_extract_const_str_defs(src: &str) -> Vec<(String, String)> {
    if !src.contains("const ") {
        return Vec::new();
    }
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

/// Fast single-pass extraction of static/lazy regex definitions (`static SAFE_RE: LazyLock<Regex> = ... Regex::new(r"^...$")`)
/// so anchored allowlist `RE.is_match(&x)` guards resolve cleanly across modules and files.
fn fast_extract_static_regex_defs(src: &str) -> Vec<(String, String)> {
    if !src.contains("Regex::new(") && !src.contains("RegexBuilder::new(") {
        return Vec::new();
    }
    let mut out = Vec::new();
    let lines: Vec<&str> = src.lines().collect();
    for (i, raw_line) in lines.iter().enumerate() {
        let trimmed = raw_line.trim();
        let rest = if let Some(r) = trimmed.strip_prefix("pub static ref ") {
            r
        } else if let Some(r) = trimmed.strip_prefix("pub(crate) static ref ") {
            r
        } else if let Some(r) = trimmed.strip_prefix("static ref ") {
            r
        } else if let Some(r) = trimmed.strip_prefix("pub static ") {
            r
        } else if let Some(r) = trimmed.strip_prefix("pub(crate) static ") {
            r
        } else if let Some(r) = trimmed.strip_prefix("static ") {
            r
        } else {
            continue;
        };
        let Some((name_part, _)) = rest.split_once(':') else {
            continue;
        };
        let name = name_part.trim();
        if name.is_empty() || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
            continue;
        }
        // Inspect up to 4 lines for `Regex::new(...)` / `RegexBuilder::new(...)`
        let window_end = (i + 4).min(lines.len());
        let joined = lines[i..window_end].join(" ");
        if let Some(pat) = extract_regex_literal_from_text(&joined) {
            out.push((name.to_string(), pat));
        }
    }
    out
}

fn extract_regex_literal_from_text(text: &str) -> Option<String> {
    let pos = text
        .find("Regex::new(")
        .map(|p| p + "Regex::new(".len())
        .or_else(|| {
            text.find("RegexBuilder::new(")
                .map(|p| p + "RegexBuilder::new(".len())
        })?;
    let rest = text[pos..].trim_start();
    if let Some(after_r) = rest.strip_prefix("r#\"") {
        let end = after_r.find("\"#")?;
        return Some(after_r[..end].to_string());
    }
    if let Some(after_r) = rest.strip_prefix("r##\"") {
        let end = after_r.find("\"##")?;
        return Some(after_r[..end].to_string());
    }
    if let Some(after_r) = rest.strip_prefix("r\"") {
        let end = after_r.find('"')?;
        return Some(after_r[..end].to_string());
    }
    if let Some(after_q) = rest.strip_prefix('"') {
        let mut escaped = false;
        let mut buf = String::new();
        for ch in after_q.chars() {
            if escaped {
                buf.push('\\');
                buf.push(ch);
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                return Some(buf);
            } else {
                buf.push(ch);
            }
        }
    }
    None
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
            | "test_util"
            | "testing"
            | "testbench"
            | "fixtures"
            | "testdata"
            | "conformance"
            | "filetests"
            | "bench-api"
    ) || name.ends_with("-test")
        || name.ends_with("-tests")
        || name.ends_with("_test")
        || name.ends_with("_tests")
        || name.ends_with("-test-util")
        || name.ends_with("_test_util")
        || name.ends_with("-test-framework")
        || name.ends_with("-benchmark")
        || name.ends_with("_testing")
        || name.ends_with("-testing")
}

fn is_non_prod_rs_file(path: &Path) -> bool {
    let Some(name) = path.file_name().and_then(|s| s.to_str()) else {
        return false;
    };
    name.ends_with("_test.rs")
        || name.ends_with("_tests.rs")
        || name.ends_with("_fixture.rs")
        || name.ends_with("_fixtures.rs")
        || name.ends_with(".pb.rs")
        || name == "tests.rs"
        || name == "test.rs"
        || name == "test_helpers.rs"
        || name == "test_utils.rs"
        || name == "test_fixture.rs"
        || name == "insta_snapshot.rs"
}

/// Audits `Cargo.toml` for unpinned git dependencies (missing `rev`) and wildcard `*` versions (`WARD-CARGOTOML-070` / CWE-829).
fn audit_cargo_toml(path: &Path, workspace_root: &Path, program: &mut ProgramIr) {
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
                        field_type: None,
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
                            field_type: None,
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
                            field_type: None,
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
                                field_type: None,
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
                        let escapes_workspace = if dp.starts_with("/tmp/") {
                            true
                        } else if dp.contains("../../../") {
                            let base_dir = path.parent().unwrap_or(workspace_root);
                            let joined = normalize_lex_path(&base_dir.join(dp));
                            let root_norm = normalize_lex_path(workspace_root);
                            !joined.starts_with(&root_norm)
                        } else {
                            false
                        };
                        if escapes_workspace {
                            program.module_findings.push(ModuleFindingIr {
                                rule: RuleId::SuspiciousCargoPathTraversal,
                                subject: format!("Cargo.toml:{dep_name}"),
                                detail: format!("Path dependency `{dep_name}` points outside workspace (`path = \"{dp}\"`)."),
                                witness: format!("External/temp path `{dp}` risks loading tampered dependency code."),
                                field_type: None,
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
    // Insecure `[profile.release]` configuration (`WARD-RELPROFILE-200` / CWE-489)
    if let Some(toml::Value::Table(profile)) = doc.get("profile") {
        if let Some(toml::Value::Table(release)) = profile.get("release") {
            let debug_asserts = release
                .get("debug-assertions")
                .and_then(|v| v.as_bool())
                .unwrap_or(false);
            let opt_zero = match release.get("opt-level") {
                Some(toml::Value::Integer(0)) => true,
                Some(toml::Value::String(s)) if s.trim() == "0" => true,
                _ => false,
            };
            if debug_asserts || opt_zero {
                let reason = if debug_asserts {
                    "debug-assertions = true"
                } else {
                    "opt-level = 0"
                };
                program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::InsecureReleaseProfileConfig,
                    subject: "Cargo.toml:[profile.release]".into(),
                    detail: format!(
                        "`[profile.release]` sets `{reason}`, shipping debug/unoptimized code in production."
                    ),
                    witness: "Debug assertions or unoptimized builds leak internal panics and degrade DoS resistance.".into(),
                    field_type: None,
                    span: SourceSpan {
                        file: path.to_path_buf(),
                        line: find_line("[profile.release]"),
                        col: 1,
                    },
                });
            }
        }
    }
    // Unpinned/HTTP/tmp `[patch]` or `[replace]` supply-chain hijack (`WARD-CARGOPATCH-239` / CWE-829)
    if let Some(toml::Value::Table(patches)) = doc.get("patch") {
        for (source_key, sub) in patches {
            let Some(crates) = sub.as_table() else {
                continue;
            };
            for (dep_name, val) in crates {
                if let Some(tbl) = val.as_table() {
                    let unpinned_git = tbl.contains_key("git")
                        && !tbl.contains_key("rev")
                        && !tbl.contains_key("tag");
                    let http_git = tbl
                        .get("git")
                        .and_then(|v| v.as_str())
                        .map(|u| u.trim().to_ascii_lowercase().starts_with("http://"))
                        .unwrap_or(false);
                    let tmp_or_escape_path = tbl
                        .get("path")
                        .and_then(|v| v.as_str())
                        .map(|p| {
                            let dp = p.trim();
                            if dp.starts_with("/tmp/") {
                                true
                            } else if dp.contains("../../../") {
                                let base_dir = path.parent().unwrap_or(workspace_root);
                                let joined = normalize_lex_path(&base_dir.join(dp));
                                let root_norm = normalize_lex_path(workspace_root);
                                !joined.starts_with(&root_norm)
                            } else {
                                false
                            }
                        })
                        .unwrap_or(false);
                    if unpinned_git || http_git || tmp_or_escape_path {
                        let why = if http_git {
                            "cleartext `http://` git override"
                        } else if unpinned_git {
                            "unpinned git override without `rev` or `tag`"
                        } else {
                            "workspace-escaping or `/tmp/` path override"
                        };
                        program.module_findings.push(ModuleFindingIr {
                            rule: RuleId::CargoPatchUnpinnedOrHttpHijack,
                            subject: format!("Cargo.toml:[patch.{source_key}].{dep_name}"),
                            detail: format!("`[patch.{source_key}]` redirects `{dep_name}` via {why}."),
                            witness: format!("Transitive dependency `{dep_name}` can be silently hijacked during `cargo build`."),
                            field_type: None,
                            span: SourceSpan {
                                file: path.to_path_buf(),
                                line: find_line(dep_name),
                                col: 1,
                            },
                        });
                    }
                }
            }
        }
    }
    if let Some(toml::Value::Table(replaces)) = doc.get("replace") {
        for (dep_name, val) in replaces {
            if let Some(tbl) = val.as_table() {
                let bad_git = tbl.contains_key("git")
                    && (!tbl.contains_key("rev") && !tbl.contains_key("tag")
                        || tbl
                            .get("git")
                            .and_then(|v| v.as_str())
                            .map(|u| u.trim().to_ascii_lowercase().starts_with("http://"))
                            .unwrap_or(false));
                let bad_path = tbl
                    .get("path")
                    .and_then(|v| v.as_str())
                    .map(|p| p.trim().starts_with("/tmp/"))
                    .unwrap_or(false);
                if bad_git || bad_path {
                    program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::CargoPatchUnpinnedOrHttpHijack,
                        subject: format!("Cargo.toml:[replace].{dep_name}"),
                        detail: format!("`[replace]` redirects `{dep_name}` to an unpinned, cleartext or `/tmp/` source."),
                        witness: format!("Transitive dependency `{dep_name}` can be silently hijacked during `cargo build`."),
                        field_type: None,
                        span: SourceSpan {
                            file: path.to_path_buf(),
                            line: find_line(dep_name),
                            col: 1,
                        },
                    });
                }
            }
        }
    }
}

fn extract_cargo_toml_panic_abort_profile(path: &Path) -> Option<String> {
    let raw = std::fs::read_to_string(path).ok()?;
    let doc = raw.parse::<toml::Table>().ok()?;
    let profile = doc.get("profile")?.as_table()?;
    let is_abort = |tbl: &toml::Table| -> bool {
        tbl.get("panic")
            .and_then(|v| v.as_str())
            .is_some_and(|s| s.trim().eq_ignore_ascii_case("abort"))
    };
    if profile
        .get("release")
        .and_then(toml::Value::as_table)
        .is_some_and(is_abort)
    {
        return Some("[profile.release]".into());
    }
    if profile
        .get("dev")
        .and_then(toml::Value::as_table)
        .is_some_and(is_abort)
    {
        return Some("[profile.dev]".into());
    }
    let mut custom_names: Vec<&str> = profile
        .keys()
        .map(String::as_str)
        .filter(|n| !matches!(*n, "release" | "dev" | "test" | "bench"))
        .collect();
    custom_names.sort_unstable();
    for name in custom_names {
        if profile
            .get(name)
            .and_then(toml::Value::as_table)
            .is_some_and(is_abort)
        {
            return Some(format!("[profile.{name}]"));
        }
    }
    None
}

fn cargo_toml_has_workspace_section(path: &Path) -> bool {
    std::fs::read_to_string(path)
        .ok()
        .and_then(|raw| raw.parse::<toml::Table>().ok())
        .is_some_and(|doc| doc.contains_key("workspace"))
}

fn resolve_panic_abort_profile_for_file<'a>(
    rs_file: &Path,
    panic_abort_dirs: &'a HashMap<PathBuf, String>,
) -> Option<&'a str> {
    if panic_abort_dirs.is_empty() {
        return None;
    }
    let mut found: Option<&'a str> = None;
    for anc in rs_file.ancestors().skip(1) {
        if let Some(prof) = panic_abort_dirs.get(anc) {
            if prof == "[profile.release]" {
                return Some(prof.as_str());
            }
            if found.is_none() {
                found = Some(prof.as_str());
            }
        }
    }
    found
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
    regex_patterns: &'a HashMap<String, String>,
    registry: &'a RuleRegistry,
    program: &'a mut ProgramIr,
    is_build_script: bool,
    panic_abort_profile: Option<&'a str>,
    file_mut_statics: HashSet<String>,
    file_extern_mut_statics: HashSet<String>,
    global_agent_memory_statics: HashSet<String>,
    depth: usize,
}

impl<'a> FileLoweringCtx<'a> {
    #[inline]
    fn span_of<T: FastStartSpan>(&self, node: &T) -> SourceSpan {
        let s = node.fast_start_span().start();
        SourceSpan {
            file: self.file.clone(),
            line: s.line,
            col: s.column + 1,
        }
    }

    fn visit_items(&mut self, items: &[Item], mod_prefix: &str, in_test_mod: bool) {
        if self.depth >= MAX_AST_DEPTH {
            return;
        }
        self.depth += 1;
        self.visit_items_inner(items, mod_prefix, in_test_mod);
        self.depth -= 1;
    }

    fn visit_items_inner(&mut self, items: &[Item], mod_prefix: &str, in_test_mod: bool) {
        let phantom_only_structs = collect_phantom_only_generic_structs(items);
        let unsync_structs = collect_unsync_raw_ptr_structs(items);
        let zeroize_impl_structs = collect_zeroize_impl_structs(items);
        if !in_test_mod {
            for item in items {
                match item {
                    Item::Static(st) if !has_test_attr(&st.attrs) => {
                        let sname = st.ident.to_string();
                        if matches!(st.mutability, syn::StaticMutability::Mut(_)) {
                            self.file_mut_statics.insert(sname.clone());
                        }
                        let ty_str = type_to_compact_string(&st.ty);
                        let init_str = compact_expr_snippet(&st.expr);
                        if is_unscoped_agent_memory_type(&ty_str, &init_str) {
                            self.global_agent_memory_statics.insert(sname);
                        }
                    }
                    Item::ForeignMod(fm) => {
                        for fi in &fm.items {
                            if let syn::ForeignItem::Static(fst) = fi {
                                if matches!(fst.mutability, syn::StaticMutability::Mut(_)) {
                                    let sname = fst.ident.to_string();
                                    self.file_mut_statics.insert(sname.clone());
                                    self.file_extern_mut_statics.insert(sname);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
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
                                    field_type: None,
                                    span: self.span_of(self_ty),
                                });
                            } else if matches!(trait_short.as_str(), "Send" | "Sync") {
                                if let Some((kind, has_sync)) = unsync_structs.get(&ty_name) {
                                    // If a generic `unsafe impl<T: Sync> Sync for Guard<T>` explicitly bounds
                                    // its type parameters on `Sync` (e.g. `MappedMutexGuard`), raw pointer
                                    // delegation is synchronized by the enclosing guard contract.
                                    let has_explicit_sync_bound = trait_short == "Sync"
                                        && !generics.params.is_empty()
                                        && !has_unconstrained_send_sync_generic(generics);
                                    let unsound = !*has_sync
                                        && (*kind == "unsynchronized Rc/RefCell/Cell"
                                            || (trait_short == "Sync"
                                                && *kind == "raw *mut pointer"
                                                && !has_explicit_sync_bound));
                                    if unsound {
                                        self.program.module_findings.push(ModuleFindingIr {
                                            rule: RuleId::UnsafeSendSyncRawPtrStruct,
                                            subject: format!("unsafe impl {trait_short} for {ty_name}"),
                                            detail: format!("`unsafe impl {trait_short} for {ty_name}` exposes {kind} across threads without synchronization (`Mutex`/`RwLock`/`Atomic`)."),
                                            witness: format!("Concurrent thread access to `{ty_name}` causes data-race UB."),
                                            field_type: None,
                                            span: self.span_of(self_ty),
                                        });
                                    }
                                }
                            }
                        }
                    }
                    // Track custom redacted `impl Debug for T` so outer `#[derive(Debug)]` structs
                    // holding `T` (e.g. `Option<Password>`) are mathematically proved redacted.
                    if !is_test
                        && trait_short_opt.as_deref() == Some("Debug")
                        && impl_debug_redacts_value(items)
                    {
                        self.program.redacted_debug_types.insert(ty_name.clone());
                    }
                    let is_framework_plumbing = matches!(
                        trait_short_opt.as_deref(),
                        Some("Decoder" | "Encoder" | "Service" | "Future" | "Stream" | "AsyncRead" | "AsyncWrite" | "Body" | "HttpBody")
                    );
                    let is_drop_impl = trait_short_opt.as_deref() == Some("Drop");
                    let next = if mod_prefix.is_empty() {
                        ty_name.clone()
                    } else {
                        format!("{mod_prefix}::{ty_name}")
                    };
                    for ii in items {
                        if let syn::ImplItem::Fn(m) = ii {
                            let m_test = is_test || has_test_attr(&m.attrs);
                            self.lower_fn_parts_ex(
                                &m.sig.ident.to_string(),
                                &next,
                                Some(&ty_name),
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
                    self.check_unzeroized_key_struct(st, mod_prefix, &zeroize_impl_structs);
                    self.check_missing_zeroize_key_struct(st, mod_prefix, &zeroize_impl_structs);
                    self.check_float_money_struct(st, mod_prefix);
                    self.check_askama_template_struct(st, mod_prefix);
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
                            field_type: None,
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
            if is_redacted_secret_wrapper(&ty_str) || !is_secret_data_field_type(&ty_str) {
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
                    field_type: Some(ty_str),
                    span: self.span_of(ident),
                });
            }
        }
    }

    fn check_unzeroized_key_struct(
        &mut self,
        st: &syn::ItemStruct,
        mod_prefix: &str,
        zeroize_impl_structs: &HashSet<String>,
    ) {
        if has_derive_zeroize(&st.attrs) || zeroize_impl_structs.contains(&st.ident.to_string()) {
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
                    field_type: None,
                    span: self.span_of(ident),
                });
            }
        }
    }

    fn check_missing_zeroize_key_struct(
        &mut self,
        st: &syn::ItemStruct,
        mod_prefix: &str,
        zeroize_impl_structs: &HashSet<String>,
    ) {
        let short_name = st.ident.to_string();
        if has_derive_zeroize(&st.attrs)
            || zeroize_impl_structs.contains(&short_name)
            || !is_explicit_secret_key_struct_name(&short_name)
        {
            return;
        }
        let struct_name = if mod_prefix.is_empty() {
            short_name
        } else {
            format!("{mod_prefix}::{short_name}")
        };
        let fields_iter: Vec<(String, &Type, SourceSpan)> = match &st.fields {
            syn::Fields::Named(named) => named
                .named
                .iter()
                .filter_map(|f| {
                    f.ident
                        .as_ref()
                        .map(|id| (id.to_string(), &f.ty, self.span_of(id)))
                })
                .collect(),
            syn::Fields::Unnamed(unnamed) => unnamed
                .unnamed
                .iter()
                .enumerate()
                .map(|(i, f)| (format!("field_{i}"), &f.ty, self.span_of(&st.ident)))
                .collect(),
            syn::Fields::Unit => return,
        };
        for (fname, fty, fspan) in fields_iter {
            let fname_l = fname.to_ascii_lowercase();
            // Skip non-secret lookup/metadata fields (e.g. `rustls::ClientSessionKey.config_hash`)
            if fname_l.contains("hash")
                || fname_l.contains("digest")
                || fname_l.contains("fingerprint")
                || fname_l.contains("checksum")
                || fname_l.contains("public")
                || fname_l.ends_with("_id")
                || fname_l == "id"
                || fname_l.contains("name")
                || fname_l.contains("nonce")
                || fname_l.contains("salt")
                || fname_l.contains("tag")
            {
                continue;
            }
            let ty_str = type_to_compact_string(fty);
            let ty_l = ty_str.to_ascii_lowercase();
            if ty_l.contains("zeroizing")
                || ty_l.contains("secretbox")
                || ty_l.contains("secretstring")
                || ty_l.contains("secret<")
                || ty_l.contains("secvec")
                || ty_l.contains("protected<")
            {
                continue;
            }
            let is_raw_secret_buf = ty_str.contains("[u8")
                || ty_str == "Vec<u8>"
                || ty_str == "String"
                || ty_str == "Box<[u8]>"
                || ty_str.ends_with("::Vec<u8>")
                || ty_str.contains("[u64");
            if is_raw_secret_buf {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::MissingZeroizeOnKeyStruct,
                    subject: format!("{struct_name}.{fname}"),
                    detail: format!(
                        "Secret key struct `{struct_name}` holds raw key/seed buffer `{fname}: {ty_str}` without `Zeroize`/`ZeroizeOnDrop`."
                    ),
                    witness: format!(
                        "Dropping `{struct_name}` leaves cleartext secret key bytes resident in process memory."
                    ),
                    field_type: None,
                    span: fspan,
                });
                break;
            }
        }
    }

    fn check_float_money_struct(&mut self, st: &syn::ItemStruct, mod_prefix: &str) {
        let file_l = self.file.display().to_string().to_ascii_lowercase();
        let short_name = st.ident.to_string();
        if is_non_financial_float_context(&file_l, &short_name) {
            return;
        }
        let syn::Fields::Named(ref fields) = st.fields else {
            return;
        };
        let struct_name = if mod_prefix.is_empty() {
            short_name
        } else {
            format!("{mod_prefix}::{short_name}")
        };
        for field in &fields.named {
            let Some(ref ident) = field.ident else {
                continue;
            };
            let fname = ident.to_string();
            let ty_str = type_to_compact_string(&field.ty);
            if is_float_type_str(&ty_str) && is_unambiguous_money_ident(&fname) {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::FloatMoneyArithmetic,
                    subject: format!("{struct_name}.{fname}"),
                    detail: format!(
                        "Financial struct `{struct_name}` represents monetary field `{fname}` as IEEE-754 `{ty_str}`."
                    ),
                    witness: format!(
                        "Binary floating-point precision loss in `{struct_name}.{fname}` corrupts currency totals and fees."
                    ),
                    field_type: None,
                    span: self.span_of(ident),
                });
            }
        }
    }

    fn check_askama_template_struct(&mut self, st: &syn::ItemStruct, mod_prefix: &str) {
        let struct_name = if mod_prefix.is_empty() {
            st.ident.to_string()
        } else {
            format!("{mod_prefix}::{}", st.ident)
        };
        for attr in &st.attrs {
            let seg = attr
                .path()
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default();
            if seg != "template" {
                continue;
            }
            let Ok(list) = attr.meta.require_list() else {
                continue;
            };
            let toks = list.tokens.to_string();
            let toks_l = toks.to_ascii_lowercase();
            let is_non_html_ext = toks_l.contains("ext = \"txt\"")
                || toks_l.contains("ext = \"md\"")
                || toks_l.contains("ext = \"csv\"")
                || toks_l.contains("ext = \"sql\"")
                || toks_l.contains("ext = \"json\"");
            if !is_non_html_ext
                && (toks_l.contains("escape = \"none\"") || toks_l.contains("escape=\"none\""))
            {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::AskamaRawSafeFilterXss,
                    subject: format!("Askama template `{struct_name}`"),
                    detail: format!("Askama HTML template `{struct_name}` sets `escape = \"none\"`, disabling HTML auto-escaping."),
                    witness: "Untrusted template fields render raw `<script>` markup (XSS).".into(),
                    field_type: None,
                    span: self.span_of(attr),
                });
                return;
            }
            if !is_non_html_ext && askama_source_has_unsanitized_safe_filter(&toks) {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::AskamaRawSafeFilterXss,
                    subject: format!("Askama template `{struct_name}`"),
                    detail: format!("Askama HTML template `{struct_name}` bypasses auto-escaping via `|safe` filter on unverified field."),
                    witness: "Field rendered with `|safe` injects raw HTML/JavaScript into browser DOM.".into(),
                    field_type: None,
                    span: self.span_of(attr),
                });
                return;
            }
        }
    }

    fn check_hardcoded_secret_expr(&mut self, ident_name: &str, expr: &Expr) {
        if let Expr::Lit(ExprLit {
            lit: Lit::Str(ls), ..
        }) = expr
        {
            let val = ls.value();
            if let Some(agent_provider) = detect_agent_platform_key_literal(&val) {
                let preview = safe_ascii_prefix(&val, 10);
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::HardcodedAgentPlatformKey,
                    subject: ident_name.to_string(),
                    detail: format!("Hardcoded {agent_provider} credential literal in `{ident_name}`."),
                    witness: format!("{ident_name} = \"{preview}...\""),
                    field_type: None,
                    span: self.span_of(ls),
                });
            }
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
                    field_type: None,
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
        self.lower_fn_parts_ex(name, mod_prefix, None, attrs, sig, block, is_test, false, false, span);
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_fn_parts_ex(
        &mut self,
        name: &str,
        mod_prefix: &str,
        impl_ty_name: Option<&str>,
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
        let has_self = sig.inputs.iter().any(|a| matches!(a, FnArg::Receiver(_)));
        let is_extern_c = sig
            .abi
            .as_ref()
            .map(|a| {
                a.name
                    .as_ref()
                    .map(|n| {
                        let v = n.value();
                        v.starts_with('C') && !v.ends_with("-unwind")
                    })
                    .unwrap_or(true)
            })
            .unwrap_or(false);
        let is_proc_macro = has_proc_macro_attr(attrs);
        let is_mcp_tool = has_mcp_tool_attr(attrs)
            || name.to_ascii_lowercase().starts_with("mcp_tool_")
            || name.eq_ignore_ascii_case("handle_mcp_tool");
        if !is_test {
            for attr in attrs {
                if let Some((attr_hit, attr_span)) =
                    detect_mcp_attr_unicode_smuggling(attr, &self.file)
                {
                    self.program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::McpConfigUnicodeTagSmuggling,
                        subject: qualified_name.clone(),
                        detail: format!(
                            "MCP attribute on `{qualified_name}` contains covert Unicode {} (`{}`).",
                            attr_hit.category, attr_hit.first_codepoint
                        ),
                        witness: attr_hit.witness,
                        field_type: None,
                        span: attr_span,
                    });
                }
            }
        }
        let fn_l = name.to_ascii_lowercase();
        let non_client_impl = impl_ty_name
            .map(|t| {
                !t.contains("Client")
                    && !t.contains("Peer")
                    && !t.contains("Transport")
                    && !t.contains("RunningService")
            })
            .unwrap_or(true);
        let mut is_mcp_jsonrpc_handler = !is_framework_plumbing
            && non_client_impl
            && (matches!(
                fn_l.as_str(),
                "call_tool"
                    | "handle_tools_call"
                    | "handle_tool_call"
                    | "dispatch_mcp_tool"
                    | "execute_mcp_tool"
                    | "handle_jsonrpc_tool"
            ) || fn_l.contains("mcp_tools_call"));
        let mut is_mcp_sampling_handler = !is_framework_plumbing
            && (fn_l == "sampling_create_message"
                || fn_l == "handle_sampling_request"
                || fn_l == "handle_create_message");
        let is_mcp_resource_handler = has_mcp_resource_attr(attrs)
            || fn_l.contains("mcp_read_resource")
            || fn_l.contains("handle_read_resource")
            || (fn_l == "read_resource"
                && is_async
                && impl_ty_name
                    .map(|t| !t.contains("Client") && !t.contains("Peer"))
                    .unwrap_or(true));
        let is_mcp_sse_handler = fn_l.contains("mcp_sse")
            || fn_l.contains("mcp_streamable")
            || fn_l.contains("handle_mcp_sse");
        let is_agent_fetcher = is_mcp_tool
            || is_mcp_resource_handler
            || fn_l.contains("agent_fetch")
            || fn_l.contains("rag_fetch")
            || fn_l.contains("fetch_tool")
            || fn_l.contains("crawl_tool");
        let is_interrupt_handler = is_interrupt_handler_fn(attrs, sig);
        let file_l = self.file.display().to_string().to_ascii_lowercase();
        let is_non_fin_float_ctx = is_non_financial_float_context(&file_l, name);
        let is_financial_fn = !is_non_fin_float_ctx && is_financial_fn_name(&fn_l);
        let is_dev_cfg_fn = has_debug_assertions_cfg_attr(attrs);

        let mut builder = CfgBuilder::new(
            self.file.clone(),
            self.const_paths,
            self.regex_patterns,
            self.registry,
            &self.file_mut_statics,
            &self.file_extern_mut_statics,
            &self.global_agent_memory_statics,
        );
        builder.impl_ty_name = impl_ty_name.map(str::to_string);
        builder.is_interrupt_handler = is_interrupt_handler;
        builder.is_financial_fn = is_financial_fn;
        builder.is_non_fin_float_ctx = is_non_fin_float_ctx;
        builder.in_dev_cfg_guard = is_dev_cfg_fn;
        builder.is_mcp_jsonrpc_ctx = file_l.contains("jsonrpc")
            || file_l.contains("json_rpc")
            || file_l.contains("mcp")
            || fn_l.contains("jsonrpc")
            || fn_l.contains("json_rpc")
            || fn_l.contains("mcp_stdio")
            || fn_l.contains("stdio_loop")
            || fn_l.contains("rpc_stdio");
        let entry = builder.new_block();
        let mut params = Vec::new();
        let mut param_types = Vec::new();
        let mut is_handler_like = is_mcp_tool
            || is_mcp_resource_handler
            || is_mcp_sse_handler
            || is_mcp_jsonrpc_handler
            || is_mcp_sampling_handler;
        let mut has_auth_extractor = false;
        let mut has_ws_upgrade = false;
        let mut is_tonic_grpc_mutating = false;

        for arg in &sig.inputs {
            if let FnArg::Receiver(_) = arg {
                params.push("self".to_string());
                let self_ty = impl_ty_name
                    .map(str::to_string)
                    .or_else(|| {
                        if !mod_prefix.is_empty() {
                            let s = mod_prefix.rsplit("::").next().unwrap_or(mod_prefix);
                            if !s.is_empty()
                                && s.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                            {
                                Some(s.to_string())
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    });
                param_types.push(self_ty.clone().unwrap_or_else(|| "self".to_string()));
                if let Some(self_ty_name) = self_ty {
                    builder.var_types.insert("self".to_string(), self_ty_name);
                }
                continue;
            }
            if let FnArg::Typed(pt) = arg {
                let ty_str = type_to_compact_string(&pt.ty);
                let bound_vars = collect_pat_idents(&pt.pat);
                let inner_ty = extract_inner_struct_type_name(&ty_str);
                for v in &bound_vars {
                    params.push(v.clone());
                    param_types.push(ty_str.clone());
                    if let Some(ref tn) = inner_ty {
                        builder.var_types.insert(v.clone(), tn.clone());
                    }
                    if ty_str == "str" || ty_str == "String" || ty_str.ends_with("::String") {
                        builder.str_param_vars.insert(v.clone());
                    }
                    if ty_str == "CString"
                        || ty_str == "CStr"
                        || ty_str.ends_with("::CString")
                        || ty_str.ends_with("::CStr")
                    {
                        builder.cstr_vars.insert(v.clone());
                    }
                    if matches!(&*pt.ty, Type::Ptr(_)) {
                        builder.raw_ptr_params.insert(v.clone());
                    }
                    if matches!(ty_str.as_str(), "u64" | "i64" | "u128" | "i128") {
                        builder.u64_len_vars.insert(v.clone());
                    }
                    if is_network_or_body_stream_type(&ty_str) {
                        builder.network_stream_vars.insert(v.clone());
                        is_handler_like = true;
                    }
                    if !is_non_fin_float_ctx
                        && is_float_type_str(&ty_str)
                        && (is_unambiguous_money_ident(v)
                            || (is_financial_fn && is_contextual_money_ident(v)))
                    {
                        builder.float_money_vars.insert(v.clone());
                    }
                    if is_financial_fn
                        && is_integer_type_str(&ty_str)
                        && is_financial_arith_ident(v)
                    {
                        builder.financial_int_vars.insert(v.clone());
                    }
                    if is_unscoped_agent_memory_type(&ty_str, "") {
                        builder.agent_memory_vars.insert(v.clone());
                    }
                    let v_l = v.to_ascii_lowercase();
                    if v_l.contains("tenant")
                        || v_l.contains("session_id")
                        || v_l.contains("user_id")
                        || v_l.contains("org_id")
                        || v_l.contains("workspace_id")
                        || v_l.contains("conversation_id")
                    {
                        builder.saw_agent_tenant_scope = true;
                    }
                }
                if ty_str.contains("InsecureClientIp") || ty_str.contains("ProxyAddress") {
                    builder.saw_insecure_proxy_extractor = true;
                    is_handler_like = true;
                }
                if ty_str.contains("Multipart") {
                    builder.has_multipart_extractor = true;
                    is_handler_like = true;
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
                    if !ty_str.contains("Signed") && !ty_str.contains("Private") {
                        for v in &bound_vars {
                            builder.raw_cookie_jar_vars.insert(v.clone());
                        }
                    }
                }
                if self.registry.is_auth_extractor_type(&ty_str.to_ascii_lowercase())
                    || is_custom_auth_extractor_type(&ty_str)
                {
                    has_auth_extractor = true;
                    is_handler_like = true;
                }
                let is_outbound_http_client_wrapper = impl_ty_name.is_some_and(|t| {
                    t.ends_with("Client")
                        && (t.contains("Http") || t.contains("Reqwest") || t.contains("Grpc"))
                }) && (ty_str.starts_with("Request<") || ty_str.contains("::Request<"));
                if !is_framework_plumbing
                    && !is_outbound_http_client_wrapper
                    && is_web_source_type(&ty_str, is_async)
                {
                    is_handler_like = true;
                    let source_mask = if ty_str.contains("Path<Uuid>")
                        || ty_str.contains("Path<uuid::Uuid>")
                    {
                        TaintMask::PANIC
                    } else {
                        TaintMask::ALL_INPUT
                    };
                    for v in &bound_vars {
                        builder.push_stmt(
                            entry,
                            IrStmt::TaintSource {
                                var: v.clone(),
                                mask: source_mask,
                                label: format!("HTTP extractor `{ty_str}`"),
                                span: self.span_of(pt),
                            },
                        );
                    }
                } else if !is_framework_plumbing
                    && non_client_impl
                    && is_mcp_jsonrpc_param_type(&ty_str)
                {
                    is_mcp_jsonrpc_handler = true;
                    is_handler_like = true;
                    for v in &bound_vars {
                        builder.mcp_jsonrpc_vars.insert(v.clone());
                        builder.push_stmt(
                            entry,
                            IrStmt::TaintSource {
                                var: v.clone(),
                                mask: TaintMask::ALL_INPUT.union(TaintMask::MCP_TOOL),
                                label: format!("MCP JSON-RPC tools/call `{v}: {ty_str}`"),
                                span: self.span_of(pt),
                            },
                        );
                    }
                } else if !is_framework_plumbing && is_mcp_sampling_param_type(&ty_str) {
                    is_mcp_sampling_handler = true;
                    is_handler_like = true;
                    for v in &bound_vars {
                        builder.push_stmt(
                            entry,
                            IrStmt::TaintSource {
                                var: v.clone(),
                                mask: TaintMask::MCP_TOOL.union(TaintMask::PROMPT),
                                label: format!("MCP sampling/createMessage `{v}: {ty_str}`"),
                                span: self.span_of(pt),
                            },
                        );
                    }
                } else if (is_mcp_tool || is_mcp_resource_handler || is_mcp_jsonrpc_handler)
                    && !ty_str.contains("State")
                    && !ty_str.contains("Context")
                    && !ty_str.contains("RequestContext")
                {
                    for v in &bound_vars {
                        if is_mcp_jsonrpc_handler {
                            builder.mcp_jsonrpc_vars.insert(v.clone());
                        }
                        builder.push_stmt(
                            entry,
                            IrStmt::TaintSource {
                                var: v.clone(),
                                mask: TaintMask::ALL_INPUT.union(TaintMask::MCP_TOOL),
                                label: format!("MCP tool/resource argument `{v}: {ty_str}`"),
                                span: self.span_of(pt),
                            },
                        );
                    }
                } else {
                    // Tag parameters that represent cryptographic secrets/HMACs/tokens,
                    // excluding non-crypto compiler/Wasm/AST type signatures (e.g. `VMSharedTypeIndex`, `Signature`).
                    for v in &bound_vars {
                        if is_handler_like && matches!(ty_str.as_str(), "u64" | "i64" | "u128" | "i128") {
                            builder.push_stmt(
                                entry,
                                IrStmt::TaintSource {
                                    var: v.clone(),
                                    mask: TaintMask::ALLOC,
                                    label: format!("handler 64-bit length parameter `{v}: {ty_str}`"),
                                    span: self.span_of(pt),
                                },
                            );
                        }
                        if is_secret_var_name(v) && !is_non_crypto_signature_param(v, &ty_str) {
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
        builder.returns_raw_ptr = return_type_has_raw_ptr(&sig.output);
        builder.is_handler_like = is_handler_like;
        builder.is_test = is_test;
        builder.is_async = is_async;
        builder.is_extern_c = is_extern_c;
        builder.is_mcp_tool = is_mcp_tool;
        builder.is_mcp_jsonrpc_handler = is_mcp_jsonrpc_handler;
        builder.is_mcp_sampling_handler = is_mcp_sampling_handler;
        builder.is_mcp_resource_handler = is_mcp_resource_handler;
        builder.is_agent_fetcher = is_agent_fetcher;
        builder.is_proc_macro = is_proc_macro;
        builder.is_framework_plumbing = is_framework_plumbing;
        builder.is_drop_impl = is_drop_impl && name == "drop";
        builder.is_build_script = self.is_build_script;
        builder.panic_abort_profile = self.panic_abort_profile;
        let _exit = builder.lower_fn_body(entry, block);

        // Post-function structural checks (zero-FP whole-body guards!)
        if !is_test {
            // 1. WebSocket upgrade missing Origin header (`WARD-WSORIG-062`)
            if has_ws_upgrade && !builder.saw_origin_check {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::WebSocketOriginMissing,
                    subject: qualified_name.clone(),
                    detail: format!("WebSocket handler `{qualified_name}` accepts `WebSocketUpgrade` without checking the `Origin` header."),
                    witness: "Cross-site attacker page can establish an authenticated WebSocket session (CSWSH).".into(),
                    field_type: None,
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
                    field_type: None,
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
                    field_type: None,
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
                    field_type: None,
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
                    field_type: None,
                    span: span.clone(),
                });
            }
            // 6. IPv4-only SSRF URL validator missing IPv6 / IPv4-mapped IPv6 checks (`WARD-SSRFIPV6-172`)
            let is_ssrf_validator = fn_l.contains("ssrf")
                || fn_l.contains("validate_url")
                || fn_l.contains("is_safe_url")
                || fn_l.contains("check_url")
                || fn_l.contains("is_allowed_url")
                || fn_l.contains("block_internal");
            if is_ssrf_validator && builder.saw_ipv4_ssrf_literal && !builder.saw_ipv6_ssrf_guard {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::IncompleteIpv4OnlySsrfCheck,
                    subject: qualified_name.clone(),
                    detail: format!("SSRF validator `{qualified_name}` only blocks IPv4 strings without checking IPv6 (`::1`, `::ffff:127.0.0.1`, `fe80::`, `fc00::`)."),
                    witness: "Attacker bypasses string-based IPv4 blocklist via `http://[::ffff:169.254.169.254]/` or `http://[::1]/`.".into(),
                    field_type: None,
                    span: span.clone(),
                });
            }
            // 7. `Box::into_raw` inside HTTP handler without matching `Box::from_raw` (`WARD-BOXLEAK-178`)
            if is_handler_like && builder.saw_box_into_raw && !builder.saw_box_from_raw {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::BoxIntoRawWithoutReclaim,
                    subject: qualified_name.clone(),
                    detail: format!("HTTP handler `{qualified_name}` calls `Box::into_raw()` without reclaiming ownership via `Box::from_raw()`."),
                    witness: "Each incoming HTTP request permanently leaks heap memory until OOM.".into(),
                    field_type: None,
                    span: span.clone(),
                });
            }
            // 8. `Pin::get_unchecked_mut()` paired with `mem::swap`/`mem::replace` on the pinned value (`WARD-PINMOVE-183`)
            if builder.saw_pin_get_unchecked_mut && builder.saw_mem_swap_or_replace {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::UnsafePinGetUncheckedMut,
                    subject: qualified_name.clone(),
                    detail: format!("`{qualified_name}` projects pinned data via `Pin::get_unchecked_mut()` and calls `mem::swap`/`mem::replace`."),
                    witness: "Moving out of a pinned `!Unpin` value breaks Rust's pinning drop guarantee (UB).".into(),
                    field_type: None,
                    span: span.clone(),
                });
            }
            // 9. Tar `entries()` unpacked without `entry_type()` symlink/hardlink check (`WARD-TARLINK-185`)
            if builder.saw_tar_entries_unpack && !builder.saw_tar_entry_type_check {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::TarUncheckedLinkEntry,
                    subject: qualified_name.clone(),
                    detail: format!("`{qualified_name}` unpacks tar archive entries without rejecting `EntryType::Symlink` or `EntryType::Link`."),
                    witness: "Malicious tarball plants symlink pointing to `/etc/cron.d/` and writes outside extract dir.".into(),
                    field_type: None,
                    span: span.clone(),
                });
            }
            // 10. Zip archive `io::copy()` without `.take(MAX_BYTES)` / `.size()` cap (`WARD-ZIPRATIO-186`)
            if builder.saw_zip_io_copy && !builder.saw_zip_size_cap {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::ZipUncheckedDecompressedSize,
                    subject: qualified_name.clone(),
                    detail: format!("`{qualified_name}` copies zip entry stream via `io::copy` without enforcing a `.take(MAX_BYTES)` decompression cap."),
                    witness: "High-ratio zip bomb expands megabytes into tens of gigabytes on disk or in RAM.".into(),
                    field_type: None,
                    span: span.clone(),
                });
            }
            // 11. Login handler sets authenticated session without regenerating session ID (`WARD-SESSFIX-196`)
            let is_login_fn = fn_l.contains("login")
                || fn_l.contains("signin")
                || fn_l.contains("sign_in")
                || fn_l.contains("authenticate_user");
            if is_login_fn && builder.saw_session_auth_insert && !builder.saw_session_renew {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::SessionNotRegeneratedOnLogin,
                    subject: qualified_name.clone(),
                    detail: format!("Login handler `{qualified_name}` writes authenticated user identity into session without calling `.renew()` / `.cycle_id()`."),
                    witness: "Attacker who pre-plants a victim session cookie inherits the authenticated session (session fixation).".into(),
                    field_type: None,
                    span: span.clone(),
                });
            }
            // 12. Insecure proxy IP extractor in handler (`WARD-TRUSTPROXY-204`)
            if builder.saw_insecure_proxy_extractor {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::WebFrameworkInsecureProxyTrust,
                    subject: qualified_name.clone(),
                    detail: format!("Handler `{qualified_name}` accepts spoofable `InsecureClientIp` / `ProxyAddress` extractor without trusted proxy verification."),
                    witness: "Client-supplied `X-Forwarded-For` header spoofs peer IP for rate-limit or allowlist bypass.".into(),
                    field_type: None,
                    span: span.clone(),
                });
            }
            // 13. Unbounded multipart upload loop buffering `.bytes()`/`.text()` (`WARD-MULTIPART-207`)
            if builder.has_multipart_extractor
                && builder.saw_multipart_unbounded_read
                && !builder.saw_multipart_size_cap
            {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::UnboundedMultipartUploadLoop,
                    subject: qualified_name.clone(),
                    detail: format!("Multipart handler `{qualified_name}` buffers field `.bytes()`/`.text()` inside loop without field count or byte budget."),
                    witness: "Unbounded multipart upload streams exhaust server RAM before completion.".into(),
                    field_type: None,
                    span: span.clone(),
                });
            }
            // 14. Raw `CookieJar` session cookie missing `http_only`/`secure` (`WARD-COOKIESEC-208`)
            if builder.saw_session_cookie_raw_add && !builder.saw_cookie_secure_flags {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::UnprotectedSessionCookieJar,
                    subject: qualified_name.clone(),
                    detail: format!("Handler `{qualified_name}` adds a session/auth cookie to raw `CookieJar` without `.http_only(true)` and `.secure(true)`."),
                    witness: "Session cookie lacks HttpOnly/Secure flags, enabling theft via XSS or plaintext HTTP.".into(),
                    field_type: None,
                    span: span.clone(),
                });
            }
            // 15. Remote Kafka broker configured without SASL or mTLS auth (`WARD-KAFKAAUTH-214`)
            if builder.kafka_remote_broker && !builder.kafka_has_auth {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::KafkaUnauthenticatedBrokerConfig,
                    subject: qualified_name.clone(),
                    detail: format!("`{qualified_name}` connects to a remote Kafka broker without SASL credentials or mTLS client certificate."),
                    witness: "Unauthenticated broker configuration exposes topics to unauthorized producers/consumers.".into(),
                    field_type: None,
                    span: span.clone(),
                });
            }
            // 16. MCP Streamable HTTP / SSE handler missing `Origin` validation (`WARD-MCPORIGIN-226`)
            if is_mcp_sse_handler && !builder.saw_origin_check {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::McpSseMissingOriginValidation,
                    subject: qualified_name.clone(),
                    detail: format!("MCP SSE/Streamable HTTP handler `{qualified_name}` does not validate the `Origin` header."),
                    witness: "Cross-origin DNS rebinding page invokes local/internal MCP tools from victim browser.".into(),
                    field_type: None,
                    span: span.clone(),
                });
            }
            // 17. Unscoped RAG vector database search inside handler (`WARD-RAGTENANT-228`)
            if is_handler_like && builder.saw_vector_search && !builder.saw_vector_tenant_filter {
                self.program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::RagVectorSearchUnscopedTenant,
                    subject: qualified_name.clone(),
                    detail: format!("Handler `{qualified_name}` executes a vector similarity search without a tenant, org or namespace filter."),
                    witness: "Cross-tenant RAG retrieval leaks private embeddings and documents from other tenants.".into(),
                    field_type: None,
                    span: builder.vector_search_span.clone().unwrap_or_else(|| span.clone()),
                });
            }
            // 18. JWT `validate_exp = false` without explicit manual expiration/time-window check (`WARD-JWTEXP-028`)
            if let Some((lhs_txt, exp_span)) = builder.saw_validate_exp_false.take() {
                if !builder.saw_manual_exp_check {
                    self.program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::JwtExpirationDisabled,
                        subject: qualified_name.clone(),
                        detail: format!("JWT `{lhs_txt} = false` disables token expiration/lifetime verification."),
                        witness: "Expired or stolen JWT tokens remain accepted indefinitely.".into(),
                        field_type: None,
                        span: exp_span,
                    });
                }
            }
            // 19. Plaintext private key / PEM / seed file write without `0o600` permissions (`WARD-KEYFILEWRITE-251`)
            if let Some((key_desc, key_span)) = builder.saw_key_file_write.take() {
                if !builder.saw_restrictive_key_mode {
                    self.program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::PlaintextPrivateKeyFileWrite,
                        subject: qualified_name.clone(),
                        detail: format!(
                            "`{qualified_name}` writes plaintext private key/seed material ({key_desc}) to disk without enforcing `0o600` permissions or encryption."
                        ),
                        witness: "Default umask permissions expose private key or seed phrase to local users.".into(),
                        field_type: None,
                        span: key_span,
                    });
                }
            }
            // 20. Wasmtime/Wasmer engine/store execution without fuel or epoch interruption (`WARD-WASMFUEL-252`)
            if let Some(wasm_span) = builder.saw_wasm_engine_or_store_exec.take() {
                if !builder.saw_wasm_fuel_or_epoch {
                    self.program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::WasmtimeNoFuelOrEpochLimit,
                        subject: qualified_name.clone(),
                        detail: format!(
                            "`{qualified_name}` instantiates or runs a WASM engine/store without `consume_fuel(true)` or `epoch_interruption(true)`."
                        ),
                        witness: "Untrusted WASM guest infinite loop permanently starves host CPU threads.".into(),
                        field_type: None,
                        span: wasm_span,
                    });
                }
            }
            // 21. WASM linear memory without `ResourceLimiter` / `StoreLimitsBuilder` cap (`WARD-WASMMEM-254`)
            if let Some(mem_span) = builder.saw_wasm_store_instantiate.take() {
                if !builder.saw_wasm_memory_limiter {
                    self.program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::WasmUnboundedLinearMemory,
                        subject: qualified_name.clone(),
                        detail: format!(
                            "`{qualified_name}` creates a WASM `Store` and instantiates a guest without attaching a `ResourceLimiter` / `StoreLimitsBuilder` memory cap."
                        ),
                        witness: "Guest `memory.grow` loop exhausts host RAM (OOM DoS).".into(),
                        field_type: None,
                        span: mem_span,
                    });
                }
            }
            // 22. `async-graphql` multi-statement `Schema::build` without depth or complexity limit (`WARD-ASYNCGQLDEPTH-260`)
            if let Some(gql_span) = builder.saw_async_graphql_build.take() {
                if !builder.saw_graphql_depth_or_complexity {
                    self.program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::AsyncGraphqlMissingDepthOrComplexityLimit,
                        subject: qualified_name.clone(),
                        detail: format!(
                            "`{qualified_name}` builds an `async-graphql` schema without calling `.limit_depth(...)` or `.limit_complexity(...)`."
                        ),
                        witness: "Deeply nested GraphQL queries exhaust resolver CPU and memory.".into(),
                        field_type: None,
                        span: gql_span,
                    });
                }
            }
            // 23. `async-graphql` GraphiQL / Playground / introspection exposed in prod without dev/auth guard (`WARD-ASYNCGQLINTRO-261`)
            if let Some((intro_desc, intro_span)) = builder.saw_async_graphql_introspection.take() {
                if !has_auth_extractor
                    && !builder.saw_dev_mode_guard
                    && !builder.saw_disable_introspection
                {
                    self.program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::AsyncGraphqlIntrospectionInProd,
                        subject: qualified_name.clone(),
                        detail: format!(
                            "`{qualified_name}` exposes {intro_desc} without a `cfg!(debug_assertions)` dev guard or authentication."
                        ),
                        witness: "Unauthenticated clients enumerate internal GraphQL types, fields and mutations.".into(),
                        field_type: None,
                        span: intro_span,
                    });
                }
            }
            // 24. Tonic gRPC service missing `.max_decoding_message_size(...)` (`WARD-TONICMAXSIZE-262`)
            if builder.saw_tonic_server_builder {
                for (svc_name, svc_span) in builder.tonic_unbounded_added_services.drain(..) {
                    self.program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::TonicMissingMaxDecodingMessageSize,
                        subject: qualified_name.clone(),
                        detail: format!(
                            "Tonic gRPC service `{svc_name}` registered without `.max_decoding_message_size(...)` cap."
                        ),
                        witness: "Oversized gRPC protobuf request exhausts server memory.".into(),
                        field_type: None,
                        span: svc_span,
                    });
                }
            }
            // 25. Tonic gRPC reflection exposed without auth interceptor or dev guard (`WARD-TONICREFLECT-263`)
            if let Some(refl_span) = builder.saw_tonic_reflection_build.take() {
                if !has_auth_extractor
                    && !builder.saw_tonic_reflection_auth
                    && !builder.saw_dev_mode_guard
                {
                    self.program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::TonicReflectionUnauthenticated,
                        subject: qualified_name.clone(),
                        detail: format!(
                            "`{qualified_name}` registers `tonic_reflection` gRPC reflection without an authentication interceptor or `cfg!(debug_assertions)` guard."
                        ),
                        witness: "Unauthenticated clients discover all internal gRPC services and protobuf definitions.".into(),
                        field_type: None,
                        span: refl_span,
                    });
                }
            }
            // 26. Unvalidated HTTPS model weight download without SHA-256/BLAKE3 digest check (`WARD-MODELHASH-280`)
            if let Some((model_url, model_span)) = builder.saw_model_weight_download.take() {
                if !builder.saw_model_digest_verify {
                    self.program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::UnvalidatedModelWeightDownload,
                        subject: qualified_name.clone(),
                        detail: format!(
                            "`{qualified_name}` downloads ML model weights (`{model_url}`) without verifying a SHA-256 or BLAKE3 digest."
                        ),
                        witness: "Tampered or MITM-substituted model weights execute untrusted ops/backdoors.".into(),
                        field_type: None,
                        span: model_span,
                    });
                }
            }
            // 27. `ManuallyDrop::new(...)` leaked inside HTTP handler without drop/take/into_inner (`WARD-MANDROP-271`)
            if is_handler_like {
                for (md_var, md_span) in &builder.manually_drop_vars {
                    if !builder.manually_drop_dropped.contains(md_var)
                        && !builder.manually_drop_consumed.contains(md_var)
                    {
                        self.program.module_findings.push(ModuleFindingIr {
                            rule: RuleId::ManuallyDropDoubleDropOrLeak,
                            subject: qualified_name.clone(),
                            detail: format!(
                                "HTTP handler `{qualified_name}` wraps `{md_var}` in `ManuallyDrop::new(...)` without calling `drop`/`take`/`into_inner`."
                            ),
                            witness: format!(
                                "`{md_var}` leaks heap/file resources on every incoming HTTP request until OOM."
                            ),
                            field_type: None,
                            span: md_span.clone(),
                        });
                    }
                }
            }
            // 28. Shared global AI agent conversation memory accessed without tenant/session scoping (`WARD-AGENTMEMLEAK-281`)
            if let Some((mem_name, mem_span)) = builder.saw_global_agent_memory_use.take() {
                if !builder.saw_agent_tenant_scope {
                    self.program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::AgentMemoryCrossTenantLeak,
                        subject: qualified_name.clone(),
                        detail: format!(
                            "`{qualified_name}` accesses shared AI agent conversation memory `{mem_name}` without tenant, user or session scoping."
                        ),
                        witness: "Conversation turns from one tenant leak into prompts and responses for other tenants.".into(),
                        field_type: None,
                        span: mem_span,
                    });
                }
            }
            // 29. `DefaultBodyLimit::disable()` without paired `RequestBodyLimitLayer::new(...)` (`WARD-BODYLIMIT-045`)
            if !builder.pending_body_limit_disable.is_empty() {
                let pending = std::mem::take(&mut builder.pending_body_limit_disable);
                if builder.saw_explicit_body_limit_layer {
                    for (callee, lim_span) in pending {
                        builder.push_stmt(
                            entry,
                            IrStmt::Sink {
                                rule: RuleId::DisabledBodyLimit,
                                sink_name: callee,
                                arg_vars: Vec::new(),
                                statically_safe_reason: Some(
                                    "DefaultBodyLimit::disable paired with explicit RequestBodyLimitLayer".into(),
                                ),
                                span: lim_span,
                            },
                        );
                    }
                } else {
                    for (callee, lim_span) in pending {
                        self.program.module_findings.push(ModuleFindingIr {
                            rule: RuleId::DisabledBodyLimit,
                            subject: qualified_name.clone(),
                            detail: format!("`{callee}` disables HTTP request body size limits."),
                            witness: "Single unbounded POST request exhausts server memory (OOM DoS).".into(),
                            field_type: None,
                            span: lim_span,
                        });
                    }
                }
            }
            // 30. Unbounded stdio/SSE JSON-RPC frame deserialization without byte cap (`WARD-MCPRPCSIZE-288`)
            if let Some((rpc_call, rpc_span)) = builder.saw_unbounded_jsonrpc_read.take() {
                if !builder.saw_jsonrpc_frame_cap {
                    self.program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::UnboundedJsonRpcStreamDeser,
                        subject: qualified_name.clone(),
                        detail: format!(
                            "MCP/JSON-RPC stream reader `{qualified_name}` calls `{rpc_call}` without `.take(...)` or explicit frame byte cap."
                        ),
                        witness: "Single oversized newline-less JSON-RPC frame exhausts server memory before parsing.".into(),
                        field_type: None,
                        span: rpc_span,
                    });
                }
            }
            // 31. AI agent or MCP tool spawns child process without `.env_clear()` (`WARD-AGENTSANDBOX-297`)
            if let Some((cmd_desc, cmd_span)) = builder.saw_agent_subprocess_spawn.take() {
                if !builder.saw_cmd_env_clear {
                    self.program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::AgentSubprocessEnvInheritance,
                        subject: qualified_name.clone(),
                        detail: format!(
                            "AI agent/MCP tool `{qualified_name}` spawns `{cmd_desc}` without `.env_clear()` environment secret isolation."
                        ),
                        witness: "Child subprocess inherits parent `OPENAI_API_KEY`, `ANTHROPIC_API_KEY` and cloud IAM secrets.".into(),
                        field_type: None,
                        span: cmd_span,
                    });
                }
            }
            // 32. Unverified JWT payload base64-decoded or trusted without cryptographic signature check (`WARD-JWTCLAIMS-299`)
            if let Some((jwt_desc, jwt_span)) = builder.saw_unverified_jwt_claims_decode.take() {
                if !builder.saw_jwt_sig_verify {
                    self.program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::JwtInsecureUnverifiedPayloadUse,
                        subject: qualified_name.clone(),
                        detail: format!(
                            "`{qualified_name}` extracts JWT claims via `{jwt_desc}` without verifying the cryptographic signature."
                        ),
                        witness: "Attacker-forged base64url JWT claims (`role: admin`) are trusted without signature verification.".into(),
                        field_type: None,
                        span: jwt_span,
                    });
                }
            }
            // 33. TLS 1.3 0-RTT early data enabled on server without anti-replay guard (`WARD-TLS13EARLY-310`)
            if let Some((ed_desc, ed_span)) = builder.saw_tls13_early_data.take() {
                if !builder.saw_early_data_replay_guard {
                    self.program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::RustlsEarlyDataReplayUnchecked,
                        subject: qualified_name.clone(),
                        detail: format!(
                            "`{qualified_name}` enables TLS 1.3 0-RTT early data (`{ed_desc}`) without an anti-replay guard."
                        ),
                        witness: "Captured 0-RTT ClientHello payload can be replayed by network attackers to duplicate requests.".into(),
                        field_type: None,
                        span: ed_span,
                    });
                }
            }
            // 34. Direct AWS IMDSv1 `169.254.169.254/latest/meta-data` fetch without IMDSv2 token (`WARD-IMDSV1-314`)
            if let Some((imds_url, imds_span)) = builder.saw_imdsv1_fetch.take() {
                if !builder.saw_imdsv2_token {
                    self.program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::AwsImdsV1UnauthenticatedFetch,
                        subject: qualified_name.clone(),
                        detail: format!(
                            "`{qualified_name}` queries AWS IMDSv1 `{imds_url}` directly without `X-aws-ec2-metadata-token` IMDSv2 session binding."
                        ),
                        witness: "IMDSv1 fallback permits trivial SSRF theft of EC2 instance IAM role credentials.".into(),
                        field_type: None,
                        span: imds_span,
                    });
                }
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
            param_types,
            has_self,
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
    regex_patterns: &'a HashMap<String, String>,
    file_mut_statics: &'a HashSet<String>,
    file_extern_mut_statics: &'a HashSet<String>,
    global_agent_memory_statics: &'a HashSet<String>,
    local_regex_patterns: HashMap<String, String>,
    var_types: HashMap<String, String>,
    registry: &'a RuleRegistry,
    fn_name: String,
    impl_ty_name: Option<String>,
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
    is_mcp_resource_handler: bool,
    is_agent_fetcher: bool,
    is_proc_macro: bool,
    is_framework_plumbing: bool,
    is_drop_impl: bool,
    is_build_script: bool,
    has_multipart_extractor: bool,
    saw_multipart_unbounded_read: bool,
    saw_multipart_size_cap: bool,
    saw_insecure_proxy_extractor: bool,
    raw_cookie_jar_vars: HashSet<String>,
    saw_session_cookie_raw_add: bool,
    saw_cookie_secure_flags: bool,
    kafka_remote_broker: bool,
    kafka_has_auth: bool,
    saw_vector_search: bool,
    saw_vector_tenant_filter: bool,
    vector_search_span: Option<SourceSpan>,
    saw_html_sanitizer: bool,
    uninit_slice_vars: HashSet<String>,
    pinned_local_vars: HashSet<String>,
    raw_ptr_params: HashSet<String>,
    checked_nonnull_ptrs: HashSet<String>,
    borrowed_or_foreign_c_ptrs: HashSet<String>,
    all_local_vars: HashSet<String>,
    in_unsafe: bool,
    in_catch_unwind: bool,
    panic_abort_profile: Option<&'a str>,
    in_spawn_closure: bool,
    in_loop: bool,
    in_predicate_arg: bool,
    in_wasm_cfg: bool,
    nonempty_split_iter_vars: HashSet<String>,
    option_some_wrapped_vars: HashSet<String>,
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
    saw_exclusive_file_lock: bool,
    saw_zst_size_assert: bool,
    saw_validate_exp_false: Option<(String, SourceSpan)>,
    saw_manual_exp_check: bool,
    returns_raw_ptr: bool,
    str_param_vars: HashSet<String>,
    cstr_vars: HashSet<String>,
    length_delimited_ffi_vars: HashSet<String>,
    range_bounded_vars: HashSet<String>,
    pinned_unchecked_vars: HashSet<String>,
    http_client_vars: HashSet<String>,
    local_stack_vars: HashSet<String>,
    zero_size_layouts: HashSet<String>,
    relaxed_atomic_ptrs: HashSet<String>,
    active_mut_deref_ptrs: HashMap<String, String>,
    saw_ipv4_ssrf_literal: bool,
    saw_ipv6_ssrf_guard: bool,
    saw_box_into_raw: bool,
    saw_box_from_raw: bool,
    saw_pin_get_unchecked_mut: bool,
    saw_mem_swap_or_replace: bool,
    saw_tar_entries: bool,
    saw_tar_entries_unpack: bool,
    saw_tar_entry_type_check: bool,
    saw_zip_archive_ctx: bool,
    saw_zip_io_copy: bool,
    saw_zip_size_cap: bool,
    saw_session_auth_insert: bool,
    saw_session_renew: bool,
    active_std_mutex_guard: Option<String>,
    active_std_rwlock_guard: Option<String>,
    active_rwlock_readers: HashMap<String, String>,
    // Phase 7 (WARD-242..WARD-281) precision trackers
    is_interrupt_handler: bool,
    is_financial_fn: bool,
    is_non_fin_float_ctx: bool,
    in_dev_cfg_guard: bool,
    in_critical_section: bool,
    saw_dev_mode_guard: bool,
    float_money_vars: HashSet<String>,
    financial_int_vars: HashSet<String>,
    non_crypto_rng_vars: HashSet<String>,
    used_ecdsa_nonces: HashSet<String>,
    saw_key_file_write: Option<(String, SourceSpan)>,
    saw_restrictive_key_mode: bool,
    saw_wasm_engine_or_store_exec: Option<SourceSpan>,
    saw_wasm_store_created: bool,
    saw_wasm_store_instantiate: Option<SourceSpan>,
    saw_wasm_memory_limiter: bool,
    saw_async_graphql_build: Option<SourceSpan>,
    saw_graphql_depth_or_complexity: bool,
    saw_async_graphql_introspection: Option<(String, SourceSpan)>,
    saw_disable_introspection: bool,
    saw_tonic_server_builder: bool,
    tonic_unbounded_service_vars: HashMap<String, String>,
    tonic_unbounded_added_services: Vec<(String, SourceSpan)>,
    saw_tonic_reflection_build: Option<SourceSpan>,
    saw_tonic_reflection_auth: bool,
    insecure_http_client_vars: HashSet<String>,
    manually_drop_vars: HashMap<String, SourceSpan>,
    manually_drop_dropped: HashSet<String>,
    manually_drop_consumed: HashSet<String>,
    borrowed_raw_ptrs: HashSet<String>,
    raw_untrusted_byte_vars: HashSet<String>,
    ptr_base_origin: HashMap<String, String>,
    lock_guard_vars: HashSet<String>,
    active_refcell_guard: Option<String>,
    ebpf_map_lookup_vars: HashSet<String>,
    branch_taint_vars: Vec<Vec<String>>,
    nonzero_checked_vars: HashSet<String>,
    saw_script_sandbox_limit: bool,
    saw_model_weight_download: Option<(String, SourceSpan)>,
    saw_model_digest_verify: bool,
    agent_memory_vars: HashSet<String>,
    saw_global_agent_memory_use: Option<(String, SourceSpan)>,
    saw_agent_tenant_scope: bool,
    // Round-2 FP precision trackers
    pending_body_limit_disable: Vec<(String, SourceSpan)>,
    saw_explicit_body_limit_layer: bool,
    vec_capacity_vars: HashMap<String, String>,
    nan_guarded_vars: HashSet<String>,
    // Phase 8 (WARD-282..WARD-320) precision trackers
    is_mcp_jsonrpc_handler: bool,
    is_mcp_sampling_handler: bool,
    is_mcp_jsonrpc_ctx: bool,
    mcp_jsonrpc_vars: HashSet<String>,
    saw_unbounded_jsonrpc_read: Option<(String, SourceSpan)>,
    saw_jsonrpc_frame_cap: bool,
    inbound_auth_token_vars: HashSet<String>,
    saw_agent_subprocess_spawn: Option<(String, SourceSpan)>,
    saw_cmd_env_clear: bool,
    saw_unverified_jwt_claims_decode: Option<(String, SourceSpan)>,
    saw_jwt_sig_verify: bool,
    jwt_split_part_vars: HashSet<String>,
    jwt_b64_decoded_vars: HashSet<String>,
    predictable_temp_path_vars: HashSet<String>,
    network_stream_vars: HashSet<String>,
    u64_len_vars: HashSet<String>,
    u64_truncated_vars: HashMap<String, String>,
    nullable_c_str_ptrs: HashSet<String>,
    c_malloc_ptrs: HashSet<String>,
    hkdf_expand_labels: HashSet<(String, String)>,
    saw_tls13_early_data: Option<(String, SourceSpan)>,
    saw_early_data_replay_guard: bool,
    saw_imdsv1_fetch: Option<(String, SourceSpan)>,
    saw_imdsv2_token: bool,
    forwarded_host_vars: HashSet<String>,
    depth: usize,
}

impl<'a> CfgBuilder<'a> {
    fn new(
        file: PathBuf,
        const_paths: &'a HashMap<String, String>,
        regex_patterns: &'a HashMap<String, String>,
        registry: &'a RuleRegistry,
        file_mut_statics: &'a HashSet<String>,
        file_extern_mut_statics: &'a HashSet<String>,
        global_agent_memory_statics: &'a HashSet<String>,
    ) -> Self {
        Self {
            file,
            const_paths,
            regex_patterns,
            file_mut_statics,
            file_extern_mut_statics,
            global_agent_memory_statics,
            local_regex_patterns: HashMap::new(),
            var_types: HashMap::new(),
            registry,
            fn_name: String::new(),
            impl_ty_name: None,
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
            is_mcp_resource_handler: false,
            is_agent_fetcher: false,
            is_proc_macro: false,
            is_framework_plumbing: false,
            is_drop_impl: false,
            is_build_script: false,
            has_multipart_extractor: false,
            saw_multipart_unbounded_read: false,
            saw_multipart_size_cap: false,
            saw_insecure_proxy_extractor: false,
            raw_cookie_jar_vars: HashSet::new(),
            saw_session_cookie_raw_add: false,
            saw_cookie_secure_flags: false,
            kafka_remote_broker: false,
            kafka_has_auth: false,
            saw_vector_search: false,
            saw_vector_tenant_filter: false,
            vector_search_span: None,
            saw_html_sanitizer: false,
            uninit_slice_vars: HashSet::new(),
            pinned_local_vars: HashSet::new(),
            raw_ptr_params: HashSet::new(),
            checked_nonnull_ptrs: HashSet::new(),
            borrowed_or_foreign_c_ptrs: HashSet::new(),
            all_local_vars: HashSet::new(),
            in_unsafe: false,
            in_catch_unwind: false,
            panic_abort_profile: None,
            in_spawn_closure: false,
            in_loop: false,
            in_predicate_arg: false,
            in_wasm_cfg: false,
            nonempty_split_iter_vars: HashSet::new(),
            option_some_wrapped_vars: HashSet::new(),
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
            saw_exclusive_file_lock: false,
            saw_zst_size_assert: false,
            saw_validate_exp_false: None,
            saw_manual_exp_check: false,
            returns_raw_ptr: false,
            str_param_vars: HashSet::new(),
            cstr_vars: HashSet::new(),
            length_delimited_ffi_vars: HashSet::new(),
            range_bounded_vars: HashSet::new(),
            pinned_unchecked_vars: HashSet::new(),
            http_client_vars: HashSet::new(),
            local_stack_vars: HashSet::new(),
            zero_size_layouts: HashSet::new(),
            relaxed_atomic_ptrs: HashSet::new(),
            active_mut_deref_ptrs: HashMap::new(),
            saw_ipv4_ssrf_literal: false,
            saw_ipv6_ssrf_guard: false,
            saw_box_into_raw: false,
            saw_box_from_raw: false,
            saw_pin_get_unchecked_mut: false,
            saw_mem_swap_or_replace: false,
            saw_tar_entries: false,
            saw_tar_entries_unpack: false,
            saw_tar_entry_type_check: false,
            saw_zip_archive_ctx: false,
            saw_zip_io_copy: false,
            saw_zip_size_cap: false,
            saw_session_auth_insert: false,
            saw_session_renew: false,
            active_std_mutex_guard: None,
            active_std_rwlock_guard: None,
            active_rwlock_readers: HashMap::new(),
            is_interrupt_handler: false,
            is_financial_fn: false,
            is_non_fin_float_ctx: false,
            in_dev_cfg_guard: false,
            in_critical_section: false,
            saw_dev_mode_guard: false,
            float_money_vars: HashSet::new(),
            financial_int_vars: HashSet::new(),
            non_crypto_rng_vars: HashSet::new(),
            used_ecdsa_nonces: HashSet::new(),
            saw_key_file_write: None,
            saw_restrictive_key_mode: false,
            saw_wasm_engine_or_store_exec: None,
            saw_wasm_store_created: false,
            saw_wasm_store_instantiate: None,
            saw_wasm_memory_limiter: false,
            saw_async_graphql_build: None,
            saw_graphql_depth_or_complexity: false,
            saw_async_graphql_introspection: None,
            saw_disable_introspection: false,
            saw_tonic_server_builder: false,
            tonic_unbounded_service_vars: HashMap::new(),
            tonic_unbounded_added_services: Vec::new(),
            saw_tonic_reflection_build: None,
            saw_tonic_reflection_auth: false,
            insecure_http_client_vars: HashSet::new(),
            manually_drop_vars: HashMap::new(),
            manually_drop_dropped: HashSet::new(),
            manually_drop_consumed: HashSet::new(),
            borrowed_raw_ptrs: HashSet::new(),
            raw_untrusted_byte_vars: HashSet::new(),
            ptr_base_origin: HashMap::new(),
            lock_guard_vars: HashSet::new(),
            active_refcell_guard: None,
            ebpf_map_lookup_vars: HashSet::new(),
            branch_taint_vars: Vec::new(),
            nonzero_checked_vars: HashSet::new(),
            saw_script_sandbox_limit: false,
            saw_model_weight_download: None,
            saw_model_digest_verify: false,
            agent_memory_vars: HashSet::new(),
            saw_global_agent_memory_use: None,
            saw_agent_tenant_scope: false,
            pending_body_limit_disable: Vec::new(),
            saw_explicit_body_limit_layer: false,
            vec_capacity_vars: HashMap::new(),
            nan_guarded_vars: HashSet::new(),
            is_mcp_jsonrpc_handler: false,
            is_mcp_sampling_handler: false,
            is_mcp_jsonrpc_ctx: false,
            mcp_jsonrpc_vars: HashSet::new(),
            saw_unbounded_jsonrpc_read: None,
            saw_jsonrpc_frame_cap: false,
            inbound_auth_token_vars: HashSet::new(),
            saw_agent_subprocess_spawn: None,
            saw_cmd_env_clear: false,
            saw_unverified_jwt_claims_decode: None,
            saw_jwt_sig_verify: false,
            jwt_split_part_vars: HashSet::new(),
            jwt_b64_decoded_vars: HashSet::new(),
            predictable_temp_path_vars: HashSet::new(),
            network_stream_vars: HashSet::new(),
            u64_len_vars: HashSet::new(),
            u64_truncated_vars: HashMap::new(),
            nullable_c_str_ptrs: HashSet::new(),
            c_malloc_ptrs: HashSet::new(),
            hkdf_expand_labels: HashSet::new(),
            saw_tls13_early_data: None,
            saw_early_data_replay_guard: false,
            saw_imdsv1_fetch: None,
            saw_imdsv2_token: false,
            forwarded_host_vars: HashSet::new(),
            depth: 0,
        }
    }

    #[inline]
    fn span_of<T: FastStartSpan>(&self, node: &T) -> SourceSpan {
        let s = node.fast_start_span().start();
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

    fn resolve_method_callee(&self, receiver: &Expr, method: &str) -> String {
        if let Some(recv_var) = extract_base_receiver_ident(receiver) {
            if let Some(ty) = self.var_types.get(&recv_var) {
                return format!("{ty}::{method}");
            }
            if recv_var == "self" {
                if let Some(ref ty) = self.impl_ty_name {
                    return format!("{ty}::{method}");
                }
            }
        }
        method.to_string()
    }

    fn resolve_primary_callee(&self, expr: &Expr) -> Option<String> {
        let mut cur = expr;
        loop {
            match cur {
                Expr::Try(et) => cur = &et.expr,
                Expr::Await(ea) => cur = &ea.base,
                Expr::Reference(er) => cur = &er.expr,
                Expr::Paren(ep) => cur = &ep.expr,
                Expr::Call(ec) => {
                    let p = expr_path_string(&ec.func);
                    if matches!(p.as_str(), "Ok" | "Some" | "Box::new" | "Arc::new" | "Mutex::new" | "RwLock::new")
                        && ec.args.len() == 1
                    {
                        if let Some(inner) = self.resolve_primary_callee(&ec.args[0]) {
                            return Some(inner);
                        }
                    }
                    return if p.is_empty() { None } else { Some(p) };
                }
                Expr::MethodCall(emc) => {
                    let m = emc.method.to_string();
                    let is_transparent = is_transparent_combinator(&m, &emc.args);
                    if is_transparent {
                        if let Some(inner) = self.resolve_primary_callee(&emc.receiver) {
                            return Some(inner);
                        }
                    }
                    return Some(self.resolve_method_callee(&emc.receiver, &m));
                }
                _ => return None,
            }
        }
    }

    fn extract_call_and_args_typed(&self, expr: &Expr) -> Option<ExtractedCall> {
        let mut cur = expr;
        loop {
            match cur {
                Expr::Await(ea) => cur = &ea.base,
                Expr::Paren(ep) => cur = &ep.expr,
                Expr::Reference(er) => cur = &er.expr,
                Expr::Call(ec) => {
                    let p = expr_path_string(&ec.func);
                    let args: Vec<String> = ec.args.iter().map(encode_arg_slot).collect();
                    let arg_slots: Vec<Vec<String>> =
                        ec.args.iter().map(collect_expr_idents).collect();
                    return Some((p, args, arg_slots, false));
                }
                Expr::MethodCall(emc) => {
                    let m = emc.method.to_string();
                    if is_transparent_combinator(&m, &emc.args) {
                        if let Some(inner) = self.extract_call_and_args_typed(&emc.receiver) {
                            return Some(inner);
                        }
                    }
                    let mut args = Vec::with_capacity(1 + emc.args.len());
                    args.push(encode_arg_slot(&emc.receiver));
                    args.extend(emc.args.iter().map(encode_arg_slot));
                    let mut arg_slots = Vec::with_capacity(1 + emc.args.len());
                    arg_slots.push(collect_expr_idents(&emc.receiver));
                    arg_slots.extend(emc.args.iter().map(collect_expr_idents));
                    return Some((
                        self.resolve_method_callee(&emc.receiver, &m),
                        args,
                        arg_slots,
                        true,
                    ));
                }
                _ => return None,
            }
        }
    }

    /// Emits `IrStmt::Return` for value-returning expressions while skipping error (`Err`/`None`)
    /// and unit (`()`/`Ok(())`) returns so error payloads never pollute interprocedural sanitizer proofs.
    fn emit_value_return(&mut self, cur: BlockId, expr: &Expr, span: SourceSpan) {
        if expr_is_error_or_unit_return(expr) {
            return;
        }
        let unwrapped = peel_ok_some_newtype(expr);
        let rhs_vars = collect_expr_idents(unwrapped);
        let callee = self.resolve_primary_callee(expr).or_else(|| self.resolve_primary_callee(unwrapped));
        let (san1, note1) = infer_expr_sanitization(expr, self.registry);
        let (san2, note2) = infer_expr_sanitization(unwrapped, self.registry);
        let sanitizes = san1.union(san2);
        let guard_note = note1.or(note2);
        let is_dyn = expr_is_dynamic_format(unwrapped);

        if rhs_vars.is_empty() && callee.is_none() && sanitizes.is_empty() {
            // Pure compile-time literal/constant value return (e.g. `Ok("users")` or `42`)
            self.push_stmt(
                cur,
                IrStmt::Assign {
                    lhs: "__ward_ret".into(),
                    rhs_vars: Vec::new(),
                    callee: None,
                    callee_arg_slots: Vec::new(),
                    is_dynamic_format: false,
                    sanitizes: TaintMask::ALL_INPUT,
                    guard_note: Some("compile-time constant return".into()),
                    span: span.clone(),
                },
            );
            self.push_stmt(
                cur,
                IrStmt::Return {
                    vars: vec!["__ward_ret".into()],
                    span,
                },
            );
            return;
        }

        let callee_arg_slots = extract_primary_callee_arg_slots(expr)
            .or_else(|| extract_primary_callee_arg_slots(unwrapped))
            .unwrap_or_default();
        self.push_stmt(
            cur,
            IrStmt::Assign {
                lhs: "__ward_ret".into(),
                rhs_vars,
                callee,
                callee_arg_slots,
                is_dynamic_format: is_dyn,
                sanitizes,
                guard_note,
                span: span.clone(),
            },
        );
        self.push_stmt(
            cur,
            IrStmt::Return {
                vars: vec!["__ward_ret".into()],
                span,
            },
        );
    }

    /// Binds pattern variables (e.g. `Some(x)`, `Ok(v)`, `Component::Normal(seg)`) from `src_expr`
    /// carrying `src_expr`'s sanitization, callee return summaries and optional extra guard sanitization.
    fn bind_pattern_from_expr(
        &mut self,
        bid: BlockId,
        pat: &Pat,
        src_expr: &Expr,
        extra_sanitizes: TaintMask,
        extra_note: Option<String>,
    ) {
        let vars = collect_pat_idents(pat);
        if vars.is_empty() {
            return;
        }
        // `Err(e)` pattern bindings extract the error variant of a `Result`, NEVER the `Ok`
        // payload or secret arguments passed into the fallible call (prevents `Err(e)` from
        // inheriting `secret = true` or sleep/path/SQL/SSRF taint from `try_write(..., secret)`).
        let pat_txt = compact_pat_snippet(pat);
        if pat_txt.starts_with("Err(") || pat_txt.contains("::Err(") {
            return;
        }
        let rhs_vars = collect_expr_idents(src_expr);
        let callee = self.resolve_primary_callee(src_expr);
        let (expr_san, expr_note) = infer_expr_sanitization(src_expr, self.registry);
        // `if let Some(i) = s.find(...)` / `match s.find(...) { Some(i) => ... }` guarantees
        // `i` is a valid UTF-8 char boundary in `0..=s.len()`, proving `&s[..i]` / `&s[i..]` panic-safe.
        let src_l = compact_expr_snippet(src_expr).to_ascii_lowercase();
        let is_str_find_some = (pat_txt.starts_with("Some(") || pat_txt.contains("::Some("))
            && (src_l.contains(".find(") || src_l.contains(".rfind("));
        let find_san = if is_str_find_some {
            TaintMask::PANIC
        } else {
            TaintMask::EMPTY
        };
        let sanitizes = expr_san.union(extra_sanitizes).union(find_san);
        let guard_note = extra_note.or(expr_note).or_else(|| {
            if is_str_find_some {
                Some("dominating `str::find()` UTF-8 char-boundary proof".into())
            } else {
                None
            }
        });
        if is_str_find_some {
            if let Expr::MethodCall(emc) = peel_parens_refs(src_expr) {
                for rv in collect_expr_idents(&emc.receiver) {
                    self.push_stmt(
                        bid,
                        IrStmt::Guard {
                            fact: GuardFact {
                                target_var: Some(rv),
                                sanitizes: TaintMask::PANIC,
                                establishes_auth: false,
                                establishes_csrf: false,
                                reason: "dominating `str::find()` UTF-8 char-boundary proof".into(),
                            },
                            span: self.span_of(pat),
                        },
                    );
                }
            }
        }
        let span = self.span_of(pat);

        let callee_arg_slots = extract_primary_callee_arg_slots(src_expr).unwrap_or_default();
        // Tuple destructuring inside `Some((a, b))` when source is a known tuple path
        if let Pat::TupleStruct(pts) = pat {
            if pts.elems.len() == 1 {
                if let Pat::Tuple(pt) = &pts.elems[0] {
                    if let Some(src_path) = extract_value_path(src_expr) {
                        for (idx, elem_pat) in pt.elems.iter().enumerate() {
                            for v in collect_pat_idents(elem_pat) {
                                self.push_stmt(
                                    bid,
                                    IrStmt::Assign {
                                        lhs: v,
                                        rhs_vars: vec![format!("{src_path}.{idx}")],
                                        callee: callee.clone(),
                                        callee_arg_slots: Vec::new(),
                                        is_dynamic_format: false,
                                        sanitizes,
                                        guard_note: guard_note.clone(),
                                        span: span.clone(),
                                    },
                                );
                            }
                        }
                        return;
                    }
                }
            }
        }

        for v in vars {
            self.push_stmt(
                bid,
                IrStmt::Assign {
                    lhs: v,
                    rhs_vars: rhs_vars.clone(),
                    callee: callee.clone(),
                    callee_arg_slots: callee_arg_slots.clone(),
                    is_dynamic_format: expr_is_dynamic_format(src_expr),
                    sanitizes,
                    guard_note: guard_note.clone(),
                    span: span.clone(),
                },
            );
        }
    }

    /// Handles field-exact struct/tuple destructuring locals:
    /// - `let (a, b) = (tainted, "safe");`
    /// - `let (a, b) = pair;`
    /// - `let Query { sql: s, safe_table } = req;`
    fn try_lower_destructured_local(
        &mut self,
        mut cur: BlockId,
        pat: &Pat,
        rhs: &Expr,
        span: SourceSpan,
    ) -> Option<BlockId> {
        let inner_pat = match pat {
            Pat::Type(pt) => pt.pat.as_ref(),
            Pat::Reference(pr) => pr.pat.as_ref(),
            other => other,
        };
        let inner_rhs = peel_transparent_wrappers(rhs);
        match inner_pat {
            Pat::Tuple(pt) if !pt.elems.is_empty() => {
                if let Expr::Tuple(et) = inner_rhs {
                    if pt.elems.len() == et.elems.len() {
                        for (p_elem, e_elem) in pt.elems.iter().zip(et.elems.iter()) {
                            let lhs = collect_pat_idents(p_elem);
                            cur = self.lower_assignment(cur, &lhs, e_elem, span.clone());
                        }
                        return Some(cur);
                    }
                }
                if let Some(base_path) = extract_value_path(inner_rhs) {
                    cur = self.lower_expr(cur, rhs);
                    for (idx, p_elem) in pt.elems.iter().enumerate() {
                        for v in collect_pat_idents(p_elem) {
                            self.push_stmt(
                                cur,
                                IrStmt::Assign {
                                    lhs: v,
                                    rhs_vars: vec![format!("{base_path}.{idx}")],
                                    callee: None,
                                    callee_arg_slots: Vec::new(),
                                    is_dynamic_format: false,
                                    sanitizes: TaintMask::EMPTY,
                                    guard_note: None,
                                    span: span.clone(),
                                },
                            );
                        }
                    }
                    return Some(cur);
                }
                None
            }
            Pat::Struct(ps) if !ps.fields.is_empty() => {
                if let Expr::Struct(es) = inner_rhs {
                    cur = self.lower_expr(cur, rhs);
                    for fp in &ps.fields {
                        let fname = member_to_string(&fp.member);
                        let lhs = collect_pat_idents(&fp.pat);
                        if let Some(fv) = es
                            .fields
                            .iter()
                            .find(|f| member_to_string(&f.member) == fname)
                        {
                            let f_vars = collect_expr_idents(&fv.expr);
                            let (f_san, f_note) = infer_expr_sanitization(&fv.expr, self.registry);
                            let f_callee = self.resolve_primary_callee(&fv.expr);
                            for v in lhs {
                                self.push_stmt(
                                    cur,
                                    IrStmt::Assign {
                                        lhs: v,
                                        rhs_vars: f_vars.clone(),
                                        callee: f_callee.clone(),
                                        callee_arg_slots: extract_primary_callee_arg_slots(&fv.expr)
                                            .unwrap_or_default(),
                                        is_dynamic_format: expr_is_dynamic_format(&fv.expr),
                                        sanitizes: f_san,
                                        guard_note: f_note.clone(),
                                        span: span.clone(),
                                    },
                                );
                            }
                        }
                    }
                    return Some(cur);
                }
                if let Some(base_path) = extract_value_path(inner_rhs) {
                    cur = self.lower_expr(cur, rhs);
                    for fp in &ps.fields {
                        let fname = member_to_string(&fp.member);
                        for v in collect_pat_idents(&fp.pat) {
                            self.push_stmt(
                                cur,
                                IrStmt::Assign {
                                    lhs: v,
                                    rhs_vars: vec![format!("{base_path}.{fname}")],
                                    callee: None,
                                    callee_arg_slots: Vec::new(),
                                    is_dynamic_format: false,
                                    sanitizes: TaintMask::EMPTY,
                                    guard_note: None,
                                    span: span.clone(),
                                },
                            );
                        }
                    }
                    return Some(cur);
                }
                None
            }
            _ => None,
        }
    }

    fn lower_fn_body(&mut self, cur: BlockId, block: &Block) -> BlockId {
        self.lower_block_inner(cur, block, true)
    }

    fn lower_block(&mut self, cur: BlockId, block: &Block) -> BlockId {
        self.lower_block_inner(cur, block, false)
    }

    fn lower_block_inner(&mut self, cur: BlockId, block: &Block, is_fn_tail: bool) -> BlockId {
        if self.blocks[cur].terminates || self.depth >= MAX_AST_DEPTH {
            return cur;
        }
        self.depth += 1;
        let out = self.lower_block_inner_body(cur, block, is_fn_tail);
        self.depth -= 1;
        out
    }

    fn lower_block_inner_body(
        &mut self,
        mut cur: BlockId,
        block: &Block,
        is_fn_tail: bool,
    ) -> BlockId {
        let saved_guard = self.active_std_mutex_guard.clone();
        let saved_rw_guard = self.active_std_rwlock_guard.clone();
        let saved_rw_readers = self.active_rwlock_readers.clone();
        let saved_mut_derefs = self.active_mut_deref_ptrs.clone();
        let saved_refcell_guard = self.active_refcell_guard.clone();
        let len = block.stmts.len();
        for (idx, stmt) in block.stmts.iter().enumerate() {
            if self.blocks[cur].terminates {
                break;
            }
            let is_last = idx + 1 == len;
            match stmt {
                Stmt::Local(local) => {
                    let prev_wasm = self.in_wasm_cfg;
                    if has_wasm_cfg_attr(&local.attrs) {
                        self.in_wasm_cfg = true;
                    }
                    let prev_dev_cfg = self.in_dev_cfg_guard;
                    if has_debug_assertions_cfg_attr(&local.attrs) {
                        self.in_dev_cfg_guard = true;
                        self.saw_dev_mode_guard = true;
                    }
                    let lhs_vars = collect_pat_idents(&local.pat);
                    if !self.is_test && lhs_vars.len() == 1 {
                        if let Pat::Type(pt) = &local.pat {
                            let ty_s = type_to_compact_string(&pt.ty);
                            if !self.is_non_fin_float_ctx
                                && is_float_type_str(&ty_s)
                                && (is_unambiguous_money_ident(&lhs_vars[0])
                                    || (self.is_financial_fn
                                        && is_contextual_money_ident(&lhs_vars[0])))
                            {
                                self.float_money_vars.insert(lhs_vars[0].clone());
                            }
                            if self.is_financial_fn
                                && is_integer_type_str(&ty_s)
                                && is_financial_arith_ident(&lhs_vars[0])
                            {
                                self.financial_int_vars.insert(lhs_vars[0].clone());
                            }
                        }
                    }
                    if let Some(ref init) = local.init {
                        // Detect `let _ = libc::setuid(...)` discarding privilege-drop status (`WARD-SETUID-198`)
                        if !self.is_test
                            && matches!(local.pat, Pat::Wild(_))
                            && expr_is_setuid_call(&init.expr)
                        {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::SetUidRootOrDropFail,
                                    detail: format!(
                                        "Privilege-drop call `{}` return value discarded with `let _ =`.",
                                        compact_expr_snippet(&init.expr)
                                    ),
                                    witness: "If privilege drop fails, process continues executing as root.".into(),
                                    span: self.span_of(local),
                                },
                            );
                        }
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
                        // Detect `let _ = audit_tx.try_send(...)` silently dropping security/audit events (`WARD-AUDITDROP-312`)
                        if !self.is_test
                            && matches!(local.pat, Pat::Wild(_))
                            && expr_is_audit_channel_send(&init.expr)
                        {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::SecurityAuditChannelSilentDrop,
                                    detail: format!(
                                        "Security/audit event send `{}` result discarded via `let _ =`.",
                                        compact_expr_snippet(&init.expr)
                                    ),
                                    witness: "Channel backpressure silently drops security audit events without alerting or failing closed.".into(),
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
                        let local_span = self.span_of(local);
                        if let Some(next_cur) = self.try_lower_destructured_local(
                            cur,
                            &local.pat,
                            &init.expr,
                            local_span.clone(),
                        ) {
                            cur = next_cur;
                        } else {
                            cur = self.lower_assignment_with_pat(
                                cur,
                                &lhs_vars,
                                &init.expr,
                                local_span.clone(),
                                Some(&local.pat),
                            );
                            // Type-annotated strict `.parse()` (`let id: u64 = q.id.parse()?;`, `let u: Uuid = q.id.parse()?;`)
                            if lhs_vars.len() == 1 {
                                if let Some((pmask, preason)) =
                                    infer_typed_parse_sanitization(&local.pat, &init.expr)
                                {
                                    self.push_stmt(
                                        cur,
                                        IrStmt::Guard {
                                            fact: GuardFact {
                                                target_var: Some(lhs_vars[0].clone()),
                                                sanitizes: pmask,
                                                establishes_auth: false,
                                                establishes_csrf: false,
                                                reason: preason,
                                            },
                                            span: local_span,
                                        },
                                    );
                                }
                            }
                        }
                    }
                    self.in_wasm_cfg = prev_wasm;
                    self.in_dev_cfg_guard = prev_dev_cfg;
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
                    if !self.is_test && semi.is_some() && expr_is_setuid_call(expr) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::SetUidRootOrDropFail,
                                detail: format!(
                                    "Privilege-drop call `{}` return value is ignored.",
                                    compact_expr_snippet(expr)
                                ),
                                witness: "Unchecked `setuid`/`setgid` failure leaves process running with elevated privileges.".into(),
                                span: self.span_of(expr),
                            },
                        );
                    }
                    cur = self.lower_expr(cur, expr);
                    if is_fn_tail && is_last && semi.is_none() {
                        if !self.is_test && self.returns_raw_ptr {
                            if let Some(dangling) = expr_returns_dangling_local_ptr(expr, &self.local_stack_vars) {
                                self.push_stmt(
                                    cur,
                                    IrStmt::ConfigFinding {
                                        rule: RuleId::DanglingLocalPtrReturn,
                                        detail: format!(
                                            "Function `{}` returns raw pointer to stack-allocated local `{dangling}`.",
                                            self.fn_name
                                        ),
                                        witness: format!(
                                            "Stack frame for `{dangling}` is freed on return; caller dereferences dangling pointer (UB)."
                                        ),
                                        span: self.span_of(expr),
                                    },
                                );
                            }
                        }
                        if !self.is_test && !self.pinned_local_vars.is_empty() {
                            if let Some(id) = expr_single_ident(expr) {
                                if self.pinned_local_vars.contains(&id) {
                                    self.push_stmt(
                                        cur,
                                        IrStmt::ConfigFinding {
                                            rule: RuleId::PinNewUncheckedStackMoveUb,
                                            detail: format!(
                                                "Unshadowed stack variable `{id}` previously passed to `Pin::new_unchecked(&mut {id})` is moved on return."
                                            ),
                                            witness: "Moving a stack-pinned value violates Rust's Pin drop guarantee (instant UB).".into(),
                                            span: self.span_of(expr),
                                        },
                                    );
                                }
                            }
                        }
                        let ret_span = self.span_of(expr);
                        for v in collect_expr_idents(expr) {
                            self.manually_drop_consumed.insert(v);
                        }
                        self.emit_value_return(cur, expr, ret_span);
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
        self.active_mut_deref_ptrs = saved_mut_derefs;
        self.active_refcell_guard = saved_refcell_guard;
        cur
    }

    fn lower_assignment(
        &mut self,
        cur: BlockId,
        lhs_vars: &[String],
        rhs: &Expr,
        span: SourceSpan,
    ) -> BlockId {
        self.lower_assignment_with_pat(cur, lhs_vars, rhs, span, None)
    }

    fn lower_assignment_with_pat(
        &mut self,
        mut cur: BlockId,
        lhs_vars: &[String],
        rhs: &Expr,
        span: SourceSpan,
        local_pat: Option<&Pat>,
    ) -> BlockId {
        let pat_ty_hint_owned = local_pat.and_then(|p| match p {
            Pat::Type(pt) => Some(type_to_compact_string(&pt.ty)),
            _ => None,
        });
        let pat_ty_hint = pat_ty_hint_owned.as_deref();
        let non_secret_struct_bindings = local_pat
            .map(collect_non_secret_struct_field_bindings)
            .unwrap_or_default();
        // Check for hardcoded secrets & DB URI passwords in local `let secret = "..."`
        if !self.is_test && lhs_vars.len() == 1 {
            if let Expr::Lit(ExprLit {
                lit: Lit::Str(ls), ..
            }) = rhs
            {
                let val = ls.value();
                if let Some(agent_provider) = detect_agent_platform_key_literal(&val) {
                    let preview = safe_ascii_prefix(&val, 10);
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::HardcodedAgentPlatformKey,
                            detail: format!("Hardcoded {agent_provider} credential literal in `{}`.", lhs_vars[0]),
                            witness: format!("{} = \"{preview}...\"", lhs_vars[0]),
                            span: self.span_of(ls),
                        },
                    );
                }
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

        let rhs_snippet = compact_expr_snippet(rhs);
        let rhs_snippet_l = rhs_snippet.to_ascii_lowercase();

        // Detect `let ptr = CString::new(...).unwrap().as_ptr();` immediate use-after-free (`WARD-CSTRUAF-038` / CWE-416)
        // Note: Passing `CString::new(s)?.as_ptr()` directly as an FFI call argument is sound because Rust keeps
        // the temporary alive until the end of the enclosing statement; UAF occurs when bound to a variable!
        if !self.is_test
            && lhs_vars.len() == 1
            && rhs_snippet.contains("CString::new(")
            && rhs_snippet.ends_with(".as_ptr()")
        {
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

        let mut saw_decode_header = false;
        let mut saw_post_mcp_args_taint = false;
        let mut saw_post_u64_wire_taint = false;
        // Track Host header, X-Forwarded-For, Cookie/Bearer headers, MaybeUninit, and narrowing casts
        if !self.is_test && lhs_vars.len() == 1 {
            let lhs = &lhs_vars[0];
            let rhs_l = &rhs_snippet_l;
            let rhs_idents = collect_expr_idents(rhs);
            saw_decode_header = rhs_l.contains("decode_header(");
            if rhs_l.contains("headers.get(\"host\")") || rhs_l.contains("headers.get(host)") {
                self.host_header_vars.insert(lhs.clone());
            }
            if rhs_l.contains("x-forwarded-host") || rhs_l.contains("x-forwarded-server") {
                self.forwarded_host_vars.insert(lhs.clone());
            }
            let is_direct_auth_hdr = (rhs_l.contains("headers.get(\"authorization\")")
                || rhs_l.contains("headers.get(authorization)")
                || rhs_l.contains("headers.get(header::authorization)")
                || rhs_l.contains("headers.get(http::header::authorization)"))
                && !rhs_l.contains(".is_some()")
                && !rhs_l.contains(".is_none()");
            let is_derived_auth_hdr = rhs_idents
                .iter()
                .any(|v| self.inbound_auth_token_vars.contains(v))
                && (rhs_l.contains("to_str(")
                    || rhs_l.contains("strip_prefix(")
                    || rhs_l.contains("trim(")
                    || rhs_l.contains("to_string("));
            if is_direct_auth_hdr || is_derived_auth_hdr {
                self.inbound_auth_token_vars.insert(lhs.clone());
            }
            // Track MCP JSON-RPC `tools/call` arguments extraction (`params["arguments"]` / `req.arguments` / `params.get("arguments")`)
            if (self.is_mcp_jsonrpc_ctx || self.is_mcp_jsonrpc_handler)
                && (rhs_l.contains("\"arguments\"") || rhs_l.ends_with(".arguments") || rhs_l.contains(".arguments."))
            {
                self.is_mcp_jsonrpc_handler = true;
                self.mcp_jsonrpc_vars.insert(lhs.clone());
                saw_post_mcp_args_taint = true;
            } else if rhs_idents
                .iter()
                .any(|v| self.mcp_jsonrpc_vars.contains(v))
            {
                self.mcp_jsonrpc_vars.insert(lhs.clone());
            }
            // Track predictable `env::temp_dir().join(...)` paths (`WARD-TMPTOCTOU-301`)
            if (rhs_l.contains("temp_dir().join(") || rhs_l.contains("env::temp_dir().join("))
                && !rhs_l.contains("uuid")
                && !rhs_l.contains("osrng")
                && !rhs_l.contains("rand")
                && !rhs_l.contains("nanoid")
                && !rhs_l.contains("ulid")
                && !rhs_l.contains("process::id()")
            {
                self.predictable_temp_path_vars.insert(lhs.clone());
            }
            // Track C `libc::malloc`/`calloc`/`realloc`/`strdup` pointers (`WARD-ALLOCMISMATCH-320`)
            if expr_is_c_allocator_call(rhs) {
                self.c_malloc_ptrs.insert(lhs.clone());
            } else if !rhs_idents
                .iter()
                .any(|v| self.c_malloc_ptrs.contains(v))
            {
                self.c_malloc_ptrs.remove(lhs);
            }
            // Track nullable C string return values (`libc::getenv` / `dlerror` / `strerror`) (`WARD-CSTRPTR-304`)
            if expr_is_nullable_c_str_call(rhs) {
                self.nullable_c_str_ptrs.insert(lhs.clone());
            } else {
                self.nullable_c_str_ptrs.remove(lhs);
            }
            // Track 64-bit wire/file length bindings and narrowing `u64 as usize` / `as u32` casts (`WARD-LENCAST-303`)
            if pat_ty_hint.is_some_and(|t| matches!(t, "u64" | "i64" | "u128" | "i128"))
                || rhs_l.contains(".content_length()")
                || rhs_l.contains("u64::from_be_bytes(")
                || rhs_l.contains("u64::from_le_bytes(")
                || rhs_l.contains("i64::from_be_bytes(")
                || rhs_l.contains("read_u64(")
                || rhs_l.contains("read_u64_le(")
                || rhs_l.contains(" metadata().len()")
                || rhs_l.ends_with(".metadata()?.len()")
            {
                self.u64_len_vars.insert(lhs.clone());
                if rhs_l.contains(".content_length()")
                    || rhs_l.contains("from_be_bytes(")
                    || rhs_l.contains("from_le_bytes(")
                    || rhs_l.contains("read_u64")
                {
                    saw_post_u64_wire_taint = true;
                }
            }
            if let Some(src_u64) = extract_u64_narrowing_cast_source(rhs, &self.u64_len_vars) {
                if !rhs_l.contains(".min(") && !rhs_l.contains(".clamp(") {
                    self.u64_truncated_vars.insert(lhs.clone(), src_u64);
                }
            } else {
                self.u64_truncated_vars.remove(lhs);
            }
            // Track manual JWT `token.split('.').nth(1)` / `[1]` + base64 decode without signature check (`WARD-JWTCLAIMS-299`)
            let is_jwt_split = (rhs_l.contains(".split('.')") || rhs_l.contains(".split(\".\")"))
                && (rhs_l.contains("token") || rhs_l.contains("jwt") || rhs_l.contains("bearer"));
            let is_jwt_part1 = collect_expr_idents(rhs)
                .iter()
                .any(|v| self.jwt_split_part_vars.contains(v))
                && (rhs_l.contains(".nth(1)") || rhs_l.contains("[1]") || rhs_l.contains(".get(1)"));
            if is_jwt_split || is_jwt_part1 {
                self.jwt_split_part_vars.insert(lhs.clone());
            }
            if rhs_l.contains("decode(")
                && (rhs_l.contains("base64") || rhs_l.contains("url_safe") || rhs_l.contains("b64"))
                && (collect_expr_idents(rhs)
                    .iter()
                    .any(|v| self.jwt_split_part_vars.contains(v))
                    || ((rhs_l.contains(".split('.')") || rhs_l.contains(".split(\".\")"))
                        && (rhs_l.contains(".nth(1)") || rhs_l.contains("[1]"))))
            {
                self.jwt_b64_decoded_vars.insert(lhs.clone());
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
                if expr_is_uninit_slice_or_prim_array(rhs) {
                    self.uninit_slice_vars.insert(lhs.clone());
                } else {
                    self.uninit_vars.insert(lhs.clone());
                }
            } else if rhs_l.contains("maybeuninit::uninit_array")
                || rhs_l.contains("new_uninit_slice(")
                || rhs_l.contains("spare_capacity_mut(")
            {
                self.uninit_slice_vars.insert(lhs.clone());
                self.uninit_vars.remove(lhs);
            } else {
                self.uninit_vars.remove(lhs);
                self.uninit_slice_vars.remove(lhs);
            }
            if rhs_l.contains("ammonia::clean")
                || rhs_l.contains("sanitize_html")
                || rhs_l.contains("html_escape::")
            {
                self.saw_html_sanitizer = true;
            }
            if !self.is_framework_plumbing {
                if let Some(pin_target) = extract_pin_new_unchecked_target(rhs) {
                    if pin_target == *lhs {
                        // Proper stack pinning via shadowing (`let x = unsafe { Pin::new_unchecked(&mut x) };`)
                        self.pinned_local_vars.remove(&pin_target);
                    } else if self.all_local_vars.contains(&pin_target) {
                        self.pinned_local_vars.insert(pin_target);
                    }
                }
            }
            self.all_local_vars.insert(lhs.clone());
            // Track borrowed `.as_ptr()` / literal / foreign `libc::malloc`/`strdup` pointers for `WARD-CSTRRAW-232`
            if !rhs_l.contains("into_raw(")
                && (rhs_l.contains(".as_ptr()")
                    || rhs_l.contains("libc::malloc(")
                    || rhs_l.contains("libc::calloc(")
                    || rhs_l.contains("libc::strdup(")
                    || rhs_l.contains("libc::strndup("))
            {
                self.borrowed_or_foreign_c_ptrs.insert(lhs.clone());
            } else {
                self.borrowed_or_foreign_c_ptrs.remove(lhs);
            }
            // Track CString/CStr local bindings (handles `let query = CString::new(query)?;` shadowing `&str` params)
            if rhs_l.contains("cstring::")
                || rhs_l.contains("cstr::")
                || rhs_l.contains(".as_c_str()")
                || rhs_l.contains(".into_raw()")
            {
                self.cstr_vars.insert(lhs.clone());
                self.str_param_vars.remove(lhs);
            } else {
                self.cstr_vars.remove(lhs);
            }
            // Track `str::split` / `splitn(k >= 1)` iterators whose first `.next().unwrap()` is infallible
            if expr_is_nonempty_split_iter(rhs) {
                self.nonempty_split_iter_vars.insert(lhs.clone());
            } else {
                self.nonempty_split_iter_vars.remove(lhs);
            }
            // Track internal `Option` state variables initialized/updated solely via `None`/`Some(...)`
            if expr_is_option_some_or_none_constructor(rhs) {
                self.option_some_wrapped_vars.insert(lhs.clone());
            } else {
                self.option_some_wrapped_vars.remove(lhs);
            }
            // Track locals directly projected via `Pin::get_unchecked_mut()` (`WARD-PINMOVE-183`)
            if rhs_l.contains(".get_unchecked_mut()") {
                self.pinned_unchecked_vars.insert(lhs.clone());
            } else {
                self.pinned_unchecked_vars.remove(lhs);
            }
            // Phase 7 trackers (WARD-242..WARD-281)
            if !self.is_non_fin_float_ctx
                && (is_unambiguous_money_ident(lhs)
                    || (self.is_financial_fn && is_contextual_money_ident(lhs)))
                && expr_is_float_expr(rhs, &self.float_money_vars)
            {
                self.float_money_vars.insert(lhs.clone());
            }
            if is_non_crypto_rng_init_lower(rhs_l) {
                self.non_crypto_rng_vars.insert(lhs.clone());
            } else {
                self.non_crypto_rng_vars.remove(lhs);
            }
            // Track `rand::thread_rng().gen()` assigned to cryptographic key/nonce/salt/token (`WARD-KEYGENRNG-243`)
            if (rhs_l.contains("thread_rng()")
                || rhs_l.contains("rand::rng()")
                || rhs_l.contains("smallrng::")
                || rhs_l.contains("fastrand::")
                || rhs_idents
                    .iter()
                    .any(|v| self.non_crypto_rng_vars.contains(v)))
                && (rhs_l.contains(".gen::<") || rhs_l.contains(".gen()") || rhs_l.contains(".random::<") || rhs_l.contains(".random()"))
                && is_keygen_secret_ident(lhs)
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::NonCryptoRngForKeygen,
                        detail: format!(
                            "Non-CSPRNG/user-space RNG generates cryptographic secret `{lhs}` via `{rhs_snippet}`."
                        ),
                        witness: format!(
                            "Predictable RNG output weakens cryptographic key/nonce/salt `{lhs}`."
                        ),
                        span: span.clone(),
                    },
                );
            }
            // Track borrowed/shared raw pointers (`&x as *mut _`, `Arc::as_ptr`, `Rc::as_ptr`) for `WARD-FROMRAWDF-272`
            // Note: Do NOT track generic `NonNull::as_ptr()` (`ptr.as_ptr()`, `self.boxed.as_ptr()`) because
            // `Box::from_raw(nonnull.as_ptr())` is the standard idiomatic reclamation pattern in `tokio`/`wasmtime`.
            if !rhs_l.contains("into_raw(")
                && (rhs_l.contains("arc::as_ptr(")
                    || rhs_l.contains("rc::as_ptr(")
                    || rhs_l.contains("box::as_ref(")
                    || expr_is_ref_cast_to_raw_ptr(rhs))
            {
                self.borrowed_raw_ptrs.insert(lhs.clone());
            } else if rhs_l.contains("into_raw(") {
                self.borrowed_raw_ptrs.remove(lhs);
            }
            // Track raw untrusted network/file byte buffers (`WARD-UTF8UNCHECKED-273`)
            if rhs_l.contains("fs::read(")
                || rhs_l.contains("std::fs::read(")
                || rhs_l.contains("tokio::fs::read(")
                || rhs_l.contains(".bytes().await")
                || rhs_l.contains(".to_bytes(")
                || rhs_l.contains(".read_to_end(")
                || rhs_l.contains("cstr.to_bytes(")
            {
                self.raw_untrusted_byte_vars.insert(lhs.clone());
            }
            // Track raw pointer base buffer origins for `copy_nonoverlapping` overlap UB (`WARD-COPYOVERLAP-275`)
            if let Some(base) = extract_ptr_buffer_origin(rhs, &self.ptr_base_origin) {
                self.ptr_base_origin.insert(lhs.clone(), base);
            } else {
                self.ptr_base_origin.remove(lhs);
            }
            // Track lock guards for `mem::forget(guard)` deadlock detection (`WARD-FORGETGUARD-276`)
            if expr_returns_any_lock_guard_lower(rhs_l) {
                self.lock_guard_vars.insert(lhs.clone());
            } else {
                self.lock_guard_vars.remove(lhs);
            }
            // Track `RefCell` borrow guards held across `.await` (`WARD-REFCELLAWAIT-277`)
            if self.is_async && lhs != "_" && expr_returns_refcell_guard(rhs) {
                self.active_refcell_guard = Some(lhs.clone());
            }
            // Track eBPF map lookup raw pointer variables (`WARD-EBPFMAPDEREF-258`)
            if is_ebpf_map_lookup_lower(rhs_l) {
                self.ebpf_map_lookup_vars.insert(lhs.clone());
            } else {
                self.ebpf_map_lookup_vars.remove(lhs);
            }
            // Track `ManuallyDrop::new(...)` local variables (`WARD-MANDROP-271`)
            if rhs_l.contains("manuallydrop::new(") {
                self.manually_drop_vars.insert(lhs.clone(), span.clone());
            }
            // Track Tonic service variables created without `.max_decoding_message_size(...)` (`WARD-TONICMAXSIZE-262`)
            if let Some(svc_ty) = extract_tonic_unbounded_service_name_lower(rhs, rhs_l) {
                self.tonic_unbounded_service_vars.insert(lhs.clone(), svc_ty);
            } else if rhs_l.contains("max_decoding_message_size(") {
                self.tonic_unbounded_service_vars.remove(lhs);
            }
            // Track insecure HTTP clients passed to AWS SDK (`WARD-AWSTLS-267`)
            if rhs_l.contains("danger_accept_invalid_certs(true)")
                || rhs_l.contains("nocertificateverification")
                || rhs_l.contains("tls_disabled")
                || rhs_l.contains("http_only")
            {
                self.insecure_http_client_vars.insert(lhs.clone());
            }
            // Track unscoped AI agent memory bindings (`WARD-AGENTMEMLEAK-281`)
            if is_unscoped_agent_memory_type("", rhs_l) {
                self.agent_memory_vars.insert(lhs.clone());
            }
            let lhs_l = lhs.to_ascii_lowercase();
            if lhs_l.contains("tenant")
                || lhs_l.contains("session_id")
                || lhs_l.contains("user_id")
                || lhs_l.contains("org_id")
                || lhs_l.contains("workspace_id")
                || lhs_l.contains("conversation_id")
            {
                self.saw_agent_tenant_scope = true;
            }
            self.reclaimed_ptrs.remove(lhs);
            if expr_is_narrowing_cast(rhs) && !rhs_l.contains("clamp") && !rhs_l.contains(".min(") {
                self.narrowed_vars.insert(lhs.clone());
            } else {
                self.narrowed_vars.remove(lhs);
            }
            // Track typed HTTP client locals (`let c = reqwest::Client::builder()...build()`)
            if rhs_l.contains("reqwest::client")
                || rhs_l.contains("ureq::agent")
                || rhs_l.contains("awc::client")
                || rhs_l.contains("hyper::client")
                || rhs_l.contains("cyper::client")
            {
                self.http_client_vars.insert(lhs.clone());
            } else {
                self.http_client_vars.remove(lhs);
            }
            // Track stack-owned locals for dangling pointer return detection (`WARD-DANGLINGPTR-174`)
            if self.returns_raw_ptr && expr_allocates_stack_local(rhs) {
                self.local_stack_vars.insert(lhs.clone());
            } else {
                self.local_stack_vars.remove(lhs);
            }
            // Track zero-sized `Layout` bindings (`WARD-ALLOCZERO-180`)
            if expr_is_zero_size_layout(rhs) {
                self.zero_size_layouts.insert(lhs.clone());
            } else {
                self.zero_size_layouts.remove(lhs);
            }
            // Track `AtomicPtr::load(Ordering::Relaxed)` bindings (`WARD-ATOMICPTR-184`)
            if rhs_l.contains(".load(") && rhs_l.contains("ordering::relaxed") {
                self.relaxed_atomic_ptrs.insert(lhs.clone());
            } else {
                self.relaxed_atomic_ptrs.remove(lhs);
            }
            // Detect duplicate `&mut *raw_ptr` / `&mut *cell.get()` aliasing in same block (`WARD-MUTALIAS-175`).
            // Shadowing the exact same binding name (`let inner = &mut *p; ...; let inner = &mut *p;`)
            // ends the prior reference's NLL lifetime rather than creating two simultaneous live `&mut` aliases.
            if self.in_unsafe || matches!(rhs, Expr::Unsafe(_)) {
                if let Some(deref_key) = expr_mut_deref_target(rhs) {
                    match self.active_mut_deref_ptrs.get(&deref_key) {
                        Some(prev_var) if prev_var != lhs => {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::UnsafeCellAliasingMut,
                                    detail: format!(
                                        "Second live `&mut *{deref_key}` created in same block while another `&mut` to `{deref_key}` is active."
                                    ),
                                    witness: "Simultaneous aliasing `&mut` references violate Rust's uniqueness invariant (instant UB).".into(),
                                    span: span.clone(),
                                },
                            );
                        }
                        _ => {
                            self.active_mut_deref_ptrs.insert(deref_key, lhs.clone());
                        }
                    }
                }
            }
        }

        // Track local `let re = Regex::new(r"...")` patterns and local struct receiver type hints
        if lhs_vars.len() == 1 {
            let lhs = &lhs_vars[0];
            if let Some(pat) = extract_regex_literal_from_expr(rhs) {
                self.local_regex_patterns.insert(lhs.clone(), pat);
            }
            if let Some(ty_name) = infer_expr_struct_type(rhs, &self.var_types) {
                self.var_types.insert(lhs.clone(), ty_name);
            }
            // Track `let mut buf = Vec::with_capacity(cap_var)` so subsequent `unsafe { buf.set_len(cap_var) }`
            // proves `cap_var <= buf.capacity()` (without invalidating reassignment of `cap_var` or `buf`).
            self.vec_capacity_vars.remove(lhs);
            self.vec_capacity_vars.retain(|_, cap| cap != lhs);
            if let Some(cap_var) = extract_vec_with_capacity_var(rhs) {
                self.vec_capacity_vars.insert(lhs.clone(), cap_var);
            }
        }

        // First lower subexpressions inside RHS so sinks/branches/routers are recorded
        cur = self.lower_expr(cur, rhs);

        // Element-wise tuple destructuring (`let (a, b, c) = (e1, e2, e3)` or block ending in tuple):
        // keeps each binding isolated so a secret or tainted element in slot i never smears into slot j.
        if lhs_vars.len() > 1 {
            if let Some(Expr::Tuple(et)) = peel_block_tail_expr(rhs) {
                if et.elems.len() == lhs_vars.len() {
                    for (lhs, elem) in lhs_vars.iter().zip(et.elems.iter()) {
                        let e_vars = collect_expr_idents(elem);
                        let e_dyn = expr_is_dynamic_format(elem);
                        let e_callee = self.resolve_primary_callee(elem);
                        let (e_san, mut e_note) = infer_expr_sanitization(elem, self.registry);
                        if e_note.is_none() && expr_uses_ct_eq(elem) {
                            e_note = Some("constant-time comparison via subtle::ConstantTimeEq".into());
                        } else if e_note.is_none()
                            && (expr_is_non_secret_field(elem) || is_non_secret_binding_name(lhs))
                        {
                            e_note = Some("non-secret metadata".into());
                        }
                        if is_secret_var_name(lhs)
                            && !expr_is_binary_magic_header(elem)
                            && !expr_is_non_crypto_signature_expr(elem)
                            && !pat_ty_hint.is_some_and(|t| is_non_crypto_signature_param(lhs, t))
                        {
                            self.push_stmt(
                                cur,
                                IrStmt::SecretSource {
                                    var: lhs.clone(),
                                    label: format!("secret binding `{lhs}`"),
                                    span: span.clone(),
                                },
                            );
                        }
                        self.push_stmt(
                            cur,
                            IrStmt::Assign {
                                lhs: lhs.clone(),
                                rhs_vars: e_vars,
                                callee: e_callee,
                                callee_arg_slots: extract_primary_callee_arg_slots(elem)
                                    .unwrap_or_default(),
                                is_dynamic_format: e_dyn,
                                sanitizes: e_san,
                                guard_note: e_note,
                                span: self.span_of(elem),
                            },
                        );
                    }
                    return cur;
                }
            }
        }

        // Field-sensitive struct literal lowering (`let req = Query { sql: user_input, safe: "users", ..rest }`)
        if lhs_vars.len() == 1 {
            let lhs = &lhs_vars[0];
            let inner_rhs = peel_transparent_wrappers(rhs);
            if let Expr::Struct(es) = inner_rhs {
                let rest_vars = es
                    .rest
                    .as_ref()
                    .map(|r| collect_expr_idents(r))
                    .unwrap_or_default();
                self.push_stmt(
                    cur,
                    IrStmt::Assign {
                        lhs: lhs.clone(),
                        rhs_vars: rest_vars,
                        callee: None,
                        callee_arg_slots: Vec::new(),
                        is_dynamic_format: false,
                        sanitizes: TaintMask::EMPTY,
                        guard_note: None,
                        span: span.clone(),
                    },
                );
                for f in &es.fields {
                    let fname = member_to_string(&f.member);
                    let f_vars = collect_expr_idents(&f.expr);
                    let f_dyn = expr_is_dynamic_format(&f.expr);
                    let f_callee = expr_primary_callee(&f.expr);
                    let (f_san, f_note) = infer_expr_sanitization(&f.expr, self.registry);
                    self.push_stmt(
                        cur,
                        IrStmt::Assign {
                            lhs: format!("{lhs}.{fname}"),
                            rhs_vars: f_vars,
                            callee: f_callee,
                            callee_arg_slots: extract_primary_callee_arg_slots(&f.expr)
                                .unwrap_or_default(),
                            is_dynamic_format: f_dyn,
                            sanitizes: f_san,
                            guard_note: f_note,
                            span: self.span_of(f),
                        },
                    );
                }
                return cur;
            }
            // Tuple literal lowering (`let pair = (user_input, "safe")`)
            if let Expr::Tuple(et) = inner_rhs {
                if !et.elems.is_empty() {
                    self.push_stmt(
                        cur,
                        IrStmt::Assign {
                            lhs: lhs.clone(),
                            rhs_vars: Vec::new(),
                            callee: None,
                            callee_arg_slots: Vec::new(),
                            is_dynamic_format: false,
                            sanitizes: TaintMask::EMPTY,
                            guard_note: None,
                            span: span.clone(),
                        },
                    );
                    for (idx, elem) in et.elems.iter().enumerate() {
                        let e_vars = collect_expr_idents(elem);
                        let e_dyn = expr_is_dynamic_format(elem);
                        let e_callee = expr_primary_callee(elem);
                        let (e_san, e_note) = infer_expr_sanitization(elem, self.registry);
                        self.push_stmt(
                            cur,
                            IrStmt::Assign {
                                lhs: format!("{lhs}.{idx}"),
                                rhs_vars: e_vars,
                                callee: e_callee,
                                callee_arg_slots: extract_primary_callee_arg_slots(elem)
                                    .unwrap_or_default(),
                                is_dynamic_format: e_dyn,
                                sanitizes: e_san,
                                guard_note: e_note,
                                span: self.span_of(elem),
                            },
                        );
                    }
                    return cur;
                }
            }
        }

        let mut rhs_vars = collect_expr_idents(rhs);
        let is_dyn = expr_is_dynamic_format(rhs);
        let callee = self.resolve_primary_callee(rhs);
        let callee_arg_slots = extract_primary_callee_arg_slots(rhs).unwrap_or_default();
        let (mut sanitizes, mut guard_note) =
            infer_expr_sanitization_with_lower(rhs, Some(&rhs_snippet_l), self.registry);
        // On `http::Request::Builder` (`builder = builder.header(k, v)` or `let req = builder.body(b)`),
        // attaching headers or a request body cannot alter the destination URL/host (SSRF); only `.uri(...)` can.
        if let Some(recv_only_vars) = extract_http_builder_header_or_body_receiver(rhs) {
            rhs_vars = recv_only_vars;
            sanitizes = sanitizes.difference(TaintMask::HEADER);
        }
        if guard_note.is_none() && expr_uses_ct_eq_lower(&rhs_snippet_l) {
            guard_note = Some("constant-time comparison via subtle::ConstantTimeEq".into());
        } else if guard_note.is_none() && expr_is_non_secret_field(rhs) {
            guard_note = Some("non-secret metadata".into());
        }

        for lhs in lhs_vars {
            if is_secret_var_name(lhs)
                && !expr_is_binary_magic_header(rhs)
                && !expr_is_non_crypto_signature_expr(rhs)
                && !pat_ty_hint.is_some_and(|t| is_non_crypto_signature_param(lhs, t))
            {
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
            // Multipart upload filename extraction (`field.file_name()`, `part.file_name()`) introduces UPLOAD taint (`WARD-UPLOAD-059`)
            if !self.is_test
                && !sanitizes.intersects(TaintMask::UPLOAD)
                && expr_is_upload_filename(rhs, self.has_multipart_extractor)
            {
                self.push_stmt(
                    cur,
                    IrStmt::TaintSource {
                        var: lhs.clone(),
                        mask: TaintMask::UPLOAD.union(TaintMask::PATH),
                        label: "unvalidated multipart upload filename (`.file_name()`)".into(),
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
            // Special check: `std::env::args()` introduces untrusted input (CLI file paths, local
            // config deserialization and CLI-sized allocations are intentional in local CLIs,
            // so exclude PATH/DESER/ALLOC while keeping SQLi/CMD/SSRF/REDIRECT/XSS checks active).
            if expr_is_env_args(rhs) {
                self.push_stmt(
                    cur,
                    IrStmt::TaintSource {
                        var: lhs.clone(),
                        mask: TaintMask::ALL_INPUT
                            .difference(TaintMask::PATH)
                            .difference(TaintMask::DESER)
                            .difference(TaintMask::ALLOC),
                        label: "CLI argument (`std::env::args`)".into(),
                        span: span.clone(),
                    },
                );
                continue;
            }
            let lhs_note = if guard_note.is_none()
                && (non_secret_struct_bindings.contains(lhs)
                    || (lhs_vars.len() > 1 && is_non_secret_binding_name(lhs)))
            {
                Some("non-secret metadata".into())
            } else {
                guard_note.clone()
            };
            self.push_stmt(
                cur,
                IrStmt::Assign {
                    lhs: lhs.clone(),
                    rhs_vars: rhs_vars.clone(),
                    callee: callee.clone(),
                    callee_arg_slots: callee_arg_slots.clone(),
                    is_dynamic_format: is_dyn,
                    sanitizes,
                    guard_note: lhs_note,
                    span: span.clone(),
                },
            );
            // Track LLM / agent model output taint (`TaintMask::LLM_OUT`) and RAG document taint (`TaintMask::RAG`)
            if !self.is_test
                && !sanitizes.intersects(TaintMask::LLM_OUT)
                && expr_is_llm_output(lhs, rhs)
            {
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
            if !self.is_test
                && !sanitizes.intersects(TaintMask::RAG)
                && expr_is_rag_document(lhs, rhs)
            {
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
            // Track `jsonwebtoken::decode_header(...)` unverified JWT header taint (`WARD-JWTKID-197`)
            if !self.is_test {
                if saw_decode_header {
                    self.push_stmt(
                        cur,
                        IrStmt::TaintSource {
                            var: lhs.clone(),
                            mask: TaintMask::KID,
                            label: "unverified JWT header (`decode_header`)".into(),
                            span: span.clone(),
                        },
                    );
                }
                if self.forwarded_host_vars.contains(lhs)
                    && !sanitizes.intersects(TaintMask::REDIRECT)
                {
                    self.push_stmt(
                        cur,
                        IrStmt::TaintSource {
                            var: lhs.clone(),
                            mask: TaintMask::HEADER.union(TaintMask::REDIRECT),
                            label: "HTTP `X-Forwarded-Host` header".into(),
                            span: span.clone(),
                        },
                    );
                }
                if saw_post_mcp_args_taint {
                    self.push_stmt(
                        cur,
                        IrStmt::TaintSource {
                            var: lhs.clone(),
                            mask: TaintMask::ALL_INPUT.union(TaintMask::MCP_TOOL),
                            label: "MCP JSON-RPC `tools/call` arguments".into(),
                            span: span.clone(),
                        },
                    );
                }
                if saw_post_u64_wire_taint {
                    self.push_stmt(
                        cur,
                        IrStmt::TaintSource {
                            var: lhs.clone(),
                            mask: TaintMask::ALLOC,
                            label: format!("64-bit wire/header length `{lhs}`"),
                            span: span.clone(),
                        },
                    );
                }
            }
        }
        cur
    }

    fn lower_expr(&mut self, cur: BlockId, expr: &Expr) -> BlockId {
        if self.blocks[cur].terminates || self.depth >= MAX_AST_DEPTH {
            return cur;
        }
        self.depth += 1;
        let out = self.lower_expr_body(cur, expr);
        self.depth -= 1;
        out
    }

    fn lower_expr_body(&mut self, mut cur: BlockId, expr: &Expr) -> BlockId {
        match expr {
            Expr::Block(eb) => self.lower_block(cur, &eb.block),
            Expr::Async(ea) => {
                // Run async block in an isolated subgraph so early `return` inside
                // `tokio::spawn(async move { ... return; })` never marks outer statements unreachable.
                let body_bid = self.new_block();
                let cont_bid = self.new_block();
                self.add_edge(cur, body_bid, EdgeKind::Unconditional);
                let body_end = self.lower_block(body_bid, &ea.block);
                if self.blocks[body_end].terminates {
                    self.add_edge(cur, cont_bid, EdgeKind::Unconditional);
                } else {
                    self.add_edge(body_end, cont_bid, EdgeKind::Unconditional);
                }
                cont_bid
            }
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
                if let Expr::Let(el) = cond.as_ref() {
                    let el_l = compact_expr_snippet(&el.expr).to_ascii_lowercase();
                    if el_l.contains("headers.get(\"authorization\")")
                        || el_l.contains("headers.get(authorization)")
                        || el_l.contains("headers.get(header::authorization)")
                        || el_l.contains("headers.get(http::header::authorization)")
                    {
                        for v in collect_pat_idents(&el.pat) {
                            self.inbound_auth_token_vars.insert(v);
                        }
                    }
                    cur = self.lower_expr(cur, &el.expr);
                } else {
                    cur = self.lower_expr(cur, cond);
                }
                // Detect spoofable X-Forwarded-For / X-Real-IP auth/allowlist check (`WARD-XFFSPOOF-090`)
                if !self.is_test && !self.xff_vars.is_empty() {
                    let cond_vars = collect_expr_idents(cond);
                    let cond_l = compact_expr_snippet(cond).to_ascii_lowercase();
                    let uses_xff = cond_vars
                        .iter()
                        .any(|v| self.xff_vars.contains(v.split('.').next().unwrap_or(v)));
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
                // Detect filesystem TOCTOU (`if path.exists() { fs::write/File::create }` -> `WARD-TOCTOU-064`).
                // Skip compile-time `build.rs` scripts and sections synchronized by an exclusive OS file lock.
                if !self.is_test
                    && !self.is_build_script
                    && !self.saw_exclusive_file_lock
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
                // Recognize bounded in-flight task queues in loops (`if in_flight.len() == MAX { ... .await }`)
                if self.in_loop && !self.is_test {
                    let cond_l = compact_expr_snippet(cond).to_ascii_lowercase();
                    if cond_l.contains(".len()")
                        && (cond_l.contains("==") || cond_l.contains(">="))
                        && block_contains_await(then_branch)
                    {
                        self.saw_semaphore_or_joinset = true;
                    }
                }
                let (true_facts, false_facts) = extract_condition_guards_with_regex(
                    cond,
                    self.regex_patterns,
                    &self.local_regex_patterns,
                );
                let (then_range_vars, cont_range_vars) = extract_range_bounded_vars(cond);
                let nan_checked_vars = extract_is_nan_vars(cond);
                let cond_l_track = compact_expr_snippet(cond).to_ascii_lowercase();
                let cond_raw_l = expr_raw_tokens(cond).to_ascii_lowercase();
                if cond_l_track.contains("debug_assertions")
                    || cond_raw_l.contains("debug_assertions")
                    || cond_l_track.contains("is_dev")
                    || cond_l_track.contains("dev_mode")
                    || cond_l_track.contains("\"development\"")
                    || cond_l_track.contains("\"dev\"")
                {
                    self.saw_dev_mode_guard = true;
                }
                if cond_l_track.contains(".is_null()") {
                    for v in collect_expr_idents(cond) {
                        self.checked_nonnull_ptrs.insert(v);
                    }
                }
                let (then_nz_vars, cont_nz_vars) = extract_nonzero_guarded_vars(cond);
                let cond_branch_idents = collect_expr_idents(cond);
                let saved_nz = self.nonzero_checked_vars.clone();
                if !cond_branch_idents.is_empty() {
                    self.branch_taint_vars.push(cond_branch_idents);
                }
                for v in &then_nz_vars {
                    self.nonzero_checked_vars.insert(v.clone());
                }
                if self.has_multipart_extractor
                    && (cond_l_track.contains(".len()")
                        || cond_l_track.contains("max_")
                        || cond_l_track.contains("limit")
                        || cond_l_track.contains("count"))
                {
                    self.saw_multipart_size_cap = true;
                }

                let then_bid = self.new_block();
                let merge_bid = self.new_block();

                let saved_reclaimed = self.reclaimed_ptrs.clone();
                let saved_nonces = self.used_aead_nonces.clone();
                let saved_uninit = self.uninit_vars.clone();
                let saved_range = self.range_bounded_vars.clone();

                for v in &then_range_vars {
                    self.range_bounded_vars.insert(v.clone());
                }
                self.add_edge(cur, then_bid, EdgeKind::RefineTrue(true_facts));
                // Propagate `if let Pat = expr` bindings into the `then` branch (with sanitization & callee summaries!)
                if let Expr::Let(el) = cond.as_ref() {
                    self.bind_pattern_from_expr(then_bid, &el.pat, &el.expr, TaintMask::EMPTY, None);
                }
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
                    self.range_bounded_vars = saved_range.clone();
                    self.nonzero_checked_vars = saved_nz.clone();
                    for v in &cont_range_vars {
                        self.range_bounded_vars.insert(v.clone());
                    }
                    for v in &cont_nz_vars {
                        self.nonzero_checked_vars.insert(v.clone());
                    }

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
                        self.range_bounded_vars = saved_range;
                        self.nonzero_checked_vars = saved_nz;
                    } else if self.blocks[else_end].terminates {
                        self.reclaimed_ptrs = then_reclaimed;
                        self.used_aead_nonces = then_nonces;
                        self.range_bounded_vars = saved_range;
                        self.nonzero_checked_vars = saved_nz;
                        for v in &then_range_vars {
                            self.range_bounded_vars.insert(v.clone());
                        }
                        for v in &then_nz_vars {
                            self.nonzero_checked_vars.insert(v.clone());
                        }
                    } else if self.blocks[then_end].terminates {
                        self.range_bounded_vars = saved_range;
                        self.nonzero_checked_vars = saved_nz;
                        for v in &cont_range_vars {
                            self.range_bounded_vars.insert(v.clone());
                        }
                        for v in &cont_nz_vars {
                            self.nonzero_checked_vars.insert(v.clone());
                        }
                    }
                } else {
                    self.reclaimed_ptrs = saved_reclaimed;
                    self.used_aead_nonces = saved_nonces;
                    self.range_bounded_vars = saved_range;
                    self.nonzero_checked_vars = saved_nz;
                    if self.blocks[then_end].terminates {
                        for v in &cont_range_vars {
                            self.range_bounded_vars.insert(v.clone());
                        }
                        for v in &cont_nz_vars {
                            self.nonzero_checked_vars.insert(v.clone());
                        }
                        for v in &nan_checked_vars {
                            self.nan_guarded_vars.insert(v.clone());
                        }
                    }
                    self.add_edge(cur, merge_bid, EdgeKind::RefineFalse(false_facts));
                }
                if !collect_expr_idents(cond).is_empty() {
                    self.branch_taint_vars.pop();
                }
                merge_bid
            }
            Expr::Match(ExprMatch { expr: scrut, arms, .. }) => {
                cur = self.lower_expr(cur, scrut);
                let merge_bid = self.new_block();
                let mut all_term = !arms.is_empty();
                let mut rejected_path_traversal_component = false;
                let mut saw_zero_match_arm = false;
                let scrut_idents = collect_expr_idents(scrut);
                let pushed_scrut = !scrut_idents.is_empty();
                if pushed_scrut {
                    self.branch_taint_vars.push(scrut_idents);
                }
                let saved_reclaimed = self.reclaimed_ptrs.clone();
                let saved_nonces = self.used_aead_nonces.clone();
                let saved_uninit = self.uninit_vars.clone();
                let saved_range = self.range_bounded_vars.clone();
                for arm in arms {
                    self.reclaimed_ptrs = saved_reclaimed.clone();
                    self.used_aead_nonces = saved_nonces.clone();
                    self.uninit_vars = saved_uninit.clone();
                    self.range_bounded_vars = saved_range.clone();
                    let pat_s = compact_pat_snippet(&arm.pat);
                    if saw_zero_match_arm {
                        for v in collect_pat_idents(&arm.pat) {
                            self.range_bounded_vars.insert(v);
                        }
                    }
                    let arm_bid = self.new_block();
                    let arm_facts = extract_match_arm_facts(scrut, &arm.pat);
                    let mut arm_pat_san = TaintMask::EMPTY;
                    let mut arm_pat_note: Option<String> = None;
                    for f in &arm_facts {
                        if !f.sanitizes.is_empty() {
                            arm_pat_san = arm_pat_san.union(f.sanitizes);
                            if arm_pat_note.is_none() {
                                arm_pat_note = Some(f.reason.clone());
                            }
                        }
                    }
                    self.add_edge(cur, arm_bid, EdgeKind::RefineTrue(arm_facts));
                    self.bind_pattern_from_expr(arm_bid, &arm.pat, scrut, arm_pat_san, arm_pat_note);
                    // Lower match-arm guard (`Ok(ranges) if ranges.len() == 1 => ...`, `Ok(i) if i <= kv.len() => ...`)
                    // and refine the arm body with all true-branch guard facts!
                    let arm_body_bid = if let Some((_, ref guard_expr)) = arm.guard {
                        let g_end = self.lower_expr(arm_bid, guard_expr);
                        let (guard_true_facts, _) = extract_condition_guards_with_regex(
                            guard_expr,
                            self.regex_patterns,
                            &self.local_regex_patterns,
                        );
                        if !guard_true_facts.is_empty() {
                            let guarded_bid = self.new_block();
                            self.add_edge(g_end, guarded_bid, EdgeKind::RefineTrue(guard_true_facts));
                            guarded_bid
                        } else {
                            g_end
                        }
                    } else {
                        arm_bid
                    };
                    let arm_end = self.lower_expr(arm_body_bid, &arm.body);
                    if pat_s == "0" || pat_s == "Some(0)" || pat_s == "Ok(0)" {
                        saw_zero_match_arm = true;
                    }
                    if self.blocks[arm_end].terminates {
                        if pat_s.contains("ParentDir")
                            && (pat_s.contains("RootDir") || pat_s.contains("Prefix"))
                        {
                            rejected_path_traversal_component = true;
                        }
                    } else {
                        all_term = false;
                        self.add_edge(arm_end, merge_bid, EdgeKind::Unconditional);
                    }
                }
                self.reclaimed_ptrs = saved_reclaimed;
                self.used_aead_nonces = saved_nonces;
                self.uninit_vars = saved_uninit;
                self.range_bounded_vars = saved_range;
                if pushed_scrut {
                    self.branch_taint_vars.pop();
                }
                if all_term {
                    self.blocks[merge_bid].terminates = true;
                } else if rejected_path_traversal_component {
                    self.push_stmt(
                        merge_bid,
                        IrStmt::Guard {
                            fact: GuardFact {
                                target_var: None,
                                sanitizes: TaintMask::PATH.union(TaintMask::ZIP),
                                establishes_auth: false,
                                establishes_csrf: false,
                                reason: "dominating `Component::ParentDir`/`RootDir` rejection".into(),
                            },
                            span: self.span_of(scrut),
                        },
                    );
                }
                merge_bid
            }
            Expr::While(ew) => {
                if let Expr::Let(el) = ew.cond.as_ref() {
                    cur = self.lower_expr(cur, &el.expr);
                } else {
                    cur = self.lower_expr(cur, &ew.cond);
                }
                let body_bid = self.new_block();
                let exit_bid = self.new_block();
                self.add_edge(cur, body_bid, EdgeKind::Unconditional);
                self.add_edge(cur, exit_bid, EdgeKind::Unconditional);
                if let Expr::Let(el) = ew.cond.as_ref() {
                    self.bind_pattern_from_expr(body_bid, &el.pat, &el.expr, TaintMask::EMPTY, None);
                }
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
                // Propagate iterable taint into loop binding, preserving element-wise separation for
                // 2-tuple patterns over pairing iterators (`for (a, b) in left.zip(right)`, `body.into_bytes_iter(remotes)`).
                let paired = extract_paired_for_loop_sources(&ef.pat, &ef.expr);
                if let Some((lhs_a, rhs_a, lhs_b, rhs_b)) = paired {
                    for v in lhs_a {
                        self.push_stmt(
                            body_bid,
                            IrStmt::Assign {
                                lhs: v,
                                rhs_vars: rhs_a.clone(),
                                callee: None,
                                callee_arg_slots: Vec::new(),
                                is_dynamic_format: false,
                                sanitizes: TaintMask::EMPTY,
                                guard_note: None,
                                span: self.span_of(&ef.pat),
                            },
                        );
                    }
                    for v in lhs_b {
                        self.push_stmt(
                            body_bid,
                            IrStmt::Assign {
                                lhs: v,
                                rhs_vars: rhs_b.clone(),
                                callee: None,
                                callee_arg_slots: Vec::new(),
                                is_dynamic_format: false,
                                sanitizes: TaintMask::EMPTY,
                                guard_note: None,
                                span: self.span_of(&ef.pat),
                            },
                        );
                    }
                } else {
                    let lhs_vars = collect_pat_idents(&ef.pat);
                    let rhs_vars = collect_expr_idents(&ef.expr);
                    for v in lhs_vars {
                        self.push_stmt(
                            body_bid,
                            IrStmt::Assign {
                                lhs: v,
                                rhs_vars: rhs_vars.clone(),
                                callee: None,
                                callee_arg_slots: Vec::new(),
                                is_dynamic_format: false,
                                sanitizes: TaintMask::EMPTY,
                                guard_note: None,
                                span: self.span_of(&ef.pat),
                            },
                        );
                    }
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
                    if !self.is_test && self.returns_raw_ptr {
                        if let Some(dangling) = expr_returns_dangling_local_ptr(inner, &self.local_stack_vars) {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::DanglingLocalPtrReturn,
                                    detail: format!(
                                        "Function `{}` returns raw pointer to stack-allocated local `{dangling}`.",
                                        self.fn_name
                                    ),
                                    witness: format!(
                                        "Stack frame for `{dangling}` is freed on return; caller dereferences dangling pointer (UB)."
                                    ),
                                    span: self.span_of(er),
                                },
                            );
                        }
                    }
                    if !self.is_test && !self.pinned_local_vars.is_empty() {
                        if let Some(id) = expr_single_ident(inner) {
                            if self.pinned_local_vars.contains(&id) {
                                self.push_stmt(
                                    cur,
                                    IrStmt::ConfigFinding {
                                        rule: RuleId::PinNewUncheckedStackMoveUb,
                                        detail: format!(
                                            "Unshadowed stack variable `{id}` previously passed to `Pin::new_unchecked(&mut {id})` is moved on return."
                                        ),
                                        witness: "Moving a stack-pinned value violates Rust's Pin drop guarantee (instant UB).".into(),
                                        span: self.span_of(er),
                                    },
                                );
                            }
                        }
                    }
                    let ret_span = self.span_of(er);
                    self.emit_value_return(cur, inner, ret_span);
                }
                self.blocks[cur].terminates = true;
                cur
            }
            Expr::Let(el) => {
                let lhs_vars = collect_pat_idents(&el.pat);
                if lhs_vars.is_empty() {
                    self.lower_expr(cur, &el.expr)
                } else {
                    self.lower_assignment(cur, &lhs_vars, &el.expr, self.span_of(el))
                }
            }
            Expr::Try(et) => {
                // `expr?` — if `expr` is a call (possibly chained with `.context()`/`.map_err()`/`.await`),
                // emit a checked call and any dominating guard fact.
                cur = self.lower_expr(cur, &et.expr);
                if let Some((callee, args, arg_slots, is_method_call)) =
                    self.extract_call_and_args_typed(&et.expr)
                {
                    self.push_stmt(
                        cur,
                        IrStmt::Call {
                            callee: callee.clone(),
                            args: args.clone(),
                            arg_slots,
                            is_method_call,
                            checked_error: true,
                            span: self.span_of(et),
                        },
                    );
                    if let Some(fact) =
                        infer_checked_call_guard(&callee, &args, &et.expr, self.registry)
                    {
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
                    if let Some(ref cg) = self.active_refcell_guard {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::ThreadLocalRefCellBorrowAcrossAwait,
                                detail: format!(
                                    "`RefCell` borrow guard `{cg}` remains held across `.await` in `async fn`."
                                ),
                                witness: format!(
                                    "Yielding at `.await` while `{cg}` is borrowed risks runtime `BorrowMutError` panic on re-entrant tasks."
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
                if !self.is_test && !self.in_critical_section {
                    if let Some(id) = expr_single_ident(&er.expr) {
                        let is_extern_mut = self.file_extern_mut_statics.contains(&id);
                        let is_concurrent_mut = self.file_mut_statics.contains(&id)
                            && (self.is_async || self.in_spawn_closure || self.is_interrupt_handler);
                        if is_extern_mut || is_concurrent_mut {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::UnsafeExternStaticMutAlias,
                                    detail: format!(
                                        "Taking reference to `static mut {id}` across concurrent/extern boundary causes aliasing UB."
                                    ),
                                    witness: format!(
                                        "Concurrent `&`/`&mut` references to `{id}` violate Rust's aliasing rules (Rust 2024 `static_mut_refs` UB)."
                                    ),
                                    span: self.span_of(er),
                                },
                            );
                        }
                    }
                }
                self.lower_expr(cur, &er.expr)
            }
            Expr::Paren(ep) => self.lower_expr(cur, &ep.expr),
            Expr::Unary(eu) => {
                // Detect unaligned pointer cast deref `*(buf.as_ptr() as *const u64)` (`WARD-UNALIGNEDPTR-137`)
                if self.in_unsafe && !self.is_test && matches!(eu.op, syn::UnOp::Deref(_)) {
                    // Detect deref of `AtomicPtr::load(Ordering::Relaxed)` (`WARD-ATOMICPTR-184`)
                    let inner_l = compact_expr_snippet(&eu.expr).to_ascii_lowercase();
                    let inner_ids = collect_expr_idents(&eu.expr);
                    if (inner_l.contains(".load(") && inner_l.contains("ordering::relaxed"))
                        || inner_ids.iter().any(|v| self.relaxed_atomic_ptrs.contains(v))
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::AtomicPtrDerefWithoutSync,
                                detail: format!(
                                    "Pointer loaded with `Ordering::Relaxed` dereferenced directly inside `unsafe` (`*{}`).",
                                    compact_expr_snippet(&eu.expr)
                                ),
                                witness: "Relaxed atomic load does not synchronize-with publisher store; pointee reads race with initialization (UB).".into(),
                                span: self.span_of(eu),
                            },
                        );
                    }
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
                    // Detect unchecked eBPF map lookup pointer deref (`WARD-EBPFMAPDEREF-258`)
                    if inner_ids.iter().any(|v| {
                        self.ebpf_map_lookup_vars.contains(v)
                            && !self.checked_nonnull_ptrs.contains(v)
                    }) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::EbpfUncheckedMapLookupDeref,
                                detail: format!(
                                    "eBPF map lookup pointer `{}` dereferenced without dominating null check.",
                                    compact_expr_snippet(&eu.expr)
                                ),
                                witness: "Null pointer from missing eBPF map entry causes kernel verifier rejection or null deref.".into(),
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
                // Casting an uninitialized `Arc<[MaybeUninit<T>]>` / `Box` pointer to `*mut` for in-place
                // initialization (e.g. `Arc::as_ptr(&arc) as *mut [MaybeUninit<u8>]` in `tokio-util`)
                // initializes the backing storage prior to `assume_init()`.
                if !self.uninit_slice_vars.is_empty()
                    && (matches!(&*ec.ty, Type::Ptr(tp) if tp.mutability.is_some())
                        || type_to_compact_string(&ec.ty).contains("*mut"))
                {
                    for v in collect_expr_idents(&ec.expr) {
                        self.uninit_slice_vars.remove(&v);
                        self.uninit_vars.remove(&v);
                    }
                }
                // Detect non-NUL-terminated Rust `&str`/`String` passed via `.as_ptr() as *const c_char` (`WARD-NULTERM-081`)
                if !self.is_test
                    && expr_is_ffi_non_nul_str_cast(
                        ec,
                        &self.str_param_vars,
                        &self.cstr_vars,
                        &self.length_delimited_ffi_vars,
                    )
                {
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
                // Detect untrusted integer cast directly to raw pointer inside `unsafe` (`WARD-INTTOPTR-319`)
                if !self.is_test && matches!(&*ec.ty, Type::Ptr(_)) && self.in_unsafe {
                    let inner_c = peel_parens_refs(&ec.expr);
                    let inner_s = compact_expr_snippet(inner_c).to_ascii_lowercase();
                    let is_ptr_or_ref_origin = matches!(inner_c, Expr::Reference(_) | Expr::Lit(_))
                        || inner_s.contains("as_ptr(")
                        || inner_s.contains("as_mut_ptr(")
                        || inner_s.contains("null(")
                        || inner_s.contains("null_mut(")
                        || inner_s.contains("dangling(")
                        || inner_s.contains("into_raw(")
                        || inner_s.starts_with('&')
                        || expr_single_ident(inner_c)
                            .is_some_and(|id| self.raw_ptr_params.contains(&id));
                    if !is_ptr_or_ref_origin {
                        let cast_ids = collect_expr_idents(inner_c);
                        if !cast_ids.is_empty() {
                            self.push_stmt(
                                cur,
                                IrStmt::Sink {
                                    rule: RuleId::UntrustedIntToRawPtrDereference,
                                    sink_name: format!("integer-to-pointer cast `as {}`", type_to_compact_string(&ec.ty)),
                                    arg_vars: cast_ids,
                                    statically_safe_reason: None,
                                    span: self.span_of(ec),
                                },
                            );
                        }
                    }
                }
                self.lower_expr(cur, &ec.expr)
            }
            Expr::Assign(ea) => {
                // Detect `validation.validate_exp = false` / `validation.validate_nbf = false`
                // Deferred to post-function check so explicit manual `is_exp_valid()` / timestamp checks prove safe.
                if !self.is_test {
                    let lhs_txt = compact_expr_snippet(&ea.left).to_ascii_lowercase();
                    let rhs_txt = compact_expr_snippet(&ea.right).to_ascii_lowercase();
                    if (lhs_txt.ends_with(".validate_exp") || lhs_txt.ends_with(".validate_nbf"))
                        && rhs_txt == "false"
                    {
                        self.saw_validate_exp_false = Some((lhs_txt.clone(), self.span_of(ea)));
                    }
                    // Detect TLS 1.3 0-RTT early data enabled on server (`WARD-TLS13EARLY-310`)
                    if lhs_txt.contains("server")
                        && !lhs_txt.starts_with("self.")
                        && !lhs_txt.contains("payload.")
                        && ((lhs_txt.ends_with(".max_early_data_size")
                            && (rhs_txt.contains("max")
                                || expr_int_value(&ea.right).is_some_and(|n| n > 0)))
                            || (lhs_txt.ends_with(".enable_early_data") && rhs_txt == "true"))
                    {
                        self.saw_tls13_early_data =
                            Some((format!("{lhs_txt} = {rhs_txt}"), self.span_of(ea)));
                    }
                    // Detect JWT `validate_aud = false` / `aud = None` / `iss = None` (`WARD-JWTAUDISS-245`)
                    if (lhs_txt.ends_with(".validate_aud") && rhs_txt == "false")
                        || ((lhs_txt.ends_with(".aud") || lhs_txt.ends_with(".iss"))
                            && rhs_txt == "none")
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::JwtMissingAudOrIssValidation,
                                detail: format!("JWT `{lhs_txt} = {rhs_txt}` disables audience or issuer verification."),
                                witness: "Tokens issued for another service or untrusted issuer pass JWT validation.".into(),
                                span: self.span_of(ea),
                            },
                        );
                    }
                    // Detect rustls insecure ALPN protocol (`http/1.0`, `ssl`, `tls1.0`) (`WARD-RUSTLSTLS-247`)
                    if lhs_txt.ends_with(".alpn_protocols")
                        && (rhs_txt.contains("http/1.0")
                            || rhs_txt.contains("ssl")
                            || rhs_txt.contains("tls1.0")
                            || rhs_txt.contains("tls1.1"))
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::RustlsInsecureAlpnOrMinProtocol,
                                detail: format!("`rustls` `.alpn_protocols` configures deprecated protocol `{rhs_txt}`."),
                                witness: "Insecure ALPN negotiation allows downgrade to legacy transport protocols.".into(),
                                span: self.span_of(ea),
                            },
                        );
                    }
                    // Detect concurrent `static mut` write inside async/spawn/interrupt (`WARD-STATICMUTALIAS-257`)
                    if !self.in_critical_section
                        && (self.is_async || self.in_spawn_closure || self.is_interrupt_handler)
                    {
                        if let Some(lhs_id) = expr_single_ident(&ea.left) {
                            if self.file_mut_statics.contains(&lhs_id) {
                                self.push_stmt(
                                    cur,
                                    IrStmt::ConfigFinding {
                                        rule: RuleId::UnsafeExternStaticMutAlias,
                                        detail: format!("Unsynchronized write to `static mut {lhs_id}` inside async/spawn/interrupt context."),
                                        witness: format!("Concurrent writes to `{lhs_id}` cause data-race UB."),
                                        span: self.span_of(ea),
                                    },
                                );
                            }
                        }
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
                let is_deref_lhs = matches!(ea.left.as_ref(), Expr::Unary(syn::ExprUnary { op: syn::UnOp::Deref(_), .. }));
                if is_deref_lhs && !self.is_test {
                    let deref_ids = collect_expr_idents(&ea.left);
                    if deref_ids.iter().any(|v| {
                        self.ebpf_map_lookup_vars.contains(v)
                            && !self.checked_nonnull_ptrs.contains(v)
                    }) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::EbpfUncheckedMapLookupDeref,
                                detail: format!(
                                    "eBPF map lookup pointer `{}` written via dereference without dominating null check.",
                                    compact_expr_snippet(&ea.left)
                                ),
                                witness: "Writing through an unchecked eBPF map lookup pointer triggers null deref or verifier rejection.".into(),
                                span: self.span_of(ea),
                            },
                        );
                    }
                }
                let lhs = extract_lvalue_paths(&ea.left);
                if is_deref_lhs && lhs.len() == 1 {
                    let span = self.span_of(ea);
                    cur = self.lower_expr(cur, &ea.right);
                    let rhs_vars = collect_expr_idents(&ea.right);
                    let is_dyn = expr_is_dynamic_format(&ea.right);
                    let callee = self.resolve_primary_callee(&ea.right);
                    let (sanitizes, _) = infer_expr_sanitization(&ea.right, self.registry);
                    self.push_stmt(
                        cur,
                        IrStmt::Assign {
                            lhs: lhs[0].clone(),
                            rhs_vars,
                            callee,
                            callee_arg_slots: extract_primary_callee_arg_slots(&ea.right)
                                .unwrap_or_default(),
                            is_dynamic_format: is_dyn,
                            sanitizes,
                            guard_note: Some("deref-write".into()),
                            span,
                        },
                    );
                    cur
                } else {
                    self.lower_assignment(cur, &lhs, &ea.right, self.span_of(ea))
                }
            }
            Expr::Binary(eb) => {
                if matches!(eb.op, BinOp::And(_)) {
                    // Short-circuit `&&`: guard facts established by `eb.left` dominate `eb.right`!
                    cur = self.lower_expr(cur, &eb.left);
                    let (lhs_true_facts, _) = extract_condition_guards_with_regex(
                        &eb.left,
                        self.regex_patterns,
                        &self.local_regex_patterns,
                    );
                    if !lhs_true_facts.is_empty() {
                        let rhs_bid = self.new_block();
                        let merge_bid = self.new_block();
                        self.add_edge(cur, rhs_bid, EdgeKind::RefineTrue(lhs_true_facts));
                        self.add_edge(cur, merge_bid, EdgeKind::Unconditional);
                        let rhs_end = self.lower_expr(rhs_bid, &eb.right);
                        if !self.blocks[rhs_end].terminates {
                            self.add_edge(rhs_end, merge_bid, EdgeKind::Unconditional);
                        }
                        return merge_bid;
                    }
                    return self.lower_expr(cur, &eb.right);
                }
                cur = self.lower_expr(cur, &eb.left);
                cur = self.lower_expr(cur, &eb.right);
                // Detect IEEE-754 floating-point arithmetic on monetary values (`WARD-FLOATMONEY-242`)
                if !self.is_test
                    && !self.is_non_fin_float_ctx
                    && matches!(
                        eb.op,
                        BinOp::Add(_)
                            | BinOp::Sub(_)
                            | BinOp::Mul(_)
                            | BinOp::Div(_)
                            | BinOp::AddAssign(_)
                            | BinOp::SubAssign(_)
                            | BinOp::MulAssign(_)
                            | BinOp::DivAssign(_)
                    )
                {
                    let l_ids = collect_expr_idents(&eb.left);
                    let r_ids = collect_expr_idents(&eb.right);
                    let touches_float_money = l_ids.iter().any(|v| self.float_money_vars.contains(v))
                        || r_ids.iter().any(|v| self.float_money_vars.contains(v));
                    if touches_float_money {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::FloatMoneyArithmetic,
                                detail: format!(
                                    "IEEE-754 floating-point monetary arithmetic `{}` risks rounding drift.",
                                    compact_expr_snippet(expr)
                                ),
                                witness: "Binary float representation introduces rounding errors in currency totals and ledger balances.".into(),
                                span: self.span_of(eb),
                            },
                        );
                    } else if self.is_financial_fn
                        && matches!(
                            eb.op,
                            BinOp::AddAssign(_) | BinOp::SubAssign(_) | BinOp::MulAssign(_)
                        )
                        && l_ids.iter().any(|v| self.financial_int_vars.contains(v))
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::UncheckedArithmeticFinancialOverflow,
                                detail: format!(
                                    "Unchecked compound arithmetic `{}` on financial integer in `{}` without `checked_*`/`saturating_*`.",
                                    compact_expr_snippet(expr),
                                    self.fn_name
                                ),
                                witness: "Release-mode integer wraparound corrupts account balances or token supply.".into(),
                                span: self.span_of(eb),
                            },
                        );
                    }
                }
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
                    // Cloud metadata direct endpoint access (`WARD-IMDS-106`) — exempt dedicated SSRF validator functions
                    let fn_l = self.fn_name.to_ascii_lowercase();
                    let is_ssrf_guard_fn = fn_l.contains("ssrf_guard")
                        || fn_l.contains("ssrf_check")
                        || fn_l.contains("validate_url")
                        || fn_l.contains("validate_ssrf")
                        || fn_l.contains("block_internal")
                        || fn_l.contains("is_private")
                        || fn_l.contains("is_allowed_url")
                        || fn_l.contains("is_safe_url")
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
                    // HTTP Request Smuggling dual CL+TE raw header (`WARD-SMUGGLE-158`)
                    if !is_prose
                        && sl.contains("content-length:")
                        && sl.contains("transfer-encoding:")
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::HttpSmugglingRawHeaders,
                                detail: "Raw HTTP message emits both `Content-Length` and `Transfer-Encoding` headers.".into(),
                                witness: "Proxy and origin disagree on message framing, enabling CL.TE/TE.CL HTTP request smuggling.".into(),
                                span: self.span_of(ls),
                            },
                        );
                    }
                    // Clickjacking disabled frame protection (`WARD-CLICKJACK-160`)
                    if !is_prose
                        && ((sl.contains("x-frame-options") && (sl.contains("allowall") || sl.contains("allow-from")))
                            || ((sl.contains(';') || sl.starts_with("frame-ancestors "))
                                && sl.contains("frame-ancestors *")))
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::DisabledFrameProtection,
                                detail: "Frame protection explicitly disabled via `X-Frame-Options: ALLOWALL` or CSP `frame-ancestors *`.".into(),
                                witness: "Any malicious site can embed authenticated pages in a transparent iframe for clickjacking.".into(),
                                span: self.span_of(ls),
                            },
                        );
                    }
                }
                // Always track IPv4 vs IPv6 SSRF validation strings (even inside `.starts_with(...)` predicates!)
                if !self.is_test {
                    let sl = ls.value().to_ascii_lowercase();
                    if sl == "127.0.0.1"
                        || sl.starts_with("127.0.0.1")
                        || sl.starts_with("169.254.")
                        || sl == "10."
                        || sl.starts_with("192.168.")
                    {
                        self.saw_ipv4_ssrf_literal = true;
                    }
                    if sl.contains("::1")
                        || sl.contains("::ffff:")
                        || sl.contains("fe80")
                        || sl.contains("fc00")
                        || sl.contains("fd00")
                    {
                        self.saw_ipv6_ssrf_guard = true;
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
                                || (fname == "binds"
                                    && (fval.contains("/var/run/docker.sock")
                                        || expr_contains_substr(&f.expr, "/var/run/docker.sock"))))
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
                        // MCP Tool description Unicode Tag / bidi smuggling (`WARD-MCPUNICODE-292`) & dynamic poisoning (`WARD-MCPTOOLPOISON-147`)
                        if matches!(struct_name.as_str(), "Tool" | "McpTool" | "ToolInfo")
                            && matches!(fname.as_str(), "description" | "instructions")
                        {
                            if let Some(lit_str) = extract_str_lit_from_expr(&f.expr) {
                                if let Some(hit) =
                                    crate::mcp_config::detect_unicode_smuggling_in_text(&lit_str, false)
                                {
                                    self.push_stmt(
                                        cur,
                                        IrStmt::ConfigFinding {
                                            rule: RuleId::McpConfigUnicodeTagSmuggling,
                                            detail: format!(
                                                "MCP `{struct_name}.{fname}` embeds covert Unicode {} (`{}`).",
                                                hit.category, hit.first_codepoint
                                            ),
                                            witness: hit.witness,
                                            span: self.span_of(f),
                                        },
                                    );
                                }
                            }
                        }
                        // Kubernetes Container passing secrets in CLI `args` or `command` (`WARD-KUBESECRETCLI-315`)
                        if struct_name == "Container" && matches!(fname.as_str(), "args" | "command") {
                            if let Some(flag_hit) = detect_kube_cli_secret_arg(&f.expr) {
                                self.push_stmt(
                                    cur,
                                    IrStmt::ConfigFinding {
                                        rule: RuleId::KubeSecretExposedInContainerArgs,
                                        detail: format!(
                                            "Kubernetes `Container.{fname}` passes secret flag `{flag_hit}` on the process command line."
                                        ),
                                        witness: "Secrets passed in container CLI `args`/`command` are world-readable via `/proc/<pid>/cmdline` on the node.".into(),
                                        span: self.span_of(f),
                                    },
                                );
                            }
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
                    // Qdrant/Pinecone vector search struct without tenant filter (`WARD-RAGTENANT-228`)
                    if matches!(struct_name.as_str(), "SearchPoints" | "QueryPoints" | "QueryRequest") {
                        self.saw_vector_search = true;
                        self.vector_search_span = Some(self.span_of(es));
                        let has_non_none_filter = es.fields.iter().any(|f| {
                            let fnm = member_name(&f.member);
                            let fv = compact_expr_snippet(&f.expr).to_ascii_lowercase();
                            matches!(fnm.as_str(), "filter" | "namespace" | "tenant_id" | "org_id")
                                && fv != "none"
                        });
                        if has_non_none_filter {
                            self.saw_vector_tenant_filter = true;
                        }
                    }
                    // Rocket CORS wildcard + credentials struct literal (`WARD-WEBCORS-203`)
                    if struct_name == "CorsOptions" {
                        let all_origins = es.fields.iter().any(|f| {
                            member_name(&f.member) == "allowed_origins"
                                && compact_expr_snippet(&f.expr)
                                    .to_ascii_lowercase()
                                    .contains("allowedorigins::all")
                        });
                        let creds = es.fields.iter().any(|f| {
                            member_name(&f.member) == "allow_credentials"
                                && compact_expr_snippet(&f.expr).trim() == "true"
                        });
                        if all_origins && creds {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::WebFrameworkWildcardCors,
                                    detail: "`rocket_cors::CorsOptions` combines `AllowedOrigins::all()` with `allow_credentials: true`.".into(),
                                    witness: "Any external origin can issue authenticated cross-origin requests with cookies.".into(),
                                    span: self.span_of(es),
                                },
                            );
                        }
                    }
                    // JWT Validation struct literal with `validate_aud: false` (`WARD-JWTAUDISS-245`)
                    if struct_name == "Validation"
                        && es.fields.iter().any(|f| {
                            member_name(&f.member) == "validate_aud"
                                && compact_expr_snippet(&f.expr).trim() == "false"
                        })
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::JwtMissingAudOrIssValidation,
                                detail: "`jsonwebtoken::Validation` struct explicitly sets `validate_aud: false`.".into(),
                                witness: "Cross-service JWT tokens for different audiences pass verification.".into(),
                                span: self.span_of(es),
                            },
                        );
                    }
                    // rust-argon2 Config struct with low `mem_cost` (< 16384 KiB) (`WARD-KDFPARAMS-246`)
                    if struct_name == "Config" {
                        for f in &es.fields {
                            if member_name(&f.member) == "mem_cost" {
                                if let Some(mc) = expr_int_value(&f.expr) {
                                    if mc > 0 && mc < 16384 {
                                        self.push_stmt(
                                            cur,
                                            IrStmt::ConfigFinding {
                                                rule: RuleId::WeakPasswordKdfParams,
                                                detail: format!("Argon2 `Config {{ mem_cost: {mc} }}` is below the 16,384 KiB (16 MiB) security floor."),
                                                witness: "Low Argon2 memory cost reduces GPU cracking resistance.".into(),
                                                span: self.span_of(f),
                                            },
                                        );
                                    }
                                }
                            }
                        }
                    }
                    // Kubernetes RBAC PolicyRule wildcard privilege / cluster-admin RoleRef (`WARD-KUBERBAC-264`)
                    if struct_name == "PolicyRule" {
                        for f in &es.fields {
                            let fnm = member_name(&f.member);
                            if matches!(fnm.as_str(), "verbs" | "resources" | "api_groups")
                                && expr_contains_wildcard_str_lit(&f.expr)
                            {
                                self.push_stmt(
                                    cur,
                                    IrStmt::ConfigFinding {
                                        rule: RuleId::KubeRbacWildcardPrivilege,
                                        detail: format!("Kubernetes RBAC `PolicyRule` grants wildcard `\"*\"` in `{fnm}`."),
                                        witness: "Wildcard RBAC rule allows full cluster privilege escalation.".into(),
                                        span: self.span_of(f),
                                    },
                                );
                            }
                        }
                    }
                    if struct_name == "RoleRef"
                        && es.fields.iter().any(|f| {
                            member_name(&f.member) == "name"
                                && expr_contains_substr(&f.expr, "cluster-admin")
                        })
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::KubeRbacWildcardPrivilege,
                                detail: "Kubernetes RBAC `RoleRef` binds built-in superuser role `cluster-admin`.".into(),
                                witness: "Binding `cluster-admin` grants unrestricted cluster takeover.".into(),
                                span: self.span_of(es),
                            },
                        );
                    }
                    // Kubernetes PodSpec host_network/host_pid/host_ipc, Volume host_path, HostPathVolumeSource, root UID 0 (`WARD-KUBEHOSTPATH-265`)
                    if struct_name == "HostPathVolumeSource" {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::KubePodHostNetworkOrHostPath,
                                detail: "Kubernetes `HostPathVolumeSource` mounts host node filesystem inside container.".into(),
                                witness: "Mounted host path permits reading/writing node root filesystem and container escape.".into(),
                                span: self.span_of(es),
                            },
                        );
                    }
                    if struct_name == "Volume"
                        && es.fields.iter().any(|f| {
                            member_name(&f.member) == "host_path"
                                && !compact_expr_snippet(&f.expr).eq_ignore_ascii_case("none")
                        })
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::KubePodHostNetworkOrHostPath,
                                detail: "Kubernetes `Volume` mounts `host_path: Some(...)` from underlying host node.".into(),
                                witness: "Host filesystem mount breaks pod filesystem isolation.".into(),
                                span: self.span_of(es),
                            },
                        );
                    }
                    if struct_name == "PodSpec" {
                        for f in &es.fields {
                            let fnm = member_name(&f.member);
                            let fv = compact_expr_snippet(&f.expr).to_ascii_lowercase();
                            if matches!(fnm.as_str(), "host_network" | "host_pid" | "host_ipc" | "host_users")
                                && (fv == "some(true)" || fv == "true")
                            {
                                self.push_stmt(
                                    cur,
                                    IrStmt::ConfigFinding {
                                        rule: RuleId::KubePodHostNetworkOrHostPath,
                                        detail: format!("Kubernetes `PodSpec` enables `{fnm}: {}`.", compact_expr_snippet(&f.expr)),
                                        witness: "Sharing host network/PID/IPC namespace enables cross-container sniffing and node escape.".into(),
                                        span: self.span_of(f),
                                    },
                                );
                            }
                        }
                    }
                    if matches!(struct_name.as_str(), "SecurityContext" | "PodSecurityContext")
                        && es.fields.iter().any(|f| {
                            member_name(&f.member) == "run_as_user"
                                && matches!(compact_expr_snippet(&f.expr).to_ascii_lowercase().as_str(), "some(0)" | "0")
                        })
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::KubePodHostNetworkOrHostPath,
                                detail: format!("Kubernetes `{struct_name}` forces container execution as root (`run_as_user: Some(0)`)."),
                                witness: "Running containers as UID 0 escalates container breakout severity to host root.".into(),
                                span: self.span_of(es),
                            },
                        );
                    }
                    if struct_name == "Capabilities"
                        && es.fields.iter().any(|f| {
                            member_name(&f.member) == "add"
                                && (expr_contains_substr(&f.expr, "SYS_ADMIN")
                                    || expr_contains_substr(&f.expr, "NET_ADMIN")
                                    || expr_contains_substr(&f.expr, "SYS_PTRACE")
                                    || expr_contains_substr(&f.expr, "\"ALL\""))
                        })
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::KubePodHostNetworkOrHostPath,
                                detail: "Kubernetes `Capabilities` adds dangerous Linux capability (`SYS_ADMIN`/`NET_ADMIN`/`ALL`).".into(),
                                witness: "Elevated Linux capabilities allow container escape to node host.".into(),
                                span: self.span_of(es),
                            },
                        );
                    }
                    // Consume any `ManuallyDrop` vars moved into a struct field (`WARD-MANDROP-271`)
                    for f in &es.fields {
                        for v in collect_expr_idents(&f.expr) {
                            self.manually_drop_consumed.insert(v);
                        }
                    }
                }
                for f in &es.fields {
                    cur = self.lower_expr(cur, &f.expr);
                }
                cur
            }
            Expr::Path(ep) => {
                if !self.is_test {
                    let p_str = ep
                        .path
                        .segments
                        .iter()
                        .map(|s| s.ident.to_string())
                        .collect::<Vec<_>>()
                        .join("::");
                    if p_str == "Pkcs1v15Encrypt" || p_str.ends_with("::Pkcs1v15Encrypt") {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::RsaPkcs1v15BleichenbacherPadding,
                                detail: format!("RSA `{p_str}` encryption padding is vulnerable to Bleichenbacher/Marvin chosen-ciphertext attacks."),
                                witness: "PKCS#1 v1.5 decryption leaks plaintext via timing oracle (RUSTSEC-2023-0071).".into(),
                                span: self.span_of(ep),
                            },
                        );
                    }
                    if ep.path.segments.len() == 1 {
                        let id = ep.path.segments[0].ident.to_string();
                        if !self.in_critical_section
                            && (self.is_async || self.in_spawn_closure || self.is_interrupt_handler)
                            && self.file_mut_statics.contains(&id)
                        {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::UnsafeExternStaticMutAlias,
                                    detail: format!("Unsynchronized access to `static mut {id}` inside async/spawn/interrupt context."),
                                    witness: format!("Concurrent reads/writes to `{id}` cause data-race UB."),
                                    span: self.span_of(ep),
                                },
                            );
                        }
                        if self.global_agent_memory_statics.contains(&id) {
                            let fn_l = self.fn_name.to_ascii_lowercase();
                            if self.is_handler_like
                                || fn_l.contains("chat")
                                || fn_l.contains("agent")
                                || fn_l.contains("ask")
                                || fn_l.contains("complete")
                                || fn_l.contains("handle")
                                || fn_l.contains("message")
                            {
                                self.saw_global_agent_memory_use = Some((id, self.span_of(ep)));
                            }
                        }
                    }
                }
                cur
            }
            Expr::Closure(ec) => {
                let saved_reclaimed = self.reclaimed_ptrs.clone();
                let saved_nonces = self.used_aead_nonces.clone();
                let saved_uninit = self.uninit_vars.clone();
                let body_bid = self.new_block();
                let cont_bid = self.new_block();
                self.add_edge(cur, body_bid, EdgeKind::Unconditional);
                let body_end = self.lower_expr(body_bid, &ec.body);
                if self.blocks[body_end].terminates {
                    self.add_edge(cur, cont_bid, EdgeKind::Unconditional);
                } else {
                    self.add_edge(body_end, cont_bid, EdgeKind::Unconditional);
                }
                self.reclaimed_ptrs = saved_reclaimed;
                self.used_aead_nonces = saved_nonces;
                self.uninit_vars = saved_uninit;
                cont_bid
            }
            _ => cur,
        }
    }

    fn lower_call_expr(&mut self, mut cur: BlockId, ec: &ExprCall) -> BlockId {
        let callee = expr_path_string(&ec.func);
        let short = callee.rsplit("::").next().unwrap_or(&callee);
        let uninit_snap = self.uninit_vars.clone();

        // If entering `std::panic::catch_unwind(...)`, mark scope safe for `extern "C"` panics
        let is_catch_unwind = short == "catch_unwind";
        let prev_catch = self.in_catch_unwind;
        if is_catch_unwind {
            self.in_catch_unwind = true;
        }
        // Closures passed to `spawn_blocking` / `thread::spawn` / `block_in_place` execute off
        // the async executor thread pool, so blocking calls inside them are intentional and safe.
        let is_blocking_offload = matches!(
            callee.as_str(),
            "spawn_blocking"
                | "tokio::task::spawn_blocking"
                | "task::spawn_blocking"
                | "tokio::task::block_in_place"
                | "task::block_in_place"
                | "std::thread::spawn"
                | "thread::spawn"
                | "rayon::spawn"
        );
        let prev_async = self.is_async;
        let prev_spawn = self.in_spawn_closure;
        let prev_crit = self.in_critical_section;
        if is_blocking_offload {
            self.is_async = false;
        }
        if matches!(
            callee.as_str(),
            "critical_section::with"
                | "cortex_m::interrupt::free"
                | "interrupt::free"
                | "riscv::interrupt::free"
        ) {
            self.in_critical_section = true;
        }
        if matches!(
            callee.as_str(),
            "tokio::spawn"
                | "tokio::task::spawn"
                | "task::spawn"
                | "spawn_blocking"
                | "tokio::task::spawn_blocking"
                | "task::spawn_blocking"
                | "std::thread::spawn"
                | "thread::spawn"
                | "rayon::spawn"
        ) {
            self.in_spawn_closure = true;
        }
        // Detect length-delimited FFI calls passing both `v.as_ptr() as *const c_char` and `v.len()` / `v.count_bytes()`
        let len_vars = collect_sibling_len_vars(&ec.args);
        let prev_len_vars = if len_vars.is_empty() {
            None
        } else {
            let saved = self.length_delimited_ffi_vars.clone();
            self.length_delimited_ffi_vars.extend(len_vars);
            Some(saved)
        };
        for arg in &ec.args {
            cur = self.lower_expr(cur, arg);
        }
        if let Some(saved) = prev_len_vars {
            self.length_delimited_ffi_vars = saved;
        }
        self.is_async = prev_async;
        self.in_spawn_closure = prev_spawn;
        self.in_catch_unwind = prev_catch;
        self.in_critical_section = prev_crit;

        let arg_slots: Vec<Vec<String>> = ec.args.iter().map(collect_expr_idents).collect();
        let all_arg_vars: Vec<String> = arg_slots.iter().flatten().cloned().collect();
        let span = self.span_of(ec);

        // Whole-function v0.8.0 tracking flags (IPv6 SSRF, Box::into_raw/from_raw, mem::swap/replace, zip io::copy, Weak curves)
        if !self.is_test {
            let cl = callee.to_ascii_lowercase();
            if cl.contains("lock_exclusive") || short == "flock" {
                self.saw_exclusive_file_lock = true;
            }
            if cl.contains("ipv6")
                || cl.contains("ipaddr")
                || cl.contains("is_global")
                || cl.contains("to_ipv4_mapped")
            {
                self.saw_ipv6_ssrf_guard = true;
            }
            if matches!(callee.as_str(), "Box::into_raw" | "std::boxed::Box::into_raw") {
                self.saw_box_into_raw = true;
            }
            if matches!(callee.as_str(), "Box::from_raw" | "std::boxed::Box::from_raw") {
                self.saw_box_from_raw = true;
            }
            if matches!(
                callee.as_str(),
                "mem::swap"
                    | "std::mem::swap"
                    | "core::mem::swap"
                    | "mem::replace"
                    | "std::mem::replace"
                    | "core::mem::replace"
                    | "ptr::swap"
                    | "std::ptr::swap"
            ) {
                // Only flag moving the pinned value itself (`self.get_unchecked_mut()` or a binding
                // holding it), not `mem::replace` on an unrelated `Unpin` field like a `Waker`.
                let moves_pinned_receiver = ec.args.first().is_some_and(|a0| {
                    let s = compact_expr_snippet(a0);
                    s.contains("get_unchecked_mut()")
                        || expr_single_ident(a0)
                            .is_some_and(|id| self.pinned_unchecked_vars.contains(&id))
                }) || ec.args.get(1).is_some_and(|a1| {
                    let s = compact_expr_snippet(a1);
                    s.contains("get_unchecked_mut()")
                        || expr_single_ident(a1)
                            .is_some_and(|id| self.pinned_unchecked_vars.contains(&id))
                });
                if moves_pinned_receiver {
                    self.saw_mem_swap_or_replace = true;
                }
            }
            // Pin::new_unchecked(&mut local) followed by move/swap/replace/drop (`WARD-PINNEW-230`)
            if !self.pinned_local_vars.is_empty()
                && matches!(
                    callee.as_str(),
                    "mem::swap"
                        | "std::mem::swap"
                        | "core::mem::swap"
                        | "mem::replace"
                        | "std::mem::replace"
                        | "core::mem::replace"
                        | "mem::take"
                        | "std::mem::take"
                        | "core::mem::take"
                        | "drop"
                        | "mem::drop"
                        | "std::mem::drop"
                )
            {
                for v in &all_arg_vars {
                    if self.pinned_local_vars.contains(v) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::PinNewUncheckedStackMoveUb,
                                detail: format!(
                                    "Unshadowed stack variable `{v}` previously pinned via `Pin::new_unchecked(&mut {v})` is moved or dropped by `{callee}`."
                                ),
                                witness: "Moving/dropping a stack-pinned value violates Rust's Pin drop guarantee (instant UB).".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // Clear `uninit_slice_vars` when initialized via `ptr::write` / `copy_nonoverlapping`
            if matches!(
                callee.as_str(),
                "ptr::write"
                    | "std::ptr::write"
                    | "core::ptr::write"
                    | "ptr::copy_nonoverlapping"
                    | "std::ptr::copy_nonoverlapping"
            ) {
                for v in &all_arg_vars {
                    self.uninit_slice_vars.remove(v);
                }
            }
            // `MaybeUninit::slice_assume_init_ref` / `slice_assume_init_mut` / `array_assume_init` without init (`WARD-UNINITSLICE-229`)
            if matches!(
                callee.as_str(),
                "MaybeUninit::slice_assume_init_ref"
                    | "std::mem::MaybeUninit::slice_assume_init_ref"
                    | "core::mem::MaybeUninit::slice_assume_init_ref"
                    | "MaybeUninit::slice_assume_init_mut"
                    | "std::mem::MaybeUninit::slice_assume_init_mut"
                    | "core::mem::MaybeUninit::slice_assume_init_mut"
                    | "MaybeUninit::array_assume_init"
                    | "std::mem::MaybeUninit::array_assume_init"
                    | "core::mem::MaybeUninit::array_assume_init"
            ) {
                if let Some(a0) = ec.args.first() {
                    let a0_l = compact_expr_snippet(a0).to_ascii_lowercase();
                    let a0_ids = collect_expr_idents(a0);
                    if a0_l.contains("uninit_array")
                        || a0_l.contains("new_uninit_slice")
                        || a0_ids
                            .iter()
                            .any(|v| self.uninit_slice_vars.contains(v) || self.uninit_vars.contains(v))
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::MaybeUninitSliceAssumeInitUb,
                                detail: format!("`{callee}()` promotes uninitialized `MaybeUninit` slice/array without element initialization."),
                                witness: "Reading uninitialized slice/array elements triggers instant Rust UB.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // `slice::from_raw_parts` with null pointer or unvalidated raw pointer param (`WARD-RAWPARTSNULL-231`)
            if matches!(
                callee.as_str(),
                "slice::from_raw_parts"
                    | "std::slice::from_raw_parts"
                    | "core::slice::from_raw_parts"
                    | "slice::from_raw_parts_mut"
                    | "std::slice::from_raw_parts_mut"
                    | "core::slice::from_raw_parts_mut"
            ) {
                if let Some(a0) = ec.args.first() {
                    let a0_l = compact_expr_snippet(a0).to_ascii_lowercase();
                    let is_explicit_null = a0_l.contains("ptr::null(")
                        || a0_l.contains("ptr::null_mut(")
                        || a0_l == "0 as *const _"
                        || a0_l.starts_with("0 as *const ")
                        || a0_l.starts_with("0 as *mut ")
                        || a0_l.starts_with("0usize as *");
                    let is_unchecked_param = self.is_extern_c
                        && expr_single_ident(a0)
                            .map(|id| {
                                self.raw_ptr_params.contains(&id)
                                    && !self.checked_nonnull_ptrs.contains(&id)
                            })
                            .unwrap_or(false);
                    if is_explicit_null || is_unchecked_param {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::SliceFromRawPartsNullPtrUb,
                                detail: format!(
                                    "`{callee}({})` passes a null or unvalidated raw pointer without `.is_null()` guard.",
                                    compact_expr_snippet(a0)
                                ),
                                witness: "Passing a null pointer to `slice::from_raw_parts` is instant UB in Rust even when `len == 0`.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // `CString::from_raw` called on borrowed `.as_ptr()`, literal or foreign `libc::malloc`/`strdup` pointer (`WARD-CSTRRAW-232`)
            if matches!(callee.as_str(), "CString::from_raw" | "std::ffi::CString::from_raw") {
                if let Some(a0) = ec.args.first() {
                    let a0_l = compact_expr_snippet(a0).to_ascii_lowercase();
                    let inline_bad = !a0_l.contains("into_raw(")
                        && (a0_l.contains(".as_ptr()")
                            || a0_l.contains("libc::malloc")
                            || a0_l.contains("libc::calloc")
                            || a0_l.contains("libc::strdup"));
                    let tracked_bad = expr_single_ident(a0)
                        .map(|id| self.borrowed_or_foreign_c_ptrs.contains(&id))
                        .unwrap_or(false);
                    if inline_bad || tracked_bad {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::CStringFromRawForeignPtrUb,
                                detail: format!(
                                    "`{callee}({})` attempts to reclaim a borrowed `.as_ptr()` or foreign C allocator pointer.",
                                    compact_expr_snippet(a0)
                                ),
                                witness: "`CString::from_raw` frees via Rust's global allocator; foreign/borrowed pointers cause heap corruption or double-free UB.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // === Phase 7 (WARD-242..WARD-281) Call-Level Rules ===
            // 1. Non-crypto / user-space `thread_rng()` / `SmallRng` passed to key/nonce/salt generation (`WARD-KEYGENRNG-243`)
            if matches!(
                callee.as_str(),
                "Aes256Gcm::generate_key"
                    | "aes_gcm::Aes256Gcm::generate_key"
                    | "Aes128Gcm::generate_key"
                    | "aes_gcm::Aes128Gcm::generate_key"
                    | "ChaCha20Poly1305::generate_key"
                    | "chacha20poly1305::ChaCha20Poly1305::generate_key"
                    | "XChaCha20Poly1305::generate_key"
                    | "Aes256Gcm::generate_nonce"
                    | "aes_gcm::Aes256Gcm::generate_nonce"
                    | "Aes128Gcm::generate_nonce"
                    | "ChaCha20Poly1305::generate_nonce"
                    | "XChaCha20Poly1305::generate_nonce"
                    | "SaltString::generate"
                    | "argon2::password_hash::SaltString::generate"
                    | "password_hash::SaltString::generate"
                    | "EphemeralSecret::random_from_rng"
                    | "StaticSecret::random_from_rng"
                    | "x25519_dalek::EphemeralSecret::random_from_rng"
                    | "x25519_dalek::StaticSecret::random_from_rng"
                    | "SigningKey::random"
                    | "k256::ecdsa::SigningKey::random"
                    | "p256::ecdsa::SigningKey::random"
                    | "p384::ecdsa::SigningKey::random"
                    | "SecretKey::random"
                    | "k256::SecretKey::random"
                    | "p256::SecretKey::random"
                    | "SigningKey::generate"
                    | "ed25519_dalek::SigningKey::generate"
                    | "Keypair::generate"
                    | "RsaPrivateKey::new"
                    | "rsa::RsaPrivateKey::new"
            ) && ec.args.iter().any(|a| {
                is_non_crypto_rng_arg(a, &self.non_crypto_rng_vars)
            }) {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::NonCryptoRngForKeygen,
                        detail: format!(
                            "Non-CSPRNG or user-space `thread_rng()`/`SmallRng` passed to `{callee}` instead of `OsRng`."
                        ),
                        witness: "Predictable or user-space RNG undermines private key, nonce or salt entropy.".into(),
                        span: span.clone(),
                    },
                );
            }
            // 2. Weak password KDF parameters: Argon2 < 16 MiB, scrypt log_n < 14, bcrypt cost < 10, PBKDF2 < 100k (`WARD-KDFPARAMS-246`)
            if matches!(
                callee.as_str(),
                "argon2::Params::new" | "Params::new"
            ) && ec.args.len() >= 3
            {
                if let Some(m_cost) = ec.args.first().and_then(expr_int_value) {
                    if m_cost > 0 && m_cost < 16384 {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::WeakPasswordKdfParams,
                                detail: format!("Argon2 memory cost `{m_cost}` KiB is below the 16,384 KiB (16 MiB) security floor."),
                                witness: "Low Argon2 memory cost enables accelerated GPU password cracking.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            if matches!(
                callee.as_str(),
                "scrypt::Params::new" | "scrypt::ScryptParams::new"
            ) {
                if let Some(log_n) = ec.args.first().and_then(expr_int_value) {
                    if log_n < 14 {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::WeakPasswordKdfParams,
                                detail: format!("scrypt `log_n = {log_n}` (N = 2^{log_n}) is below the minimum `log_n >= 14` floor."),
                                witness: "Low scrypt cost parameter weakens offline brute-force resistance.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            if matches!(callee.as_str(), "bcrypt::hash" | "bcrypt::hash_with_salt") {
                if let Some(cost) = ec.args.get(1).and_then(expr_int_value) {
                    if cost < 10 {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::WeakPasswordKdfParams,
                                detail: format!("`{callee}` bcrypt cost `{cost}` is below the minimum cost factor 10."),
                                witness: "Low bcrypt cost enables fast offline password cracking.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            if matches!(
                callee.as_str(),
                "pbkdf2::pbkdf2_hmac"
                    | "pbkdf2::pbkdf2_hmac_array"
                    | "pbkdf2_hmac"
                    | "pbkdf2_hmac_array"
                    | "pbkdf2::pbkdf2"
                    | "ring::pbkdf2::derive"
                    | "openssl::pkcs5::pbkdf2_hmac"
            ) {
                let iter_arg = if callee.contains("ring::pbkdf2") {
                    ec.args.get(1)
                } else {
                    ec.args.get(2)
                };
                if let Some(rounds) = iter_arg.and_then(extract_nonzero_or_int_value) {
                    if rounds < 100_000 {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::WeakPasswordKdfParams,
                                detail: format!("`{callee}` uses `{rounds}` iterations (< 100,000 minimum floor)."),
                                witness: "Low PBKDF2 iteration count enables rapid GPU brute-force attacks.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 3. Rustls insecure protocol versions (`TLS10`/`TLS11`/`&[]`) (`WARD-RUSTLSTLS-247`)
            if matches!(
                callee.as_str(),
                "rustls::ClientConfig::builder_with_protocol_versions"
                    | "ClientConfig::builder_with_protocol_versions"
                    | "rustls::ServerConfig::builder_with_protocol_versions"
                    | "ServerConfig::builder_with_protocol_versions"
            ) {
                if let Some(a0) = ec.args.first() {
                    let s = compact_expr_snippet(a0).to_ascii_lowercase();
                    if s.contains("tls10")
                        || s.contains("tls11")
                        || s.contains("tlsv1_0")
                        || s.contains("tlsv1_1")
                        || s == "&[]"
                        || s == "[]"
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::RustlsInsecureAlpnOrMinProtocol,
                                detail: format!("`{callee}` configures weak or empty TLS protocol versions `{}`.", compact_expr_snippet(a0)),
                                witness: "Deprecated TLS 1.0/1.1 or empty version slice undermines TLS transport security.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 4. ECDSA / Schnorr predictable or reused nonce `k` (`WARD-ECDSANONCE-248`)
            if matches!(
                callee.as_str(),
                "ecdsa::hazmat::sign_prehashed"
                    | "k256::ecdsa::hazmat::sign_prehashed"
                    | "p256::ecdsa::hazmat::sign_prehashed"
                    | "p384::ecdsa::hazmat::sign_prehashed"
                    | "sign_prehashed"
                    | "sign_with_k"
            ) && ec.args.len() >= 2
            {
                let k_arg = &ec.args[1];
                let k_snip = compact_expr_snippet(k_arg).to_ascii_lowercase();
                let is_const_k = expr_is_const_nonce_arg(k_arg)
                    || k_snip.contains("scalar::one")
                    || k_snip.contains("scalar::from(")
                    || k_snip.contains("seed_from_u64(")
                    || k_snip.contains("smallrng::");
                if is_const_k {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::EcdsaNoncePredictableOrReuse,
                            detail: format!("Predictable or constant ECDSA nonce `{}` passed to `{callee}`.", compact_expr_snippet(k_arg)),
                            witness: "Single ECDSA signature with a known nonce k algebraically reveals the private key.".into(),
                            span: span.clone(),
                        },
                    );
                } else if let Some(k_var) = expr_single_ident(k_arg) {
                    if !self.used_ecdsa_nonces.insert(k_var.clone()) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::EcdsaNoncePredictableOrReuse,
                                detail: format!("ECDSA nonce `{k_var}` reused across multiple `{callee}` signing calls."),
                                witness: "Reusing nonce k across two ECDSA signatures directly recovers the private key.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 5. RSA PKCS#1 v1.5 Bleichenbacher padding constructor (`WARD-RSAPKCS1V15-249`)
            if matches!(
                callee.as_str(),
                "Pkcs1v15Encrypt::default"
                    | "rsa::Pkcs1v15Encrypt::default"
                    | "PaddingScheme::new_pkcs1v15_encrypt"
                    | "rsa::PaddingScheme::new_pkcs1v15_encrypt"
            ) {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::RsaPkcs1v15BleichenbacherPadding,
                        detail: format!("`{callee}()` uses RSA PKCS#1 v1.5 encryption padding (Bleichenbacher/Marvin oracle)."),
                        witness: "Chosen-ciphertext timing oracle recovers RSA plaintext (RUSTSEC-2023-0071).".into(),
                        span: span.clone(),
                    },
                );
            }
            // 6. Plaintext private key / PEM / seed file write without `0o600` (`WARD-KEYFILEWRITE-251`)
            if matches!(
                callee.as_str(),
                "fs::write" | "std::fs::write" | "tokio::fs::write" | "File::create" | "std::fs::File::create" | "tokio::fs::File::create"
            ) && !ec.args.is_empty()
            {
                let p_txt = compact_expr_snippet(&ec.args[0]).to_ascii_lowercase();
                let d_txt = ec
                    .args
                    .get(1)
                    .map(|a| compact_expr_snippet(a).to_ascii_lowercase())
                    .unwrap_or_default();
                if is_private_key_file_or_content(&p_txt, &d_txt) {
                    self.saw_key_file_write = Some((
                        compact_expr_snippet(&ec.args[0]),
                        span.clone(),
                    ));
                }
            }
            if matches!(
                callee.as_str(),
                "Permissions::from_mode"
                    | "fs::Permissions::from_mode"
                    | "std::fs::Permissions::from_mode"
                    | "PermissionsExt::from_mode"
            ) {
                if let Some(m) = ec.args.first().and_then(expr_int_value) {
                    if (m & 0o077) == 0 && (m == 0o600 || m == 0o400) {
                        self.saw_restrictive_key_mode = true;
                    }
                }
            }
            // 7. Wasmtime / Wasmer engine/store execution without fuel or epoch (`WARD-WASMFUEL-252`) & unbounded linear memory (`WARD-WASMMEM-254`)
            if matches!(
                callee.as_str(),
                "wasmtime::Engine::default"
                    | "wasmtime::Engine::new"
                    | "wasmtime::Store::new"
                    | "wasmtime::Instance::new"
                    | "wasmer::Store::default"
                    | "wasmer::Instance::new"
            ) {
                if self.saw_wasm_engine_or_store_exec.is_none() {
                    self.saw_wasm_engine_or_store_exec = Some(span.clone());
                }
                if callee.contains("Store::") {
                    self.saw_wasm_store_created = true;
                }
                if callee.contains("Instance::new") && self.saw_wasm_store_created {
                    self.saw_wasm_store_instantiate = Some(span.clone());
                }
            }
            if matches!(
                callee.as_str(),
                "wasmtime::MemoryType::new"
                    | "wasmtime::MemoryType::new64"
                    | "wasmer::MemoryType::new"
                    | "MemoryType::new"
                    | "MemoryType::new64"
            ) && ec.args.get(1).map(|a| compact_expr_snippet(a).trim() == "None").unwrap_or(false)
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::WasmUnboundedLinearMemory,
                        detail: format!("`{callee}(..., None)` defines WASM linear memory with no maximum page limit."),
                        witness: "WASM guest can call `memory.grow` repeatedly until host runs out of memory.".into(),
                        span: span.clone(),
                    },
                );
            }
            if matches!(
                callee.as_str(),
                "wasmtime::StoreLimitsBuilder::new" | "StoreLimitsBuilder::new"
            ) {
                self.saw_wasm_memory_limiter = true;
            }
            // 8. WASI `Dir::open_ambient_dir("/" | ".." | "/etc", ...)` (`WARD-WASIPREOPEN-253`)
            if matches!(
                callee.as_str(),
                "Dir::open_ambient_dir"
                    | "cap_std::fs::Dir::open_ambient_dir"
                    | "wasmtime_wasi::Dir::open_ambient_dir"
            ) {
                if let Some(a0) = ec.args.first() {
                    if is_dangerous_wasi_host_path_expr(a0) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::WasiPreopenRootDirEscape,
                                detail: format!(
                                    "`{callee}({})` exposes broad or sensitive host filesystem directory to WASI.",
                                    compact_expr_snippet(a0)
                                ),
                                witness: "WASI guest escapes sandbox directory and accesses arbitrary host files.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 9. `async-graphql` `Schema::new(...)` (skips builder limits) / multi-statement `Schema::build(...)` (`WARD-ASYNCGQLDEPTH-260`)
            if matches!(callee.as_str(), "async_graphql::Schema::new" | "Schema::new")
                && ec.args.len() == 3
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::AsyncGraphqlMissingDepthOrComplexityLimit,
                        detail: format!("`{callee}(...)` constructs an `async-graphql` schema without depth or complexity limits."),
                        witness: "Deeply nested GraphQL query triggers exponential resolver CPU/memory exhaustion.".into(),
                        span: span.clone(),
                    },
                );
            }
            if matches!(
                callee.as_str(),
                "async_graphql::Schema::build"
                    | "async_graphql::dynamic::Schema::build"
                    | "Schema::build"
            ) {
                self.saw_async_graphql_build = Some(span.clone());
            }
            // 10. `async-graphql` GraphiQL / Playground exposed in production (`WARD-ASYNCGQLINTRO-261`)
            if matches!(
                callee.as_str(),
                "GraphiQLSource::build"
                    | "async_graphql::http::GraphiQLSource::build"
                    | "playground_source"
                    | "async_graphql::http::playground_source"
                    | "GraphQLPlaygroundConfig::new"
                    | "async_graphql::http::GraphQLPlaygroundConfig::new"
                    | "apollo_sandbox_source"
                    | "graphiql_source"
            ) && !self.in_dev_cfg_guard
            {
                self.saw_async_graphql_introspection =
                    Some((format!("`{callee}()` GraphQL IDE/introspection"), span.clone()));
            }
            // 11. Tonic Server::builder / tonic_reflection::server::Builder::configure (`WARD-TONICMAXSIZE-262`, `WARD-TONICREFLECT-263`)
            if matches!(
                callee.as_str(),
                "tonic::transport::Server::builder" | "Server::builder"
            ) {
                self.saw_tonic_server_builder = true;
            }
            if matches!(
                callee.as_str(),
                "tonic_reflection::server::Builder::configure"
                    | "tonic_reflection::server::v1::Builder::configure"
                    | "tonic_reflection::server::v1alpha::Builder::configure"
            ) && !self.in_dev_cfg_guard
            {
                self.saw_tonic_reflection_build = Some(span.clone());
            }
            if matches!(
                callee.as_str(),
                "InterceptedService::new" | "tonic::service::interceptor::InterceptedService::new"
            ) {
                self.saw_tonic_reflection_auth = true;
            }
            // 12. AWS S3 `PresigningConfig::expires_in(dur)` > 24h (`WARD-S3PRESIGN-266`)
            if matches!(
                callee.as_str(),
                "PresigningConfig::expires_in"
                    | "aws_sdk_s3::presigning::PresigningConfig::expires_in"
                    | "presigning::PresigningConfig::expires_in"
            ) {
                if let Some(secs) = ec.args.first().and_then(expr_duration_secs) {
                    if secs > 86_400 {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::AwsS3PresignedUrlExcessiveExpiry,
                                detail: format!("`{callee}` sets S3 presigned URL lifetime to `{secs}s` (> 86,400s / 24h maximum)."),
                                witness: "Excessive presigned URL TTL leaves leaked S3 object URLs exploitable for days.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 13. `ManuallyDrop::drop` double-drop / drop-after-take (`WARD-MANDROP-271`)
            if matches!(
                callee.as_str(),
                "ManuallyDrop::drop"
                    | "std::mem::ManuallyDrop::drop"
                    | "core::mem::ManuallyDrop::drop"
            ) {
                if let Some(target_var) = ec.args.first().and_then(extract_ref_or_ident) {
                    if self.manually_drop_consumed.contains(&target_var)
                        || !self.manually_drop_dropped.insert(target_var.clone())
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::ManuallyDropDoubleDropOrLeak,
                                detail: format!(
                                    "`ManuallyDrop::drop(&mut {target_var})` drops `{target_var}` more than once or after `take`/`into_inner`."
                                ),
                                witness: format!(
                                    "Duplicate drop of `{target_var}` causes immediate double-free heap corruption (UB)."
                                ),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            if matches!(
                callee.as_str(),
                "ManuallyDrop::take"
                    | "std::mem::ManuallyDrop::take"
                    | "core::mem::ManuallyDrop::take"
                    | "ManuallyDrop::into_inner"
                    | "std::mem::ManuallyDrop::into_inner"
                    | "core::mem::ManuallyDrop::into_inner"
            ) {
                if let Some(target_var) = ec.args.first().and_then(extract_ref_or_ident) {
                    if self.manually_drop_dropped.contains(&target_var) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::ManuallyDropDoubleDropOrLeak,
                                detail: format!(
                                    "`{callee}` reads `{target_var}` after `ManuallyDrop::drop` already dropped it (use-after-free + double-free UB)."
                                ),
                                witness: format!(
                                    "Accessing already-dropped `ManuallyDrop` value `{target_var}` is instant Rust UB."
                                ),
                                span: span.clone(),
                            },
                        );
                    }
                    self.manually_drop_consumed.insert(target_var);
                }
            }
            // 14. `Box::from_raw`/`Arc::from_raw`/`Rc::from_raw` on borrowed/shared pointer (`WARD-FROMRAWDF-272`)
            if matches!(
                callee.as_str(),
                "Arc::increment_strong_count"
                    | "std::sync::Arc::increment_strong_count"
                    | "Rc::increment_strong_count"
                    | "std::rc::Rc::increment_strong_count"
            ) {
                for v in &all_arg_vars {
                    self.borrowed_raw_ptrs.remove(v);
                }
            }
            if matches!(
                callee.as_str(),
                "Box::from_raw"
                    | "std::boxed::Box::from_raw"
                    | "Arc::from_raw"
                    | "std::sync::Arc::from_raw"
                    | "Rc::from_raw"
                    | "std::rc::Rc::from_raw"
            ) {
                if let Some(a0) = ec.args.first() {
                    let a0_l = compact_expr_snippet(a0).to_ascii_lowercase();
                    let inline_borrowed = !a0_l.contains("into_raw(")
                        && (a0_l.contains("arc::as_ptr(")
                            || a0_l.contains("rc::as_ptr(")
                            || a0_l.contains("box::as_ref(")
                            || expr_is_ref_cast_to_raw_ptr(a0));
                    let tracked_borrowed = expr_single_ident(a0)
                        .map(|id| self.borrowed_raw_ptrs.contains(&id))
                        .unwrap_or(false);
                    if inline_borrowed || tracked_borrowed {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::BoxOrArcFromRawDoubleFree,
                                detail: format!(
                                    "`{callee}({})` reclaims ownership from a borrowed/shared pointer not produced by `into_raw()`.",
                                    compact_expr_snippet(a0)
                                ),
                                witness: "Both original owner and reconstructed smart pointer free the same allocation (double-free UB).".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 15. `ptr::copy_nonoverlapping(src, dst, count)` overlapping same base buffer (`WARD-COPYOVERLAP-275`)
            if matches!(
                callee.as_str(),
                "ptr::copy_nonoverlapping"
                    | "std::ptr::copy_nonoverlapping"
                    | "core::ptr::copy_nonoverlapping"
                    | "copy_nonoverlapping"
            ) && ec.args.len() >= 3
            {
                let src_orig = extract_ptr_buffer_origin(&ec.args[0], &self.ptr_base_origin);
                let dst_orig = extract_ptr_buffer_origin(&ec.args[1], &self.ptr_base_origin);
                if let (Some(sb), Some(db)) = (src_orig, dst_orig) {
                    if sb == db && !copy_nonoverlapping_proven_disjoint(&ec.args[0], &ec.args[1], &ec.args[2]) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::PtrCopyNonoverlappingOverlapUb,
                                detail: format!(
                                    "`{callee}` copies between source and destination derived from the same buffer `{sb}`."
                                ),
                                witness: "Overlapping `copy_nonoverlapping` violates LLVM `noalias` memcpy contract (UB); use `ptr::copy` or `copy_within`.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 16. `mem::forget(guard)` on `MutexGuard`/`RwLockGuard` permanent deadlock (`WARD-FORGETGUARD-276`)
            if matches!(
                callee.as_str(),
                "mem::forget"
                    | "std::mem::forget"
                    | "core::mem::forget"
                    | "forget"
                    | "ManuallyDrop::new"
                    | "std::mem::ManuallyDrop::new"
                    | "core::mem::ManuallyDrop::new"
            ) {
                if let Some(a0) = ec.args.first() {
                    let is_inline_lock = expr_returns_any_lock_guard(a0);
                    let is_tracked_lock = expr_single_ident(a0)
                        .map(|id| {
                            self.lock_guard_vars.contains(&id)
                                || self.var_types.get(&id).is_some_and(|t| {
                                    t.contains("MutexGuard")
                                        || t.contains("RwLockReadGuard")
                                        || t.contains("RwLockWriteGuard")
                                        || t.contains("OwnedMutexGuard")
                                })
                        })
                        .unwrap_or(false);
                    if is_inline_lock || is_tracked_lock {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::MemForgetMutexGuardDeadlock,
                                detail: format!(
                                    "`{callee}({})` leaks lock guard without releasing the underlying mutex/rwlock.",
                                    compact_expr_snippet(a0)
                                ),
                                witness: "The lock remains permanently held for the lifetime of the process, deadlocking all waiters.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 17. `std::hint::unreachable_unchecked()` inside tainted branch (`WARD-UNCHECKEDUB-274`)
            if matches!(
                callee.as_str(),
                "unreachable_unchecked"
                    | "hint::unreachable_unchecked"
                    | "std::hint::unreachable_unchecked"
                    | "core::hint::unreachable_unchecked"
            ) {
                let active_branch_vars: Vec<String> = self
                    .branch_taint_vars
                    .iter()
                    .flatten()
                    .cloned()
                    .collect();
                if !active_branch_vars.is_empty() {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::NonZeroOrUnreachableUncheckedTainted,
                            sink_name: format!("{callee}()"),
                            arg_vars: active_branch_vars,
                            statically_safe_reason: None,
                            span: span.clone(),
                        },
                    );
                }
            }
            // 18. `std::str::from_utf8_unchecked` on raw untrusted file/socket bytes (`WARD-UTF8UNCHECKED-273`)
            if matches!(
                callee.as_str(),
                "std::str::from_utf8_unchecked"
                    | "core::str::from_utf8_unchecked"
                    | "str::from_utf8_unchecked"
                    | "std::str::from_utf8_unchecked_mut"
                    | "core::str::from_utf8_unchecked_mut"
                    | "str::from_utf8_unchecked_mut"
                    | "String::from_utf8_unchecked"
                    | "std::string::String::from_utf8_unchecked"
                    | "alloc::string::String::from_utf8_unchecked"
            ) {
                if let Some(a0) = ec.args.first() {
                    let ids = collect_expr_idents(a0);
                    if ids.iter().any(|v| self.raw_untrusted_byte_vars.contains(v)) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::StrFromUtf8UncheckedUntrusted,
                                detail: format!(
                                    "`{callee}({})` skips UTF-8 validation on raw file/network byte buffer.",
                                    compact_expr_snippet(a0)
                                ),
                                witness: "Invalid UTF-8 bytes violate Rust `&str`/`String` invariants (instant UB).".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 19. Mark bytes validated when checked via `str::from_utf8` / `simdutf8`
            if matches!(
                callee.as_str(),
                "str::from_utf8"
                    | "std::str::from_utf8"
                    | "core::str::from_utf8"
                    | "String::from_utf8"
                    | "simdutf8::basic::from_utf8"
                    | "simdutf8::compat::from_utf8"
            ) {
                for v in &all_arg_vars {
                    self.raw_untrusted_byte_vars.remove(v);
                }
            }
            // 20. Model weight download via `reqwest::get` / `ureq::get` / `FileSource::Remote` (`WARD-MODELHASH-280`)
            if matches!(
                callee.as_str(),
                "reqwest::get"
                    | "ureq::get"
                    | "kalosm::language::FileSource::Remote"
                    | "kalosm_common::FileSource::Remote"
                    | "hf_hub::api::sync::ApiRepo::get"
                    | "hf_hub::api::tokio::ApiRepo::get"
            ) {
                if let Some(a0) = ec.args.first() {
                    let u_full = extract_full_str_or_snippet(a0);
                    let u_txt = u_full.to_ascii_lowercase();
                    if is_model_weight_url_or_filename(&u_txt) {
                        if u_txt.contains("http://")
                            && !u_txt.contains("http://localhost")
                            && !u_txt.contains("http://127.0.0.1")
                        {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::UnvalidatedModelWeightDownload,
                                    detail: format!(
                                        "`{callee}` downloads ML model weights over cleartext HTTP (`{u_full}`)."
                                    ),
                                    witness: "Active MitM can replace downloaded `.gguf`/`.safetensors`/`.onnx` model weights.".into(),
                                    span: span.clone(),
                                },
                            );
                        } else if u_txt.contains("https://") {
                            self.saw_model_weight_download = Some((u_full, span.clone()));
                        }
                    }
                }
            }
            // Track digest verification for model weight downloads (`WARD-MODELHASH-280`)
            if callee.contains("Sha256")
                || callee.contains("sha256")
                || callee.contains("blake3")
                || callee.to_ascii_lowercase().contains("verify_hash")
                || callee.to_ascii_lowercase().contains("verify_digest")
                || callee.to_ascii_lowercase().contains("verify_checksum")
            {
                self.saw_model_digest_verify = true;
            }
            // Track Lua `StdLib::NONE` sandbox configuration (`WARD-AGENTEVAL-278`)
            if ec.args.iter().any(|a| {
                compact_expr_snippet(a)
                    .to_ascii_lowercase()
                    .contains("stdlib::none")
            }) {
                self.saw_script_sandbox_limit = true;
            }
            // === Phase 8 (WARD-282..WARD-320) Call-Level Rules ===
            // 1. Scan credential-capable call arguments for hardcoded AI/LLM/agent platform API key literals (`WARD-AGENTKEY-286`)
            if is_credential_capable_callee(&callee) {
                for arg_expr in &ec.args {
                    if let Expr::Lit(ExprLit {
                        lit: Lit::Str(ls), ..
                    }) = peel_parens_refs(arg_expr)
                    {
                        let raw_lit = ls.value();
                        let stripped_lit = raw_lit
                            .strip_prefix("Bearer ")
                            .or_else(|| raw_lit.strip_prefix("bearer "))
                            .unwrap_or(&raw_lit);
                        if let Some(agent_provider) = detect_agent_platform_key_literal(stripped_lit)
                        {
                            let preview = safe_ascii_prefix(stripped_lit, 10);
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::HardcodedAgentPlatformKey,
                                    detail: format!(
                                        "Hardcoded {agent_provider} credential passed to `{callee}`."
                                    ),
                                    witness: format!(
                                        "Literal `{preview}...` embedded in `{callee}` call."
                                    ),
                                    span: self.span_of(ls),
                                },
                            );
                        }
                    }
                }
            }
            // 2. Unbounded stdio/SSE JSON-RPC stream deserialization (`WARD-MCPRPCSIZE-288`)
            if self.is_mcp_jsonrpc_ctx
                && matches!(
                    callee.as_str(),
                    "serde_json::from_reader"
                        | "serde_json::Deserializer::from_reader"
                        | "Deserializer::from_reader"
                )
            {
                if let Some(a0) = ec.args.first() {
                    let a0_s = compact_expr_snippet(a0).to_ascii_lowercase();
                    if (a0_s.contains("stdin") || a0_s.contains("reader") || a0_s.contains("stream"))
                        && !a0_s.contains(".take(")
                    {
                        self.saw_unbounded_jsonrpc_read = Some((callee.clone(), span.clone()));
                    }
                }
            }
            // 3. AI agent / MCP tool subprocess spawn tracking (`WARD-AGENTSANDBOX-297`)
            if (self.is_mcp_tool
                || self.is_mcp_jsonrpc_handler
                || self.fn_name.to_ascii_lowercase().starts_with("agent_tool_")
                || self.fn_name.to_ascii_lowercase().contains("execute_agent_tool"))
                && matches!(
                    callee.as_str(),
                    "Command::new"
                        | "std::process::Command::new"
                        | "tokio::process::Command::new"
                        | "async_process::Command::new"
                )
            {
                self.saw_agent_subprocess_spawn = Some((callee.clone(), span.clone()));
            }
            // 4. Unverified JWT payload deserialization (`WARD-JWTCLAIMS-299`) & valid signature verification tracking
            if matches!(
                callee.as_str(),
                "jsonwebtoken::decode"
                    | "jwt::VerifyWithKey::verify_with_key"
                    | "jwt_simple::prelude::HS256Key::verify_token"
                    | "jwt_simple::prelude::RS256PublicKey::verify_token"
                    | "jwt_simple::prelude::Ed25519PublicKey::verify_token"
            ) {
                self.saw_jwt_sig_verify = true;
            }
            if matches!(
                callee.as_str(),
                "serde_json::from_slice" | "serde_json::from_str"
            ) {
                if let Some(a0) = ec.args.first() {
                    let ids = collect_expr_idents(a0);
                    if ids.iter().any(|v| self.jwt_b64_decoded_vars.contains(v)) {
                        self.saw_unverified_jwt_claims_decode =
                            Some((format!("base64 JWT payload -> {callee}"), span.clone()));
                    }
                }
            }
            // 5. Fast unsalted digest or SHA-1/MD5 PBKDF2 on password (`WARD-PWFASTHASH-300`)
            if matches!(
                callee.as_str(),
                "Md5::digest"
                    | "md5::Md5::digest"
                    | "md5::compute"
                    | "Md4::digest"
                    | "md4::Md4::digest"
                    | "Sha1::digest"
                    | "sha1::Sha1::digest"
                    | "Sha256::digest"
                    | "sha2::Sha256::digest"
                    | "Sha384::digest"
                    | "sha2::Sha384::digest"
                    | "Sha512::digest"
                    | "sha2::Sha512::digest"
                    | "blake3::hash"
            ) {
                if let Some(a0) = ec.args.first() {
                    let arg_l = compact_expr_snippet(a0).to_ascii_lowercase();
                    if is_explicit_password_expr(&arg_l) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::UnsaltedFastHashOnPassword,
                                detail: format!(
                                    "Password hashed directly with fast unsalted digest `{callee}({})`.",
                                    compact_expr_snippet(a0)
                                ),
                                witness: "Single-pass fast digest enables multi-GH/s GPU password cracking.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 6. Predictable `env::temp_dir().join(...)` non-atomic file creation TOCTOU (`WARD-TMPTOCTOU-301`)
            if matches!(
                callee.as_str(),
                "fs::write"
                    | "std::fs::write"
                    | "tokio::fs::write"
                    | "File::create"
                    | "std::fs::File::create"
                    | "tokio::fs::File::create"
            ) {
                if let Some(a0) = ec.args.first() {
                    let a0_l = compact_expr_snippet(a0).to_ascii_lowercase();
                    let inline_pred_tmp = (a0_l.contains("temp_dir().join(")
                        || a0_l.contains("env::temp_dir().join("))
                        && !a0_l.contains("uuid")
                        && !a0_l.contains("rand");
                    let tracked_pred_tmp = collect_expr_idents(a0)
                        .iter()
                        .any(|v| self.predictable_temp_path_vars.contains(v));
                    if inline_pred_tmp || tracked_pred_tmp {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::TempFileNonAtomicCreationToctou,
                                detail: format!(
                                    "`{callee}({})` creates predictable temp file without `create_new(true)` or `NamedTempFile`.",
                                    compact_expr_snippet(a0)
                                ),
                                witness: "Local attacker pre-creates a symlink at the predictable temp path to overwrite arbitrary files.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 7. `CStr::from_ptr` on null, nullable FFI return or unchecked safe/extern-C raw ptr (`WARD-CSTRPTR-304`)
            if matches!(
                callee.as_str(),
                "CStr::from_ptr" | "std::ffi::CStr::from_ptr" | "core::ffi::CStr::from_ptr"
            ) {
                if let Some(a0) = ec.args.first() {
                    let a0_l = compact_expr_snippet(a0).to_ascii_lowercase();
                    let is_null_lit = a0_l.contains("ptr::null(")
                        || a0_l.contains("ptr::null_mut(")
                        || a0_l.starts_with("0 as *");
                    let is_nullable_call = expr_is_nullable_c_str_call(a0)
                        || expr_single_ident(a0).is_some_and(|id| {
                            self.nullable_c_str_ptrs.contains(&id)
                                && !self.checked_nonnull_ptrs.contains(&id)
                        });
                    let is_unchecked_ffi_boundary = self.is_extern_c
                        && expr_single_ident(a0).is_some_and(|id| {
                            self.raw_ptr_params.contains(&id)
                                && !self.checked_nonnull_ptrs.contains(&id)
                        });
                    if is_null_lit || is_nullable_call || is_unchecked_ffi_boundary {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::CStrFromPtrUnboundedOrNullUb,
                                detail: format!(
                                    "`{callee}({})` dereferences nullable or unvalidated C pointer without `.is_null()` check.",
                                    compact_expr_snippet(a0)
                                ),
                                witness: "Null or unterminated C string pointer passed to `CStr::from_ptr` causes immediate UB.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 8. `slice::from_raw_parts_mut` on null, unaligned cast or unchecked safe/extern-C raw ptr (`WARD-RAWPARTSMUT-305`)
            if matches!(
                callee.as_str(),
                "slice::from_raw_parts_mut"
                    | "std::slice::from_raw_parts_mut"
                    | "core::slice::from_raw_parts_mut"
            ) {
                if let Some(a0) = ec.args.first() {
                    let a0_l = compact_expr_snippet(a0).to_ascii_lowercase();
                    let is_null_lit = a0_l.contains("ptr::null_mut(")
                        || a0_l.contains("ptr::null(")
                        || a0_l.starts_with("0 as *");
                    let is_unchecked_boundary = self.is_extern_c
                        && expr_single_ident(a0).is_some_and(|id| {
                            self.raw_ptr_params.contains(&id)
                                && !self.checked_nonnull_ptrs.contains(&id)
                        });
                    let is_unaligned_byte_cast = expr_is_unaligned_wide_ptr_cast(a0);
                    if is_null_lit || is_unchecked_boundary || is_unaligned_byte_cast {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::FromRawPartsMutNullOrUnalignedUb,
                                detail: format!(
                                    "`{callee}({})` constructs mutable slice from null, unguarded FFI or misaligned pointer.",
                                    compact_expr_snippet(a0)
                                ),
                                witness: "Null or misaligned `*mut T` in `slice::from_raw_parts_mut` violates Rust slice invariants (instant UB).".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 9. `CorsLayer::very_permissive()` (`WARD-CORSMIRROR-306`)
            if !matches!(self.fn_name.as_str(), "permissive" | "very_permissive")
                && matches!(
                    callee.as_str(),
                    "CorsLayer::very_permissive" | "tower_http::cors::CorsLayer::very_permissive"
                )
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::CorsOriginReflectionWithCredentials,
                        detail: format!("`{callee}()` mirrors the caller's `Origin` header and enables `Access-Control-Allow-Credentials: true`."),
                        witness: "Any malicious website can perform credentialed cross-origin requests and read private responses.".into(),
                        span: span.clone(),
                    },
                );
            }
            // 10. Unbounded `tokio::task::spawn_blocking` inside async handler loop (`WARD-TOKIOBLOCKING-311`)
            if self.is_handler_like
                && self.in_loop
                && !self.saw_semaphore_or_joinset
                && matches!(
                    callee.as_str(),
                    "tokio::task::spawn_blocking" | "task::spawn_blocking" | "spawn_blocking"
                )
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::UnboundedSpawnBlockingInLoop,
                        detail: format!("`{callee}` spawned inside request handler loop without a `Semaphore` concurrency bound."),
                        witness: "Single large request spawns hundreds of blocking tasks and starves Tokio's blocking thread pool.".into(),
                        span: span.clone(),
                    },
                );
            }
            // 11. Direct AWS IMDSv1 `http://169.254.169.254/latest/meta-data` call (`WARD-IMDSV1-314`)
            if matches!(callee.as_str(), "reqwest::get" | "ureq::get") {
                if let Some(a0) = ec.args.first() {
                    if let Some(lit_u) = extract_str_lit_from_expr(a0) {
                        let ul = lit_u.to_ascii_lowercase();
                        if ul.starts_with("http://169.254.169.254/latest/meta-data")
                            || ul.starts_with("http://169.254.169.254/latest/user-data")
                        {
                            self.saw_imdsv1_fetch = Some((lit_u, span.clone()));
                        }
                    }
                }
            }
            // 12. Tonic gRPC `Endpoint::from_static("http://remote...")` cleartext remote channel (`WARD-GRPCTLS-316`)
            if matches!(
                callee.as_str(),
                "Endpoint::from_static"
                    | "tonic::transport::Endpoint::from_static"
                    | "Channel::from_static"
                    | "tonic::transport::Channel::from_static"
                    | "Endpoint::from_shared"
                    | "tonic::transport::Endpoint::from_shared"
                    | "Channel::from_shared"
                    | "tonic::transport::Channel::from_shared"
            ) {
                if let Some(a0) = ec.args.first() {
                    if let Some(lit_u) = extract_str_lit_from_expr(a0) {
                        if is_cleartext_remote_grpc_endpoint(&lit_u) {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::TonicClientCleartextRemoteEndpoint,
                                    detail: format!(
                                        "`{callee}(\"{lit_u}\")` connects to remote gRPC host over unencrypted HTTP/2."
                                    ),
                                    witness: "Cleartext gRPC channel exposes protobuf messages and `authorization` metadata in transit.".into(),
                                    span: span.clone(),
                                },
                            );
                        }
                    }
                }
            }
            // 13. Cross-allocator mismatch: `libc::malloc`/`strdup` freed via `Box::from_raw` / `Vec::from_raw_parts` / `String::from_raw_parts` (`WARD-ALLOCMISMATCH-320`)
            if matches!(
                callee.as_str(),
                "Box::from_raw"
                    | "std::boxed::Box::from_raw"
                    | "Vec::from_raw_parts"
                    | "std::vec::Vec::from_raw_parts"
                    | "String::from_raw_parts"
                    | "std::string::String::from_raw_parts"
                    | "Arc::from_raw"
                    | "std::sync::Arc::from_raw"
            ) {
                if let Some(a0) = ec.args.first() {
                    let is_inline_c = expr_is_c_allocator_call(a0);
                    let is_tracked_c = expr_single_ident(peel_casts_and_parens(a0))
                        .is_some_and(|id| self.c_malloc_ptrs.contains(&id));
                    if is_inline_c || is_tracked_c {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::FfiCAllocatorFreedByRustBoxOrVec,
                                detail: format!(
                                    "`{callee}({})` transfers a C `libc::malloc`/`strdup` pointer into Rust's `GlobalAlloc`.",
                                    compact_expr_snippet(a0)
                                ),
                                witness: "Deallocating C `malloc` memory via Rust's global allocator (`jemalloc`/`mimalloc`/size-classed free) causes heap corruption UB.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 14. Prompt template format-string injection (`WARD-PROMPTFMT-287`) & Bincode/XML/YAML bombs (`WARD-307`, `WARD-308`)
            if matches!(
                callee.as_str(),
                "strfmt::strfmt"
                    | "strfmt"
                    | "PromptTemplate::new"
                    | "PromptTemplate::from_template"
                    | "ChatPromptTemplate::from_template"
                    | "langchain_rust::prompt::PromptTemplate::new"
            ) {
                if let Some(a0) = ec.args.first() {
                    if !expr_is_string_literal(a0) {
                        let ids = collect_expr_idents(a0);
                        if !ids.is_empty() {
                            self.push_stmt(
                                cur,
                                IrStmt::Sink {
                                    rule: RuleId::PromptTemplateFormatInjection,
                                    sink_name: callee.clone(),
                                    arg_vars: ids,
                                    statically_safe_reason: None,
                                    span: span.clone(),
                                },
                            );
                        }
                    }
                }
            }
            if matches!(
                callee.as_str(),
                "bincode::deserialize"
                    | "bincode::deserialize_from"
                    | "bincode::decode_from_slice"
                    | "bincode::serde::decode_from_slice"
                    | "bincode::decode_from_std_read"
                    | "bincode::serde::decode_from_std_read"
            ) {
                let has_limit = ec
                    .args
                    .get(1)
                    .is_some_and(|cfg_arg| compact_expr_snippet(cfg_arg).contains("with_limit"));
                if !has_limit {
                    if let Some(a0) = ec.args.first() {
                        let ids = collect_expr_idents(a0);
                        if !ids.is_empty() {
                            self.push_stmt(
                                cur,
                                IrStmt::Sink {
                                    rule: RuleId::BincodeLengthPrefixAllocBomb,
                                    sink_name: callee.clone(),
                                    arg_vars: ids,
                                    statically_safe_reason: None,
                                    span: span.clone(),
                                },
                            );
                        }
                    }
                }
            }
            if matches!(
                callee.as_str(),
                "serde_yaml::from_reader"
                    | "serde_yaml::from_slice"
                    | "serde_yaml::from_str"
                    | "serde_yml::from_reader"
                    | "serde_yml::from_slice"
                    | "yaml_rust::YamlLoader::load_from_str"
                    | "yaml_rust2::YamlLoader::load_from_str"
                    | "xmltree::Element::parse"
                    | "quick_xml::de::from_reader"
                    | "quick_xml::de::from_str"
                    | "serde_xml_rs::from_reader"
            ) {
                if let Some(a0) = ec.args.first() {
                    let a0_s = compact_expr_snippet(a0);
                    if !expr_is_string_literal(a0) && !a0_s.contains(".take(") {
                        let ids = collect_expr_idents(a0);
                        if !ids.is_empty() {
                            self.push_stmt(
                                cur,
                                IrStmt::Sink {
                                    rule: RuleId::XmlOrYamlEntityAndAliasBomb,
                                    sink_name: callee.clone(),
                                    arg_vars: ids,
                                    statically_safe_reason: None,
                                    span: span.clone(),
                                },
                            );
                        }
                    }
                }
            }
            // Consume any `ManuallyDrop` variable moved into a function call (`WARD-MANDROP-271`)
            if !callee.contains("ManuallyDrop::") {
                for v in &all_arg_vars {
                    self.manually_drop_consumed.insert(v.clone());
                }
            }
            // Web framework body limit disabled (`WARD-WEBLIMIT-202`)
            if matches!(
                callee.as_str(),
                "warp::body::content_length_limit"
                    | "poem::middleware::SizeLimit::new"
                    | "SizeLimit::new"
                    | "salvo::size_limiter::max_size"
                    | "max_size"
                    | "actix_web::web::PayloadConfig::new"
                    | "PayloadConfig::new"
            ) {
                if let Some(a0) = ec.args.first() {
                    let s = compact_expr_snippet(a0);
                    if s.contains("u64::MAX")
                        || s.contains("usize::MAX")
                        || s.contains("ByteUnit::max_value")
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::WebFrameworkBodyLimitDisabled,
                                detail: format!("`{callee}({s})` disables or unbounds HTTP request body size limit."),
                                witness: "Unbounded request payload limit enables single-request OOM DoS.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // Salvo permissive CORS constructor (`WARD-WEBCORS-203`)
            if matches!(
                callee.as_str(),
                "salvo::cors::Cors::permissive" | "Cors::permissive"
            ) {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::WebFrameworkWildcardCors,
                        detail: format!("`{callee}()` permits arbitrary cross-origin requests."),
                        witness: "Wildcard CORS permits any external website to call protected endpoints.".into(),
                        span: span.clone(),
                    },
                );
            }
            // Static file middleware mounting root / workspace / parent directory (`WARD-STATICROOT-205`)
            if matches!(
                callee.as_str(),
                "ServeDir::new"
                    | "tower_http::services::ServeDir::new"
                    | "FileServer::from"
                    | "rocket::fs::FileServer::from"
                    | "warp::fs::dir"
                    | "StaticDir::new"
                    | "salvo::serve_static::StaticDir::new"
                    | "StaticFilesEndpoint::new"
                    | "poem::endpoint::StaticFilesEndpoint::new"
                    | "actix_files::Files::new"
            ) {
                let path_idx = if callee == "actix_files::Files::new" { 1 } else { 0 };
                if let Some(arg) = ec.args.get(path_idx) {
                    if let Some(bad_dir) = extract_dangerous_static_root(arg) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::WebStaticDirRootExposure,
                                detail: format!("`{callee}` mounts sensitive directory `\"{bad_dir}\"` over HTTP."),
                                witness: "Clients can download `/.env`, `/.git/config`, `Cargo.toml` or host system files.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // Cleartext remote AMQP (`amqp://`) (`WARD-AMQPTLS-215`) & Redis (`redis://`) (`WARD-REDISTLS-216`)
            if matches!(
                callee.as_str(),
                "lapin::Connection::connect" | "Connection::connect"
            ) {
                if let Some(Expr::Lit(ExprLit {
                    lit: Lit::Str(ls), ..
                })) = ec.args.first()
                {
                    if is_remote_host_uri(&ls.value(), "amqp://") {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::AmqpUnencryptedBrokerConnection,
                                detail: format!("`{callee}` connects to remote AMQP broker over cleartext `amqp://`."),
                                witness: "Broker credentials and queue payloads traverse the network unencrypted.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            if matches!(
                callee.as_str(),
                "redis::Client::open"
                    | "deadpool_redis::Config::from_url"
                    | "fred::types::RedisConfig::from_url"
                    | "bb8_redis::RedisConnectionManager::new"
            ) {
                if let Some(Expr::Lit(ExprLit {
                    lit: Lit::Str(ls), ..
                })) = ec.args.first()
                {
                    if is_remote_host_uri(&ls.value(), "redis://") {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::RedisCleartextRemoteConnection,
                                detail: format!("`{callee}` connects to remote Redis server over cleartext `redis://` instead of `rediss://`."),
                                witness: "Redis AUTH credentials and cached session payloads are exposed in plaintext.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // Hardcoded live API key literal in AI SDK constructor (`WARD-AISDKKEY-240`)
            if matches!(
                callee.as_str(),
                "rig::providers::openai::Client::new"
                    | "rig::providers::anthropic::Client::new"
                    | "rig::providers::xai::Client::new"
                    | "rig::providers::cohere::Client::new"
                    | "rig::providers::gemini::Client::new"
                    | "rig::providers::deepseek::Client::new"
                    | "rig::providers::groq::Client::new"
                    | "rig::providers::mistral::Client::new"
                    | "rig::providers::perplexity::Client::new"
                    | "anthropic_sdk::Client::new"
                    | "clust::Client::from_api_key"
                    | "async_openai::Client::with_api_key"
                    | "openai_api_rs::v1::api::OpenAIClient::new"
            ) {
                if let Some(Expr::Lit(ExprLit {
                    lit: Lit::Str(ls), ..
                })) = ec.args.first()
                {
                    if self.registry.is_likely_live_api_key_literal(&ls.value()) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::AiSdkHardcodedApiKeyLiteral,
                                detail: format!("Hardcoded live API key literal passed directly to `{callee}()`."),
                                witness: "Committed AI provider API key leaks model quota and tenant access.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // Track `NonNull::new(ptr)` as null-checked pointer
            if matches!(callee.as_str(), "NonNull::new" | "std::ptr::NonNull::new" | "core::ptr::NonNull::new") {
                for v in &all_arg_vars {
                    self.checked_nonnull_ptrs.insert(v.clone());
                }
            }
            if cl.contains("ziparchive::new") || cl.contains("zip::ziparchive") {
                self.saw_zip_archive_ctx = true;
            }
            if matches!(callee.as_str(), "io::copy" | "std::io::copy") {
                let a0_l = ec
                    .args
                    .first()
                    .map(|a| compact_expr_snippet(a).to_ascii_lowercase())
                    .unwrap_or_default();
                if self.saw_zip_archive_ctx && !a0_l.contains(".take(") {
                    self.saw_zip_io_copy = true;
                }
            }
            // Weak ECDSA curve / 1024-bit DH group (`WARD-WEAKCURVE-194`)
            if cl.contains("p192::")
                || cl.contains("secp112r1")
                || cl.contains("dh::get_1024_160")
                || cl.contains("dh::get_512")
                || cl.contains("modp1024")
                || cl.contains("modp768")
                || cl.contains("x9_62_prime192v1")
                || ec.args.iter().any(|a| {
                    let s = compact_expr_snippet(a).to_ascii_lowercase();
                    s.contains("secp112r1") || s.contains("prime192v1") || s.contains("modp1024")
                })
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::WeakEcdsaOrDhGroup,
                        detail: format!("Weak elliptic curve or Diffie-Hellman group used in `{callee}`."),
                        witness: "Curve < 224 bits or 1024-bit DH group is vulnerable to practical discrete-log attacks.".into(),
                        span: span.clone(),
                    },
                );
            }
            // Catastrophic backtracking regex literal in non-linear engine (`WARD-REDOSLIT-171`)
            if matches!(
                callee.as_str(),
                "fancy_regex::Regex::new"
                    | "fancy_regex::RegexBuilder::new"
                    | "pcre2::bytes::Regex::new"
                    | "pcre2::bytes::RegexBuilder::new"
                    | "onig::Regex::new"
                    | "regress::Regex::new"
            ) {
                if let Some(Expr::Lit(ExprLit {
                    lit: Lit::Str(ls), ..
                })) = ec.args.first()
                {
                    if regex_literal_is_catastrophic(&ls.value()) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::CatastrophicRegexLiteral,
                                detail: format!("Backtracking regex engine `{callee}` compiles catastrophic nested-quantifier pattern `{}`.", ls.value()),
                                witness: "Crafted non-matching input triggers exponential O(2^n) backtracking CPU DoS.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // Unbounded C buffer copy FFI functions (`WARD-FFICOPY-179`)
            if matches!(
                callee.as_str(),
                "libc::strcpy"
                    | "libc::strcat"
                    | "libc::sprintf"
                    | "libc::vsprintf"
                    | "libc::gets"
                    | "libc::scanf"
                    | "libc::sscanf"
                    | "libc::fscanf"
                    | "libc::wcscpy"
                    | "libc::wcscat"
                    | "libc::stpcpy"
                    | "libc::getwd"
                    | "windows_sys::Win32::Globalization::lstrcpyA"
                    | "windows_sys::Win32::Globalization::lstrcpyW"
                    | "windows_sys::Win32::Globalization::lstrcatA"
                    | "windows_sys::Win32::Globalization::lstrcatW"
            ) {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::FfiUncheckedBufferCopy,
                        detail: format!("Unbounded C buffer function `{callee}` has no destination length parameter."),
                        witness: "Source buffer longer than destination overflows stack or heap memory (CWE-120).".into(),
                        span: span.clone(),
                    },
                );
                return cur;
            }
            // Zero-sized global allocation UB (`WARD-ALLOCZERO-180`)
            if matches!(
                callee.as_str(),
                "alloc"
                    | "std::alloc::alloc"
                    | "alloc::alloc::alloc"
                    | "alloc_zeroed"
                    | "std::alloc::alloc_zeroed"
                    | "alloc::alloc::alloc_zeroed"
            ) {
                if let Some(a0) = ec.args.first() {
                    let a0_ids = collect_expr_idents(a0);
                    if expr_is_zero_size_layout(a0)
                        || a0_ids.iter().any(|v| self.zero_size_layouts.contains(v))
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::ZeroSizeGlobalAllocUb,
                                detail: format!("`{callee}()` invoked with a zero-sized `Layout` (instant Rust global allocator UB)."),
                                witness: "`GlobalAlloc::alloc` explicitly forbids `layout.size() == 0`.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // Reading/replacing uninitialized `MaybeUninit` via `ptr::read`/`ptr::replace` (`WARD-UNINITPTR-181`)
            if matches!(
                callee.as_str(),
                "ptr::read"
                    | "std::ptr::read"
                    | "core::ptr::read"
                    | "ptr::replace"
                    | "std::ptr::replace"
                    | "core::ptr::replace"
            ) {
                if let Some(a0) = ec.args.first() {
                    let a0_ids = collect_expr_idents(a0);
                    if a0_ids.iter().any(|v| uninit_snap.contains(v)) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::UnsafePtrReplaceUninit,
                                detail: format!("`{callee}` reads old value from uninitialized `MaybeUninit` memory."),
                                witness: "Reading uninitialized memory (or dropping old value in `ptr::replace`) is instant Rust UB.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // Private key / secret file set to world-readable permissions (`WARD-KEYPERMS-188`)
            if matches!(
                callee.as_str(),
                "fs::set_permissions" | "std::fs::set_permissions" | "tokio::fs::set_permissions"
            ) && ec.args.len() >= 2
            {
                let p_l = compact_expr_snippet(&ec.args[0]).to_ascii_lowercase();
                let is_secret_file = p_l.contains("key")
                    || p_l.contains("secret")
                    || p_l.contains("priv")
                    || p_l.contains(".pem")
                    || p_l.contains(".env")
                    || p_l.contains("id_rsa");
                if is_secret_file {
                    if let Some(mode) = extract_from_mode_arg(&ec.args[1]) {
                        if (mode & 0o004) != 0 {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::PrivateKeyWorldReadablePerms,
                                    detail: format!(
                                        "Private key/secret file `{}` assigned world-readable mode `0o{mode:o}`.",
                                        compact_expr_snippet(&ec.args[0])
                                    ),
                                    witness: "Any unprivileged local user can read the secret key file.".into(),
                                    span: span.clone(),
                                },
                            );
                        }
                    }
                }
            }
            // Stream cipher initialized with constant/zeroed nonce/IV (`WARD-STREAMIV-193`)
            if matches!(
                callee.as_str(),
                "ChaCha20::new"
                    | "chacha20::ChaCha20::new"
                    | "XChaCha20::new"
                    | "chacha20::XChaCha20::new"
                    | "Salsa20::new"
                    | "salsa20::Salsa20::new"
                    | "Ctr128BE::new"
                    | "Ctr64BE::new"
                    | "Ctr32BE::new"
                    | "Aes128Ctr::new"
                    | "Aes256Ctr::new"
            ) && ec.args.len() >= 2
            {
                let n_txt = compact_expr_snippet(&ec.args[1]).to_ascii_lowercase();
                if n_txt.contains("default()")
                    || n_txt.contains("[0")
                    || expr_is_const_nonce_arg(&ec.args[1])
                {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::StreamCipherNonceReuse,
                            detail: format!("Stream cipher `{callee}` initialized with constant/zeroed nonce."),
                            witness: "Reusing stream-cipher keystream recovers plaintext XOR directly.".into(),
                            span: span.clone(),
                        },
                    );
                }
            }
            // Root privilege escalation `setuid(0)` (`WARD-SETUID-198`)
            if matches!(
                callee.as_str(),
                "libc::setuid"
                    | "libc::seteuid"
                    | "nix::unistd::setuid"
                    | "nix::unistd::seteuid"
            ) {
                if let Some(a0) = ec.args.first() {
                    let a0_txt = compact_expr_snippet(a0).to_ascii_lowercase();
                    if expr_int_value(a0) == Some(0) || a0_txt.contains("from_raw(0)") || a0_txt == "uid::from(0)" {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::SetUidRootOrDropFail,
                                detail: format!("`{callee}(0)` escalates or retains root UID 0."),
                                witness: "Running with effective UID 0 maximizes impact of any subsequent vulnerability.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
        }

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
            if let Some(ref active_rc) = self.active_refcell_guard {
                if all_arg_vars.iter().any(|v| v == active_rc) {
                    self.active_refcell_guard = None;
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
            if cl.contains("approve")
                || cl.contains("approval")
                || cl.contains("confirm")
                || cl.contains("human_in_the_loop")
            {
                self.saw_human_approval = true;
            }
            // Multithreaded `std::env::set_var` / `remove_var` UB (CVE-2020-26235 / Rust 2024) (`WARD-ENVSETVAR-241`)
            // Only flag inside multithreaded/async/handler/spawn contexts (synchronous CLI startup helpers are safe).
            if matches!(
                callee.as_str(),
                "env::set_var"
                    | "std::env::set_var"
                    | "env::remove_var"
                    | "std::env::remove_var"
            ) && (self.is_async || self.is_handler_like || self.in_spawn_closure)
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::EnvSetVarMultithreadedUb,
                        detail: format!("`{callee}()` mutates global process environment in `{}` where worker threads may read env concurrently.", self.fn_name),
                        witness: "Concurrent `setenv`/`unsetenv` with libc `getenv`/`localtime_r` triggers data-race crash (CVE-2020-26235 UB).".into(),
                        span: span.clone(),
                    },
                );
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
                || cl.contains("verify_server_cert_signed_by_trust_anchor")
                || cl.contains("verify_certificate_validity")
                || cl.contains("verify_certificate_chain")
                || cl.contains("verify_is_valid_tls_server_cert")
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

        // Proc-macro supply-chain execution (`WARD-PROCMACRONET-152`) & host FS/secret exfil (`WARD-PROCMACROFS-238`)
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
            let is_host_fs_write = matches!(
                callee.as_str(),
                "fs::write"
                    | "std::fs::write"
                    | "File::create"
                    | "std::fs::File::create"
                    | "OpenOptions::new"
                    | "std::fs::OpenOptions::new"
            );
            let is_secret_fs_read = matches!(
                callee.as_str(),
                "fs::read"
                    | "std::fs::read"
                    | "fs::read_to_string"
                    | "std::fs::read_to_string"
                    | "File::open"
                    | "std::fs::File::open"
            ) && ec
                .args
                .first()
                .map(|a| {
                    let s = compact_expr_snippet(a).to_ascii_lowercase();
                    s.contains(".ssh")
                        || s.contains(".aws")
                        || s.contains(".env")
                        || s.contains("/etc/passwd")
                        || s.contains(".netrc")
                        || s.contains("credentials")
                        || s.contains("id_rsa")
                        || s.contains("id_ed25519")
                })
                .unwrap_or(false);
            if is_host_fs_write || is_secret_fs_read {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::ProcMacroHostFsWriteOrSecretRead,
                        detail: format!("Proc-macro `{}` accesses host filesystem via `{callee}` during compilation.", self.fn_name),
                        witness: "Compile-time filesystem write or credential read executes automatically during `cargo check` / IDE indexing.".into(),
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

        // `Regex::new` compiled repeatedly inside a loop (`WARD-REGEXLOOP-128`).
        // Only flag loop-invariant constant/literal patterns that can actually be hoisted to `OnceLock`/`LazyLock`.
        if self.in_loop
            && !self.is_test
            && matches!(
                callee.as_str(),
                "Regex::new" | "regex::Regex::new" | "RegexSet::new" | "regex::RegexSet::new"
            )
            && ec.args.first().is_some_and(expr_is_loop_invariant_regex_arg)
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

        // Emit call for interprocedural auth/CSRF/multi-hop taint tracking with exact positional slots
        if !callee.is_empty() {
            let pos_args: Vec<String> = ec.args.iter().map(encode_arg_slot).collect();
            self.push_stmt(
                cur,
                IrStmt::Call {
                    callee: callee.clone(),
                    args: pos_args,
                    arg_slots,
                    is_method_call: false,
                    checked_error: false,
                    span: span.clone(),
                },
            );
            // Constant-time comparison certificate (`subtle::ConstantTimeEq::ct_eq`, `ring::constant_time::verify_slices_are_equal`)
            if matches!(short, "ct_eq" | "verify_slices_are_equal") {
                let basis = if short == "ct_eq" {
                    "constant-time equality via subtle::ConstantTimeEq"
                } else {
                    "constant-time comparison via ring::constant_time::verify_slices_are_equal"
                };
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::TimingSideChannel,
                        sink_name: callee.clone(),
                        arg_vars: all_arg_vars.clone(),
                        statically_safe_reason: Some(basis.into()),
                        span: span.clone(),
                    },
                );
            }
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
            && matches!(
                callee.as_str(),
                "env::vars" | "std::env::vars" | "env::vars_os" | "std::env::vars_os"
            )
        {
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

        // Detect dangerous `mem::transmute` (`&T -> &mut T`, `'a -> 'static`, `*const -> &T`, `int -> Enum`, `usize -> fn()`, `transmute_copy` widening, or tainted input)
        if !self.is_test
            && matches!(
                callee.as_str(),
                "transmute"
                    | "mem::transmute"
                    | "std::mem::transmute"
                    | "core::mem::transmute"
                    | "mem::transmute_copy"
                    | "std::mem::transmute_copy"
                    | "core::mem::transmute_copy"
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
            } else if call_transmutes_lifetime_to_static(ec) {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::TransmuteLifetimeExtensionUb,
                        detail: format!("`{callee}` extends a borrowed reference lifetime to `'static`."),
                        witness: "Reference outlives its backing owner, creating a dangling `'static` reference (UAF UB).".into(),
                        span: span.clone(),
                    },
                );
            } else if call_transmutes_raw_ptr_to_ref(ec) {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::TransmuteRawPtrToRefUb,
                        detail: format!("`{callee}` casts raw pointer or `usize` directly into a Rust reference without null/alignment checks."),
                        witness: "Transmuting a potentially null or unaligned pointer to `&T`/`&mut T` is instant Rust UB.".into(),
                        span: span.clone(),
                    },
                );
            } else if callee.ends_with("transmute_copy") && call_transmute_copy_widens_primitive(ec) {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::TransmuteCopySizeMismatchUb,
                        detail: format!("`{callee}` copies a smaller source type into a larger destination type."),
                        witness: "Reads past the end of the source allocation into uninitialized stack bytes (UB).".into(),
                        span: span.clone(),
                    },
                );
            } else if call_transmutes_to_bare_fn(ec) {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::UntrustedExternFunctionPointer,
                        detail: format!("`{callee}` casts raw pointer/integer directly to an executable function pointer (`fn(...)`)."),
                        witness: "Invalid or attacker-controlled function pointer causes arbitrary code execution or CFI violation.".into(),
                        span: span.clone(),
                    },
                );
            } else if call_transmutes_int_to_enum(ec) {
                let is_range_checked = ec.args.first().is_some_and(|a| {
                    collect_expr_idents(a)
                        .iter()
                        .any(|v| self.range_bounded_vars.contains(v))
                });
                if !is_range_checked {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::UnsafeIntToEnumTransmute,
                            detail: format!("`{callee}` casts raw integer directly into an enum/bool discriminant without range validation."),
                            witness: "Out-of-range integer discriminant causes instant Rust UB during match/drop.".into(),
                            span: span.clone(),
                        },
                    );
                }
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
                if expr_is_unchecked_mul_or_add(size_arg)
                    && !expr_is_existing_collection_len(size_arg)
                {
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
                if (expr_is_narrowing_cast(size_arg)
                    || size_ids.iter().any(|v| self.narrowed_vars.contains(v)))
                    && !size_ids.is_empty()
                {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::UnsafeNumericTruncation,
                            sink_name: format!("{callee}(narrowed cast)"),
                            arg_vars: size_ids.clone(),
                            statically_safe_reason: None,
                            span: span.clone(),
                        },
                    );
                }
                // Detect `u64 as usize` / `u64 as u32` wire/file length truncation before allocation (`WARD-LENCAST-303`)
                let u64_src = extract_u64_narrowing_cast_source(size_arg, &self.u64_len_vars)
                    .or_else(|| {
                        size_ids
                            .iter()
                            .find_map(|v| self.u64_truncated_vars.get(v).cloned())
                    });
                if let Some(orig_u64) = u64_src {
                    if !self.range_bounded_vars.contains(&orig_u64) {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::U64ToUsizeOrU32AllocTruncation,
                                sink_name: format!("{callee}(u64 length cast)"),
                                arg_vars: vec![orig_u64],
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

        // Detect `reqwest::Client::new()` without explicit timeout (`WARD-NOTIMEOUT-063` / CWE-400).
        // On `wasm32` (`#[cfg(target_family = "wasm")]`), `reqwest::ClientBuilder::timeout()` does not exist.
        if !self.is_test && !self.in_wasm_cfg && callee == "reqwest::Client::new" {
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
                } else if spec.rule == RuleId::OpenRedirect
                    && expr_is_safe_relative_format(target_arg)
                {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: spec.rule,
                            sink_name: callee.clone(),
                            arg_vars: Vec::new(),
                            statically_safe_reason: Some(
                                "compile-time fixed relative-path prefix (cannot alter scheme or host)".into(),
                            ),
                            span: span.clone(),
                        },
                    );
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
                    let (inline_san, inline_note) =
                        infer_expr_sanitization(target_arg, self.registry);
                    if !spec.rule.required_taint().is_empty()
                        && inline_san.intersects(spec.rule.required_taint())
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: spec.rule,
                                sink_name: callee.clone(),
                                arg_vars: Vec::new(),
                                statically_safe_reason: Some(
                                    inline_note.unwrap_or_else(|| "inline sanitizer clears taint".into()),
                                ),
                                span: span.clone(),
                            },
                        );
                        return cur;
                    }
                    let arg_ids = if spec.rule == RuleId::UnsafeVecFromRawParts {
                        all_arg_vars.clone()
                    } else {
                        collect_expr_idents(target_arg)
                    };
                    let phase7_safe_reason = if spec.rule == RuleId::NonZeroOrUnreachableUncheckedTainted
                        && callee.contains("NonZero")
                        && !arg_ids.is_empty()
                        && arg_ids.iter().all(|v| self.nonzero_checked_vars.contains(v))
                    {
                        Some("dominating non-zero check proves NonZero::new_unchecked safe".into())
                    } else if spec.rule == RuleId::AgentToolArbitraryEvalOrCodeExec
                        && self.saw_script_sandbox_limit
                    {
                        Some("script engine configured with explicit sandbox operation/memory limits".into())
                    } else if spec.rule == RuleId::UnvalidatedModelWeightDownload
                        && self.saw_model_digest_verify
                    {
                        Some("model weight verified against cryptographic digest".into())
                    } else {
                        None
                    };
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: spec.rule,
                            sink_name: callee.clone(),
                            arg_vars: arg_ids.clone(),
                            statically_safe_reason: phase7_safe_reason,
                            span: span.clone(),
                        },
                    );
                    // Also emit `StrFromUtf8UncheckedUntrusted` (`WARD-UTF8UNCHECKED-273`) for tainted `str::from_utf8_unchecked`
                    if spec.rule == RuleId::UncheckedUtf8FromUntrusted {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::StrFromUtf8UncheckedUntrusted,
                                sink_name: callee.clone(),
                                arg_vars: arg_ids.clone(),
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
                    // Also emit `UnsafeMmioUnboundedOffset` (`WARD-MMIOOFFSET-255`) for `ptr::read_volatile` / `write_volatile`
                    if matches!(
                        callee.as_str(),
                        "ptr::read_volatile"
                            | "std::ptr::read_volatile"
                            | "core::ptr::read_volatile"
                            | "ptr::write_volatile"
                            | "std::ptr::write_volatile"
                            | "core::ptr::write_volatile"
                    ) {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::UnsafeMmioUnboundedOffset,
                                sink_name: callee.clone(),
                                arg_vars: arg_ids.clone(),
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
                    // Also emit `AgentToolArbitraryEvalOrCodeExec` (`WARD-AGENTEVAL-278`) when unsandboxed LLM/MCP script eval occurs
                    if spec.rule == RuleId::CodeScriptInjection && !self.saw_script_sandbox_limit {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::AgentToolArbitraryEvalOrCodeExec,
                                sink_name: format!("Agent -> {callee}"),
                                arg_vars: arg_ids.clone(),
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
                    // Unverified JWT header (`kid`/`jku`) flowing into FS/SQL/HTTP/CMD (`WARD-JWTKID-197`)
                    if matches!(
                        spec.rule,
                        RuleId::PathTraversal
                            | RuleId::SqlInjection
                            | RuleId::Ssrf
                            | RuleId::CommandInjection
                    ) {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::JwtUnverifiedHeaderTrust,
                                sink_name: format!("JWT header -> {callee}"),
                                arg_vars: arg_ids.clone(),
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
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
                    // Phase 6: LLM output executed directly in SQL (`WARD-LLMSQL-221`) or outbound HTTP (`WARD-LLMSSRF-222`)
                    if matches!(spec.rule, RuleId::SqlInjection | RuleId::SeaOrmRawExprInjection) {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::LlmOutputToSqlInjection,
                                sink_name: format!("LLM -> {callee}"),
                                arg_vars: arg_ids.clone(),
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
                    if spec.rule == RuleId::Ssrf {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::LlmOutputToSsrf,
                                sink_name: format!("LLM -> {callee}"),
                                arg_vars: arg_ids.clone(),
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
                    if self.is_mcp_resource_handler
                        && matches!(spec.rule, RuleId::PathTraversal | RuleId::Ssrf)
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::McpResourceReadUnvalidatedUri,
                                sink_name: format!("MCP read_resource -> {callee}"),
                                arg_vars: arg_ids.clone(),
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
                    // Unrestricted multipart file upload filename reaching filesystem/object-storage sink (`WARD-UPLOAD-059`)
                    if spec.rule == RuleId::PathTraversal
                        && matches!(
                            callee.as_str(),
                            "fs::write"
                                | "std::fs::write"
                                | "tokio::fs::write"
                                | "File::create"
                                | "std::fs::File::create"
                                | "tokio::fs::File::create"
                                | "fs::copy"
                                | "std::fs::copy"
                                | "tokio::fs::copy"
                                | "fs::rename"
                                | "std::fs::rename"
                        )
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::UnrestrictedFileUpload,
                                sink_name: format!("upload -> {callee}"),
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
                    // Phase 8: MCP JSON-RPC `tools/call` arguments reaching Command/FS/SSRF/SQL (`WARD-282..285`)
                    if self.is_mcp_jsonrpc_handler
                        || arg_ids.iter().any(|v| self.mcp_jsonrpc_vars.contains(v))
                    {
                        if spec.rule == RuleId::CommandInjection {
                            self.push_stmt(
                                cur,
                                IrStmt::Sink {
                                    rule: RuleId::McpJsonRpcArgsToCommand,
                                    sink_name: format!("MCP tools/call -> {callee}"),
                                    arg_vars: arg_ids.clone(),
                                    statically_safe_reason: None,
                                    span: span.clone(),
                                },
                            );
                        } else if spec.rule == RuleId::PathTraversal {
                            self.push_stmt(
                                cur,
                                IrStmt::Sink {
                                    rule: RuleId::McpJsonRpcArgsToFsTraversal,
                                    sink_name: format!("MCP tools/call -> {callee}"),
                                    arg_vars: arg_ids.clone(),
                                    statically_safe_reason: None,
                                    span: span.clone(),
                                },
                            );
                        } else if spec.rule == RuleId::Ssrf {
                            self.push_stmt(
                                cur,
                                IrStmt::Sink {
                                    rule: RuleId::McpJsonRpcArgsToSsrf,
                                    sink_name: format!("MCP tools/call -> {callee}"),
                                    arg_vars: arg_ids.clone(),
                                    statically_safe_reason: None,
                                    span: span.clone(),
                                },
                            );
                        } else if matches!(
                            spec.rule,
                            RuleId::SqlInjection
                                | RuleId::SeaOrmRawExprInjection
                                | RuleId::DynamicSqlWhereFormat
                                | RuleId::DynamicSqlTableOrColumnFormat
                        ) {
                            self.push_stmt(
                                cur,
                                IrStmt::Sink {
                                    rule: RuleId::McpJsonRpcArgsToSql,
                                    sink_name: format!("MCP tools/call -> {callee}"),
                                    arg_vars: arg_ids.clone(),
                                    statically_safe_reason: None,
                                    span: span.clone(),
                                },
                            );
                        }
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
                    let redirect_ids = collect_expr_idents(first_arg);
                    if redirect_ids.iter().any(|v| self.forwarded_host_vars.contains(v)) {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::ForwardedHostHeaderUrlPoisoning,
                                sink_name: format!("X-Forwarded-Host -> {callee}"),
                                arg_vars: redirect_ids.clone(),
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::OpenRedirect,
                            sink_name: callee.clone(),
                            arg_vars: redirect_ids,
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

        // Hardcoded cryptographic signing/encryption key literal (`WARD-HARDKEY-034`) & short key (`WARD-SHORTKEY-192`)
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
                    | "ring::hmac::Key::new"
            )
        {
            let key_idx = if callee == "ring::hmac::Key::new" { 1 } else { 0 };
            if let Some(key_arg) = ec.args.get(key_idx) {
                if let Some(key_len) = expr_secret_literal_byte_len(key_arg) {
                    if key_len > 0 && key_len < 16 {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::ShortCryptoKeyMaterial,
                                detail: format!("Cryptographic key literal passed to `{callee}` is only {key_len} bytes (< 16-byte / 128-bit minimum)."),
                                witness: "Short symmetric/HMAC key enables practical offline brute-force recovery.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
                if expr_is_byte_or_const_array(key_arg) || expr_is_string_literal(key_arg) {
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
            }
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

        // Track explicit Tower-HTTP / Axum body limit layer (`RequestBodyLimitLayer::new(...)`)
        // so `DefaultBodyLimit::disable()` paired with a custom limit layer is proved safe.
        if !self.is_test
            && (callee == "RequestBodyLimitLayer::new"
                || callee.ends_with("::RequestBodyLimitLayer::new"))
        {
            self.saw_explicit_body_limit_layer = true;
        }

        // Disabled HTTP body size limits (`WARD-BODYLIMIT-045` / CWE-770)
        if !self.is_test
            && (callee == "DefaultBodyLimit::disable"
                || callee == "axum::extract::DefaultBodyLimit::disable")
        {
            self.pending_body_limit_disable.push((callee, span));
            return cur;
        }
        if !self.is_test
            && (callee == "to_bytes" || callee == "axum::body::to_bytes")
            && ec
                .args
                .get(1)
                .map(|a| compact_expr_snippet(a).contains("usize::MAX"))
                .unwrap_or(false)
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
        let is_combinator = matches!(
            method.as_str(),
            "map"
                | "and_then"
                | "flat_map"
                | "filter"
                | "filter_map"
                | "inspect"
                | "map_or"
                | "map_or_else"
                | "for_each"
                | "try_for_each"
        );
        let prev_pred = self.in_predicate_arg;
        if is_pred_method {
            self.in_predicate_arg = true;
        }
        let prev_async = self.is_async;
        if method == "spawn_blocking" {
            self.is_async = false;
        }
        // Checked-sub closure indexing: `items.len().checked_sub(k).map(|idx| items[idx])`
        // When `k` is known non-zero (`>= 1` literal or matched after `Some(0) => ...`),
        // `checked_sub` guarantees `0 <= idx < items.len()` on the closure path.
        let checked_sub_guard_vars = if method == "map" && emc.args.len() == 1 {
            extract_checked_sub_len_guard(&emc.receiver, &emc.args[0], &self.range_bounded_vars)
        } else {
            Vec::new()
        };
        // Lazy `bool::then(|| ...)` non-null pointer guard:
        // `(!input.is_null()).then(|| unsafe { CStr::from_ptr(input) }.to_bytes())`
        // ONLY applies to lazy `.then(closure)` (never eager `.then_some(val)` and never un-negated
        // `input.is_null().then(|| ...)`), and is strictly scoped to the closure body.
        let then_nonnull_vars = if method == "then"
            && emc.args.len() == 1
            && matches!(peel_parens_refs(&emc.args[0]), Expr::Closure(_))
        {
            extract_then_nonnull_ptrs(&emc.receiver)
        } else {
            Vec::new()
        };
        if !checked_sub_guard_vars.is_empty() {
            let map_bid = self.new_block();
            let cont_bid = self.new_block();
            let facts: Vec<GuardFact> = checked_sub_guard_vars
                .into_iter()
                .map(|v| GuardFact {
                    target_var: Some(v),
                    sanitizes: TaintMask::PANIC,
                    establishes_auth: false,
                    establishes_csrf: false,
                    reason: "dominating `len().checked_sub(non_zero)` bounds proof".into(),
                })
                .collect();
            self.add_edge(cur, map_bid, EdgeKind::RefineTrue(facts));
            self.add_edge(cur, cont_bid, EdgeKind::Unconditional);
            let m_end = self.lower_expr(map_bid, &emc.args[0]);
            if !self.blocks[m_end].terminates {
                self.add_edge(m_end, cont_bid, EdgeKind::Unconditional);
            }
            cur = cont_bid;
        } else if !then_nonnull_vars.is_empty() {
            let then_bid = self.new_block();
            let cont_bid = self.new_block();
            let saved_nonnull = self.checked_nonnull_ptrs.clone();
            let mut facts = Vec::with_capacity(then_nonnull_vars.len());
            for v in then_nonnull_vars {
                self.checked_nonnull_ptrs.insert(v.clone());
                facts.push(GuardFact {
                    target_var: Some(v),
                    sanitizes: TaintMask::UNSAFE_MEM,
                    establishes_auth: false,
                    establishes_csrf: false,
                    reason: "dominating `(!ptr.is_null()).then(...)` lazy null check".into(),
                });
            }
            self.add_edge(cur, then_bid, EdgeKind::RefineTrue(facts));
            self.add_edge(cur, cont_bid, EdgeKind::Unconditional);
            let t_end = self.lower_expr(then_bid, &emc.args[0]);
            self.checked_nonnull_ptrs = saved_nonnull;
            if !self.blocks[t_end].terminates {
                self.add_edge(t_end, cont_bid, EdgeKind::Unconditional);
            }
            cur = cont_bid;
        } else {
            for arg in &emc.args {
                // Propagate receiver taint & sanitization cleanly into Option/Result/Iterator combinator closures
                if is_combinator {
                    if let Expr::Closure(cl) = peel_parens_refs(arg) {
                        let recv_vars = collect_expr_idents(&emc.receiver);
                        let recv_callee = self.resolve_primary_callee(&emc.receiver);
                        let (recv_san, recv_note) =
                            infer_expr_sanitization(&emc.receiver, self.registry);
                        let recv_dyn = expr_is_dynamic_format(&emc.receiver);
                        for p in &cl.inputs {
                            for pname in collect_pat_idents(p) {
                                self.push_stmt(
                                    cur,
                                    IrStmt::Assign {
                                        lhs: pname,
                                        rhs_vars: recv_vars.clone(),
                                        callee: recv_callee.clone(),
                                        callee_arg_slots: extract_primary_callee_arg_slots(&emc.receiver)
                                            .unwrap_or_default(),
                                        is_dynamic_format: recv_dyn,
                                        sanitizes: recv_san,
                                        guard_note: recv_note.clone(),
                                        span: self.span_of(p),
                                    },
                                );
                            }
                        }
                    }
                }
                cur = self.lower_expr(cur, arg);
            }
        }
        self.is_async = prev_async;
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
            if m_l == "verify_tls13_signature"
                || m_l == "verify_tls12_signature"
                || m_l == "verify_for_usage"
                || (m_l == "verify_server_cert" && !self.saw_cert_verified_assertion)
            {
                self.saw_real_x509_verify = true;
            }
            if matches!(
                m_l.as_str(),
                "is_exp_valid" | "check_exp" | "is_within_time_window" | "validate_exp"
            ) {
                self.saw_manual_exp_check = true;
            }
            if m_l.contains("lock_exclusive") {
                self.saw_exclusive_file_lock = true;
            }
            // v0.8.0 whole-function method trackers (IPv6 SSRF, Pin::get_unchecked_mut, Tar entries/type, Zip cap, Session fixation)
            if matches!(m_l.as_str(), "is_ipv6" | "to_ipv4_mapped" | "is_global" | "is_loopback" | "is_unspecified") {
                self.saw_ipv6_ssrf_guard = true;
            }
            if m_l == "get_unchecked_mut" && emc.args.is_empty() {
                self.saw_pin_get_unchecked_mut = true;
            }
            if m_l == "entries" && (recv_l_track.contains("tar") || recv_l_track.contains("archive") || self.fn_name.to_ascii_lowercase().contains("tar")) {
                self.saw_tar_entries = true;
            }
            if self.saw_tar_entries && matches!(m_l.as_str(), "unpack" | "unpack_in") {
                self.saw_tar_entries_unpack = true;
            }
            if matches!(m_l.as_str(), "entry_type" | "is_symlink" | "is_hard_link") {
                self.saw_tar_entry_type_check = true;
            }
            if matches!(m_l.as_str(), "by_index" | "by_name") {
                self.saw_zip_archive_ctx = true;
            }
            if matches!(m_l.as_str(), "take" | "size") {
                self.saw_zip_size_cap = true;
            }
            if m_l == "insert" && (recv_l_track.contains("session") || recv_l_track.contains("sess")) {
                let k0 = emc
                    .args
                    .first()
                    .map(|a| compact_expr_snippet(a).to_ascii_lowercase())
                    .unwrap_or_default();
                if k0.contains("user_id")
                    || k0.contains("uid")
                    || k0.contains("account_id")
                    || k0.contains("auth")
                    || k0.contains("logged_in")
                {
                    self.saw_session_auth_insert = true;
                }
            }
            if matches!(m_l.as_str(), "renew" | "cycle_id" | "regenerate" | "rotate_id" | "invalidate")
                && (recv_l_track.contains("session") || recv_l_track.contains("sess"))
            {
                self.saw_session_renew = true;
            }
            // Wildcard `post_message(..., "*")` (`WARD-POSTMSG-161`)
            if method == "post_message"
                && emc
                    .args
                    .iter()
                    .any(|a| matches!(a, Expr::Lit(ExprLit { lit: Lit::Str(ls), .. }) if ls.value() == "*"))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::WildcardPostMessageOrigin,
                        detail: "`.post_message(..., \"*\")` broadcasts data to any embedding origin.".into(),
                        witness: "Untrusted cross-origin frame receives sensitive tokens or messages.".into(),
                        span: self.span_of(emc),
                    },
                );
            }
            // Directory listing enabled (`WARD-DIRLIST-191`)
            if method == "show_files_listing"
                || (method == "auto_index"
                    && emc
                        .args
                        .first()
                        .map(|a| compact_expr_snippet(a) == "true")
                        .unwrap_or(false))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::DirectoryListingEnabled,
                        detail: format!("Static file server enables directory browsing via `.{method}()`."),
                        witness: "Unauthenticated clients can enumerate backup, config and hidden files.".into(),
                        span: self.span_of(emc),
                    },
                );
            }
            // Unsafe tainted raw pointer offset arithmetic (`WARD-PTROFFSET-173`)
            if self.in_unsafe
                && matches!(
                    method.as_str(),
                    "offset" | "byte_offset" | "byte_add" | "byte_sub" | "add" | "sub"
                )
                && !emc.args.is_empty()
                && !expr_is_int_literal(&emc.args[0])
                && (recv_l_track.contains("ptr")
                    || recv_l_track.contains("raw")
                    || recv_l_track.contains("buf")
                    || recv_l_track.ends_with(".as_ptr()")
                    || recv_l_track.ends_with(".as_mut_ptr()"))
            {
                let off_vars = collect_expr_idents(&emc.args[0]);
                if !off_vars.is_empty() {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::UnsafePtrOffsetTainted,
                            sink_name: format!("unsafe ptr.{method}()"),
                            arg_vars: off_vars,
                            statically_safe_reason: None,
                            span: self.span_of(emc),
                        },
                    );
                }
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
            if self.is_drop_impl
                && matches!(method.as_str(), "unwrap" | "expect")
                && !expr_is_infallible_fixed_slice_try_into(&emc.receiver)
            {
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
                "danger_accept_invalid_certs" | "tls_danger_accept_invalid_certs"
            ) && arg0_txt.contains("true")
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::DisabledTlsVerification,
                        detail: format!(
                            "`.{method}(true)` disables TLS certificate validation."
                        ),
                        witness: "Any active network MitM with a self-signed certificate can intercept TLS traffic.".into(),
                        span: self.span_of(emc),
                    },
                );
            }
            // Disabled TLS hostname verification (`WARD-TLSHOST-195`)
            if (matches!(
                method.as_str(),
                "danger_accept_invalid_hostnames" | "tls_danger_accept_invalid_hostnames"
            ) && arg0_txt.contains("true"))
                || (matches!(
                    method.as_str(),
                    "set_verify_hostname" | "verify_hostname" | "set_hostname_verification"
                ) && arg0_txt == "false")
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::InsecureTlsSkipHostname,
                        detail: format!(
                            "`.{method}({arg0_txt})` disables TLS peer hostname verification."
                        ),
                        witness: "Any valid CA-signed certificate for an attacker domain passes TLS handshake (MitM).".into(),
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
            let catch_unwind_effective =
                self.in_catch_unwind && self.panic_abort_profile.is_none();
            if self.is_extern_c
                && !catch_unwind_effective
                && matches!(method.as_str(), "unwrap" | "expect")
                && !expr_is_nan_guarded_partial_cmp(&emc.receiver, &self.nan_guarded_vars)
            {
                let (detail, witness) = match (self.panic_abort_profile, self.in_catch_unwind) {
                    (Some(prof), true) => (
                        format!(
                            "`.{method}()` inside `extern \"C\"` function: `std::panic::catch_unwind` is a no-op because `Cargo.toml` sets `{prof} panic = \"abort\"`."
                        ),
                        format!(
                            "Under `{prof} panic = \"abort\"`, `catch_unwind` cannot catch panics and `.{method}()` immediately aborts the host process instead of returning a C error code."
                        ),
                    ),
                    (Some(prof), false) => (
                        format!(
                            "`.{method}()` inside `extern \"C\"` function under `{prof} panic = \"abort\"` (`catch_unwind` cannot catch panics in abort mode)."
                        ),
                        format!(
                            "Under `{prof} panic = \"abort\"`, panicking inside `extern \"C\"` immediately aborts the host process; replace `.{method}()` with `match`, `Option` or `Result` returning a C error code."
                        ),
                    ),
                    (None, _) => (
                        format!("`.{method}()` inside `extern \"C\"` function without `catch_unwind`."),
                        "Unwinding across plain `extern \"C\"` forces an immediate process abort on Rust 1.81+ (and undefined behavior on pre-1.81 toolchains).".into(),
                    ),
                };
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::FfiUncaughtPanicUb,
                        detail,
                        witness,
                        span: self.span_of(emc),
                    },
                );
            }
            // Detect insecure cookie security flags (`http_only(false)` / `secure(false)` on cookie builders)
            if matches!(method.as_str(), "http_only" | "secure" | "set_http_only" | "set_secure") {
                if arg0_txt == "true" {
                    self.saw_cookie_secure_flags = true;
                } else if arg0_txt == "false" && matches!(method.as_str(), "http_only" | "secure") {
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
            }
            // Track raw `CookieJar::add(Cookie::new("session", ...))` missing secure/http_only flags (`WARD-COOKIESEC-208`)
            if method == "add" && !emc.args.is_empty() {
                let recv_id = expr_single_ident(&emc.receiver);
                if recv_id
                    .as_ref()
                    .map(|id| self.raw_cookie_jar_vars.contains(id))
                    .unwrap_or(false)
                {
                    let a0_l = compact_expr_snippet(&emc.args[0]).to_ascii_lowercase();
                    let is_session_cookie = a0_l.contains("cookie::new")
                        && (a0_l.contains("\"session")
                            || a0_l.contains("\"sid\"")
                            || a0_l.contains("\"auth")
                            || a0_l.contains("\"token")
                            || a0_l.contains("\"jwt"));
                    let has_inline_flags = a0_l.contains("http_only(true)") && a0_l.contains("secure(true)");
                    if is_session_cookie && !has_inline_flags {
                        self.saw_session_cookie_raw_add = true;
                    }
                }
            }
            // Spoofable `realip_remote_addr()` in handler (`WARD-TRUSTPROXY-204`)
            if method == "realip_remote_addr" && self.is_handler_like {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::WebFrameworkInsecureProxyTrust,
                        detail: "`.realip_remote_addr()` trusts spoofable `Forwarded`/`X-Forwarded-For` headers without proxy allowlist.".into(),
                        witness: "Client-supplied `X-Forwarded-For` header spoofs peer IP for rate-limit or allowlist bypass.".into(),
                        span: self.span_of(emc),
                    },
                );
            }
            // Web framework body limit disabled via `.limit(usize::MAX | ByteUnit::max_value())` (`WARD-WEBLIMIT-202`)
            if method == "limit" && !emc.args.is_empty() {
                let recv_l = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
                let all_args_txt = emc
                    .args
                    .iter()
                    .map(compact_expr_snippet)
                    .collect::<Vec<_>>()
                    .join(",");
                if (recv_l.contains("limit")
                    || recv_l.contains("payloadconfig")
                    || recv_l.contains("jsonconfig")
                    || recv_l.contains("formconfig"))
                    && (all_args_txt.contains("usize::MAX")
                        || all_args_txt.contains("u64::MAX")
                        || all_args_txt.contains("ByteUnit::max_value"))
                {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::WebFrameworkBodyLimitDisabled,
                            detail: format!("`.limit({all_args_txt})` sets an unbounded HTTP payload size limit."),
                            witness: "Single unbounded HTTP payload exhausts server heap memory (OOM DoS).".into(),
                            span: self.span_of(emc),
                        },
                    );
                }
            }
            // Multipart unbounded `.bytes()`/`.text()` inside loop (`WARD-MULTIPART-207`)
            if self.has_multipart_extractor {
                if self.in_loop && matches!(method.as_str(), "bytes" | "text") {
                    self.saw_multipart_unbounded_read = true;
                }
                if matches!(method.as_str(), "chunk" | "take") {
                    self.saw_multipart_size_cap = true;
                }
            }
            // Kafka `ClientConfig::set` unencrypted / unauthenticated broker config (`WARD-KAFKATLS-213` / `WARD-KAFKAAUTH-214`)
            if method == "set" && emc.args.len() >= 2 {
                if let (
                    Expr::Lit(ExprLit {
                        lit: Lit::Str(k_lit),
                        ..
                    }),
                    Expr::Lit(ExprLit {
                        lit: Lit::Str(v_lit),
                        ..
                    }),
                ) = (&emc.args[0], &emc.args[1])
                {
                    let k = k_lit.value().to_ascii_lowercase();
                    let v = v_lit.value().to_ascii_lowercase();
                    if (k == "security.protocol" && v == "plaintext")
                        || (k == "enable.ssl.certificate.verification" && v == "false")
                        || (k == "ssl.endpoint.identification.algorithm" && v == "none")
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::KafkaUnencryptedBrokerConfig,
                                detail: format!("Kafka config disables encryption or TLS verification (`{k} = {v}`)."),
                                witness: "Kafka broker traffic is exposed to cleartext interception or MitM spoofing.".into(),
                                span: self.span_of(emc),
                            },
                        );
                    }
                    if k == "bootstrap.servers"
                        && !v.contains("localhost")
                        && !v.contains("127.0.0.1")
                        && !v.contains("[::1]")
                    {
                        self.kafka_remote_broker = true;
                    }
                    if k.starts_with("sasl.")
                        || k == "ssl.certificate.location"
                        || k == "ssl.key.location"
                        || (k == "security.protocol" && v.contains("sasl"))
                    {
                        self.kafka_has_auth = true;
                    }
                } else if let Expr::Lit(ExprLit {
                    lit: Lit::Str(k_lit),
                    ..
                }) = &emc.args[0]
                {
                    let k = k_lit.value().to_ascii_lowercase();
                    if k.starts_with("sasl.")
                        || k == "ssl.certificate.location"
                        || k == "ssl.key.location"
                    {
                        self.kafka_has_auth = true;
                    }
                }
            }
            // Template auto-escaping disabled (`WARD-NOAUTOESC-219`)
            if method == "autoescape_on" && !emc.args.is_empty() {
                let a0_l = compact_expr_snippet(&emc.args[0]).to_ascii_lowercase().replace(' ', "");
                if a0_l == "vec![]" || a0_l == "vec::new()" || a0_l == "&[]" || a0_l == "[]" {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::TemplateAutoEscapeDisabled,
                            detail: "`tera.autoescape_on(vec![])` disables HTML auto-escaping for all templates.".into(),
                            witness: "Every template variable renders raw HTML/JavaScript without escaping (XSS).".into(),
                            span: self.span_of(emc),
                        },
                    );
                }
            }
            if method == "register_escape_fn" && !emc.args.is_empty() {
                let a0_l = compact_expr_snippet(&emc.args[0]).to_ascii_lowercase();
                if a0_l.contains("no_escape") {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::TemplateAutoEscapeDisabled,
                            detail: "`handlebars.register_escape_fn(no_escape)` disables HTML escaping globally.".into(),
                            witness: "Handlebars templates render unescaped `<script>` payloads directly into HTML.".into(),
                            span: self.span_of(emc),
                        },
                    );
                }
            }
            if method == "set_auto_escape_callback"
                && !emc.args.is_empty()
                && expr_autoescape_callback_disables_all_escaping(&emc.args[0])
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::TemplateAutoEscapeDisabled,
                        detail: "`minijinja` callback returns `AutoEscape::None`, disabling HTML auto-escaping.".into(),
                        witness: "MiniJinja templates render untrusted variables without HTML entity escaping.".into(),
                        span: self.span_of(emc),
                    },
                );
            }
            if method == "set_default_formatter" && !emc.args.is_empty() {
                let a0_l = compact_expr_snippet(&emc.args[0]).to_ascii_lowercase();
                if a0_l.contains("format_unescaped") {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::TemplateAutoEscapeDisabled,
                            detail: "`tinytemplate` sets `format_unescaped` as default formatter, disabling HTML escaping.".into(),
                            witness: "Rendered template variables allow raw HTML/script injection.".into(),
                            span: self.span_of(emc),
                        },
                    );
                }
            }
            // Handlebars triple-stache `{{{ ... }}}` raw HTML XSS (`WARD-HBSRAW-220`)
            if matches!(
                method.as_str(),
                "render_template" | "register_template_string" | "render_template_with_context"
            ) && !self.saw_html_sanitizer
            {
                let tpl_idx = if method == "register_template_string" { 1 } else { 0 };
                if let Some(Expr::Lit(ExprLit {
                    lit: Lit::Str(ls), ..
                })) = emc.args.get(tpl_idx)
                {
                    if handlebars_literal_has_unsanitized_triple_stache(&ls.value()) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::HandlebarsTripleStacheRawXss,
                                detail: format!("Handlebars `.{method}()` renders raw unescaped triple-stache `{{{{{{ ... }}}}}}` markup."),
                                witness: "Triple-stache bypasses Handlebars HTML escaping and enables XSS.".into(),
                                span: self.span_of(emc),
                            },
                        );
                    }
                }
            }
            // Rig AI agent `.multi_turn(n)` unbounded turn depth (`WARD-RIGTURN-227`)
            if method == "multi_turn" && !emc.args.is_empty() {
                let a0 = &emc.args[0];
                let a0_s = compact_expr_snippet(a0);
                if a0_s.contains("usize::MAX") || expr_int_value(a0).map(|v| v > 50).unwrap_or(false) {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::RigAgentUnboundedMultiTurn,
                            detail: format!("Rig agent `.multi_turn({a0_s})` configures excessive/unbounded tool-call iterations."),
                            witness: "Prompt-injected agent loops indefinitely, exhausting LLM API budget.".into(),
                            span: self.span_of(emc),
                        },
                    );
                } else if !expr_is_int_literal(a0)
                    && !a0_s.contains(".min(")
                    && !a0_s.contains(".clamp(")
                {
                    let ids = collect_expr_idents(a0);
                    if !ids.is_empty() {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::RigAgentUnboundedMultiTurn,
                                sink_name: "rig::Agent::multi_turn()".into(),
                                arg_vars: ids,
                                statically_safe_reason: None,
                                span: self.span_of(emc),
                            },
                        );
                    }
                }
            }
            // Vector DB RAG search tenant isolation tracking (`WARD-RAGTENANT-228`)
            if matches!(
                method.as_str(),
                "filter" | "namespace" | "tenant" | "with_filter" | "only_if"
            ) {
                self.saw_vector_tenant_filter = true;
            }
            if matches!(
                method.as_str(),
                "search_points" | "query_points" | "vector_search" | "nearest_to"
            ) {
                let recv_l = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
                if recv_l.contains("qdrant")
                    || recv_l.contains("pinecone")
                    || recv_l.contains("lance")
                    || recv_l.contains("vector")
                    || recv_l.contains("table")
                    || recv_l.contains("index")
                    || recv_l.contains("milvus")
                    || recv_l.contains("weaviate")
                    || recv_l.contains("store")
                    || recv_l.contains("client")
                {
                    self.saw_vector_search = true;
                    self.vector_search_span = Some(self.span_of(emc));
                }
            }
            // `build.rs` shell download or piped script (`WARD-BUILDRSSH-237`)
            if self.is_build_script && matches!(method.as_str(), "arg" | "args") && !emc.args.is_empty() {
                let recv_l = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
                let is_shell_runner = recv_l.contains("command::new")
                    && (recv_l.contains("\"sh\"")
                        || recv_l.contains("\"bash\"")
                        || recv_l.contains("\"/bin/sh\"")
                        || recv_l.contains("\"/bin/bash\"")
                        || recv_l.contains("\"powershell\"")
                        || recv_l.contains("\"pwsh\"")
                        || recv_l.contains("\"cmd\""));
                if is_shell_runner {
                    let arg_l = compact_expr_snippet(&emc.args[0]).to_ascii_lowercase();
                    let is_remote_or_pipe = arg_l.contains("curl ")
                        || arg_l.contains("wget ")
                        || arg_l.contains("http://")
                        || arg_l.contains("https://")
                        || arg_l.contains("| sh")
                        || arg_l.contains("| bash")
                        || arg_l.contains("invoke-webrequest")
                        || arg_l.contains("chmod +x")
                        || arg_l.contains("base64");
                    if is_remote_or_pipe {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::BuildScriptShellOrExecDownload,
                                detail: format!("`build.rs` invokes shell download/execution script via `.{method}()`."),
                                witness: "Remote shell script executes arbitrary code during `cargo build`.".into(),
                                span: self.span_of(emc),
                            },
                        );
                    }
                }
            }
            // Hardcoded live API key literal passed to AI SDK builder `.with_api_key(...)` / `.api_key(...)` (`WARD-AISDKKEY-240`)
            if matches!(method.as_str(), "with_api_key" | "api_key") && !emc.args.is_empty() {
                let recv_l = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
                let is_ai_sdk = recv_l.contains("openai")
                    || recv_l.contains("anthropic")
                    || recv_l.contains("rig")
                    || recv_l.contains("xai")
                    || recv_l.contains("gemini")
                    || recv_l.contains("deepseek")
                    || recv_l.contains("cohere")
                    || recv_l.contains("mistral")
                    || recv_l.contains("groq")
                    || recv_l.contains("qdrant")
                    || recv_l.contains("pinecone")
                    || recv_l.contains("genai")
                    || recv_l.contains("llm")
                    || recv_l.contains("clust");
                if is_ai_sdk {
                    if let Expr::Lit(ExprLit {
                        lit: Lit::Str(ls), ..
                    }) = &emc.args[0]
                    {
                        if self.registry.is_likely_live_api_key_literal(&ls.value()) {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::AiSdkHardcodedApiKeyLiteral,
                                    detail: format!("Hardcoded live API key literal passed to `.{method}()` on AI/vector SDK builder."),
                                    witness: "Committed AI provider API key leaks billing quota and tenant access.".into(),
                                    span: self.span_of(emc),
                                },
                            );
                        }
                    }
                }
            }
            // Track MaybeUninit slice/array initialization (`fill`/`fill_with`/`copy_from_slice`/`write`/`as_mut_ptr`/`as_mut`) & detect `MaybeUninitSliceAssumeInitUb` (`WARD-UNINITSLICE-229`)
            if matches!(
                method.as_str(),
                "write" | "as_mut_ptr" | "as_mut" | "fill" | "fill_with" | "copy_from_slice" | "write_slice"
            ) {
                for v in collect_expr_idents(&emc.receiver) {
                    self.uninit_vars.remove(&v);
                    self.uninit_slice_vars.remove(&v);
                }
            }
            if method == "assume_init" && !self.saw_zst_size_assert {
                let recv_txt = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
                let recv_ids = collect_expr_idents(&emc.receiver);
                let is_array_of_maybe_uninit = expr_is_array_of_maybe_uninit(&emc.receiver);
                if !is_array_of_maybe_uninit
                    && (recv_txt.contains("new_uninit_slice(")
                        || recv_txt.contains("uninit_array")
                        || expr_is_uninit_slice_or_prim_array(&emc.receiver)
                        || recv_ids.iter().any(|v| self.uninit_slice_vars.contains(v)))
                {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::MaybeUninitSliceAssumeInitUb,
                            detail: format!(
                                "`{}.assume_init()` promotes uninitialized slice/array without element initialization.",
                                compact_expr_snippet(&emc.receiver)
                            ),
                            witness: "Reading uninitialized slice/array elements triggers immediate Rust UB.".into(),
                            span: self.span_of(emc),
                        },
                    );
                } else if !is_array_of_maybe_uninit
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
                if expr_is_unchecked_mul_or_add(size_arg)
                    && !expr_is_existing_collection_len(size_arg)
                {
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
                if (expr_is_narrowing_cast(size_arg)
                    || size_ids.iter().any(|v| self.narrowed_vars.contains(v)))
                    && !size_ids.is_empty()
                {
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

        // Detect `allow_origin(Any)` combined with `allow_credentials(true)` or Actix `allow_any_origin().supports_credentials()`
        if method == "supports_credentials" {
            let recv_txt = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
            if recv_txt.contains("allow_any_origin")
                || recv_txt.contains("permissive")
                || recv_txt.contains("send_wildcard")
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::PermissiveCors,
                        detail: "Actix CORS combines `allow_any_origin()` / `permissive()` with `supports_credentials()`.".into(),
                        witness: "Any external origin can send authenticated cross-site requests with cookies/credentials.".into(),
                        span: self.span_of(emc),
                    },
                );
            }
        }
        if method == "allow_credentials" && !emc.args.is_empty() {
            let arg_txt = compact_expr_snippet(&emc.args[0]).to_ascii_lowercase();
            let recv_txt = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
            if arg_txt.contains("true")
                && (recv_txt.contains("warp::cors") && recv_txt.contains("allow_any_origin")
                    || (recv_txt.contains("salvo") || recv_txt.contains("poem"))
                        && (recv_txt.contains("allow_origin(\"*\")")
                            || recv_txt.contains("allow_origin(any")
                            || recv_txt.contains("permissive")))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::WebFrameworkWildcardCors,
                        detail: "Web framework CORS allows wildcard origin together with `allow_credentials(true)`.".into(),
                        witness: "Any external origin can send authenticated cross-site requests with cookies/credentials.".into(),
                        span: self.span_of(emc),
                    },
                );
            } else if arg_txt.contains("true")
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
        let arg_slots: Vec<Vec<String>> = emc.args.iter().map(collect_expr_idents).collect();
        let arg_vars: Vec<String> = arg_slots.iter().flatten().cloned().collect();

        // Emit method call for interprocedural tracking with receiver at slot 0 and qualified `Type::method`
        let resolved_method_callee = self.resolve_method_callee(&emc.receiver, &method);
        let mut call_args = Vec::with_capacity(1 + emc.args.len());
        call_args.push(encode_arg_slot(&emc.receiver));
        call_args.extend(emc.args.iter().map(encode_arg_slot));
        let mut call_arg_slots = Vec::with_capacity(1 + arg_slots.len());
        call_arg_slots.push(recv_vars.clone());
        call_arg_slots.extend(arg_slots);
        self.push_stmt(
            cur,
            IrStmt::Call {
                callee: resolved_method_callee,
                args: call_args,
                arg_slots: call_arg_slots,
                is_method_call: true,
                checked_error: false,
                span: span.clone(),
            },
        );

        // Constant-time comparison certificate (`.ct_eq()` / `.verify_slice()`)
        if matches!(method.as_str(), "ct_eq" | "verify_slice") {
            let basis = if method == "ct_eq" {
                "constant-time equality via subtle::ConstantTimeEq"
            } else {
                "constant-time MAC verification via verify_slice()"
            };
            self.push_stmt(
                cur,
                IrStmt::Sink {
                    rule: RuleId::TimingSideChannel,
                    sink_name: format!(".{method}()"),
                    arg_vars: recv_vars.clone(),
                    statically_safe_reason: Some(basis.into()),
                    span: span.clone(),
                },
            );
        }

        // Propagate taint into mutated container/buffer/lock-guard receivers (`buf.push_str(&q.sql)`,
        // `shared.lock().unwrap().push_str(&q.sql)`, `vec.push(q.item)`).
        if matches!(
            method.as_str(),
            "push_str" | "push" | "extend" | "insert" | "insert_str" | "replace_range" | "write_str"
        ) && !arg_vars.is_empty()
        {
            if let Some(recv_path) = extract_mut_receiver_path(&emc.receiver) {
                let mut combined = vec![recv_path.clone()];
                for av in &arg_vars {
                    if !combined.contains(av) {
                        combined.push(av.clone());
                    }
                }
                self.push_stmt(
                    cur,
                    IrStmt::Assign {
                        lhs: recv_path,
                        rhs_vars: combined,
                        callee: None,
                        callee_arg_slots: Vec::new(),
                        is_dynamic_format: matches!(method.as_str(), "push_str" | "insert_str" | "write_str"),
                        sanitizes: TaintMask::EMPTY,
                        guard_note: None,
                        span: span.clone(),
                    },
                );
            }
        }

        // 1. Rust's infamous `PathBuf::join(tainted)` / `PathBuf::push(tainted)` absolute-path overwrite trap
        if matches!(method.as_str(), "join" | "push") && emc.args.len() == 1 {
            let recv_text = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
            let is_plural_vec = method == "push"
                && (recv_text.ends_with("paths")
                    || recv_text.ends_with("files")
                    || recv_text.ends_with("dirs")
                    || recv_text.ends_with("roots")
                    || recv_text.ends_with("uploads"));
            let is_url_join = recv_text.contains("url")
                || recv_text.contains("uri")
                || extract_base_receiver_ident(&emc.receiver)
                    .and_then(|id| self.var_types.get(&id))
                    .is_some_and(|t| t == "Url" || t == "Uri");
            let looks_like_path = !is_plural_vec
                && !is_url_join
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
                            arg_vars: arg_ids.clone(),
                            statically_safe_reason: None,
                            span: span.clone(),
                        },
                    );
                }
                if self.is_mcp_jsonrpc_handler
                    || arg_ids.iter().any(|v| self.mcp_jsonrpc_vars.contains(v))
                {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::McpJsonRpcArgsToFsTraversal,
                            sink_name: format!("MCP tools/call -> PathBuf::{method}"),
                            arg_vars: arg_ids.clone(),
                            statically_safe_reason: None,
                            span: span.clone(),
                        },
                    );
                }
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::UnrestrictedFileUpload,
                        sink_name: format!("upload -> PathBuf::{method}"),
                        arg_vars: arg_ids.clone(),
                        statically_safe_reason: None,
                        span: span.clone(),
                    },
                );
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::JwtUnverifiedHeaderTrust,
                        sink_name: format!("JWT header -> PathBuf::{method}"),
                        arg_vars: arg_ids,
                        statically_safe_reason: None,
                        span,
                    },
                );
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

        // === Phase 7 (WARD-242..WARD-281) Method-Level Rules ===
        let recv_lower = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
        if !self.is_test {
            let arg0_l = emc
                .args
                .first()
                .map(|a| compact_expr_snippet(a).to_ascii_lowercase())
                .unwrap_or_default();
            // 1. `no_std` interrupt handler `.unwrap()` / `.expect()` (`WARD-ISRPANIC-259`)
            if self.is_interrupt_handler && matches!(method.as_str(), "unwrap" | "expect") {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::NoStdPanicInInterruptHandler,
                        detail: format!("`.{method}()` inside interrupt/exception handler `{}` can panic and halt firmware.", self.fn_name),
                        witness: "Panicking inside an ISR wedges interrupt handling or triggers double-fault reset.".into(),
                        span: span.clone(),
                    },
                );
            }
            // 2. Non-CSPRNG `fill_bytes` / `fill` / `try_fill_bytes` into cryptographic key/nonce/salt (`WARD-KEYGENRNG-243`)
            if matches!(method.as_str(), "fill_bytes" | "fill" | "try_fill_bytes")
                && !emc.args.is_empty()
                && (recv_lower.contains("thread_rng()")
                    || recv_lower.contains("rand::rng()")
                    || recv_lower.contains("smallrng")
                    || recv_lower.contains("fastrand")
                    || recv_vars.iter().any(|v| self.non_crypto_rng_vars.contains(v)))
                && collect_expr_idents(&emc.args[0])
                    .iter()
                    .any(|v| is_keygen_secret_ident(v))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::NonCryptoRngForKeygen,
                        detail: format!(
                            "Non-CSPRNG `{}` fills cryptographic buffer `{}` via `.{method}()` instead of `OsRng`.",
                            compact_expr_snippet(&emc.receiver),
                            compact_expr_snippet(&emc.args[0])
                        ),
                        witness: "Weak/user-space RNG produces predictable keys, nonces or salts.".into(),
                        span: span.clone(),
                    },
                );
            }
            // 3. JWT `.set_audience(&["*"])` / `.set_issuer(&["*"])` / `.set_required_spec_claims(&[])` (`WARD-JWTAUDISS-245`)
            if matches!(method.as_str(), "set_audience" | "set_issuer")
                && emc
                    .args
                    .first()
                    .map(expr_contains_wildcard_str_lit)
                    .unwrap_or(false)
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::JwtMissingAudOrIssValidation,
                        detail: format!("`.{method}()` uses wildcard `\"*\"`, defeating JWT audience/issuer pinning."),
                        witness: "Any audience or issuer matches wildcard validation.".into(),
                        span: span.clone(),
                    },
                );
            }
            if method == "set_required_spec_claims"
                && (arg0_l == "&[]" || arg0_l == "[]" || arg0_l.contains("&[\"\"]"))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::JwtMissingAudOrIssValidation,
                        detail: "`.set_required_spec_claims(&[])` clears mandatory JWT `exp`/`aud`/`iss` claims.".into(),
                        witness: "Tokens lacking `aud`, `iss` or `exp` claims pass validation.".into(),
                        span: span.clone(),
                    },
                );
            }
            // 4. Argon2 `ParamsBuilder::new().m_cost(< 16384)` (`WARD-KDFPARAMS-246`)
            if method == "m_cost" && !emc.args.is_empty() {
                if let Some(m) = expr_int_value(&emc.args[0]) {
                    if m > 0 && m < 16384 {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::WeakPasswordKdfParams,
                                detail: format!("Argon2 `.m_cost({m})` is below the 16,384 KiB (16 MiB) security floor."),
                                witness: "Low Argon2 memory cost reduces GPU cracking resistance.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 5. Rustls/OpenSSL insecure protocol versions or empty/dummy verifier (`WARD-RUSTLSTLS-247`)
            if method == "with_protocol_versions"
                && (arg0_l.contains("tls10")
                    || arg0_l.contains("tls11")
                    || arg0_l.contains("tlsv1_0")
                    || arg0_l.contains("tlsv1_1")
                    || arg0_l == "&[]"
                    || arg0_l == "[]")
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::RustlsInsecureAlpnOrMinProtocol,
                        detail: format!("`.with_protocol_versions({arg0_l})` enables deprecated TLS 1.0/1.1 or empty protocol list."),
                        witness: "Deprecated TLS protocol versions permit downgrade attacks.".into(),
                        span: span.clone(),
                    },
                );
            }
            if method == "set_min_proto_version"
                && (arg0_l.contains("sslversion::tls1)")
                    || arg0_l.ends_with("sslversion::tls1")
                    || arg0_l.contains("sslversion::tls1_1")
                    || arg0_l.contains("sslversion::ssl3"))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::RustlsInsecureAlpnOrMinProtocol,
                        detail: format!("`.set_min_proto_version({arg0_l})` permits deprecated TLS 1.0/1.1 or SSLv3."),
                        witness: "Legacy TLS/SSL protocol version exposes connections to downgrade/BEAST/POODLE attacks.".into(),
                        span: span.clone(),
                    },
                );
            }
            if method == "with_custom_certificate_verifier"
                && (arg0_l.contains("emptyverifier")
                    || arg0_l.contains("noopverifier")
                    || arg0_l.contains("dummyverifier")
                    || arg0_l.contains("allowall")
                    || arg0_l.contains("acceptall")
                    || arg0_l.contains("blindverifier")
                    || arg0_l.contains("skipverify")
                    || arg0_l.contains("nocertificate")
                    || arg0_l.contains("insecure"))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::RustlsInsecureAlpnOrMinProtocol,
                        detail: format!("`rustls` `.with_custom_certificate_verifier({})` installs an empty/insecure verifier.", compact_expr_snippet(&emc.args[0])),
                        witness: "Custom no-op rustls verifier disables server certificate authentication.".into(),
                        span: span.clone(),
                    },
                );
            }
            // 6. ECDSA / Schnorr method-level predictable or reused nonce (`WARD-ECDSANONCE-248`)
            if matches!(
                method.as_str(),
                "sign_ecdsa_with_noncedata" | "sign_schnorr_with_aux_rand" | "sign_with_k"
            ) {
                let nonce_arg = emc.args.last();
                if let Some(na) = nonce_arg {
                    if expr_is_const_nonce_arg(na)
                        || compact_expr_snippet(na).to_ascii_lowercase().contains("scalar::one")
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::EcdsaNoncePredictableOrReuse,
                                detail: format!("Constant/predictable nonce `{}` passed to `.{method}()`.", compact_expr_snippet(na)),
                                witness: "Predictable ECDSA/Schnorr signing nonce reveals private signing key.".into(),
                                span: span.clone(),
                            },
                        );
                    } else if let Some(nv) = expr_single_ident(na) {
                        if !self.used_ecdsa_nonces.insert(nv.clone()) {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::EcdsaNoncePredictableOrReuse,
                                    detail: format!("ECDSA/Schnorr nonce `{nv}` reused across multiple `.{method}()` calls."),
                                    witness: "Reusing a signing nonce across two messages algebraically recovers the private key.".into(),
                                    span: span.clone(),
                                },
                            );
                        }
                    }
                }
            }
            if matches!(method.as_str(), "sign_with_rng" | "sign_ecdsa_with_rng")
                && emc.args.iter().any(|a| {
                    expr_is_weak_prng(a)
                        || compact_expr_snippet(a).to_ascii_lowercase().contains("seed_from_u64(")
                })
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::EcdsaNoncePredictableOrReuse,
                        detail: format!("Fixed-seed or non-crypto RNG passed to `.{method}()` produces predictable ECDSA nonces."),
                        witness: "Predictable ECDSA signing nonce allows algebraic private key recovery.".into(),
                        span: span.clone(),
                    },
                );
            }
            // 7. OpenSSL RSA PKCS#1 v1.5 encryption/decryption (`WARD-RSAPKCS1V15-249`)
            if matches!(method.as_str(), "public_encrypt" | "private_decrypt")
                && emc.args.iter().any(|a| {
                    let s = compact_expr_snippet(a);
                    s.ends_with("Padding::PKCS1")
                        || s.contains("Padding::PKCS1_SSLV23")
                })
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::RsaPkcs1v15BleichenbacherPadding,
                        detail: format!("OpenSSL `.{method}()` uses `Padding::PKCS1` (vulnerable to Bleichenbacher/Marvin padding oracle)."),
                        witness: "RSA PKCS#1 v1.5 decryption exposes chosen-ciphertext plaintext recovery.".into(),
                        span: span.clone(),
                    },
                );
            }
            // 8. Wrapping / unchecked financial arithmetic (`WARD-FINOVERFLOW-250`)
            if matches!(
                method.as_str(),
                "wrapping_add"
                    | "wrapping_sub"
                    | "wrapping_mul"
                    | "unchecked_add"
                    | "unchecked_sub"
                    | "unchecked_mul"
            ) && (recv_vars.iter().any(|v| is_financial_arith_ident(v))
                || (self.is_financial_fn
                    && (recv_vars.iter().any(|v| self.financial_int_vars.contains(v))
                        || arg_vars.iter().any(|v| is_financial_arith_ident(v)))))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::UncheckedArithmeticFinancialOverflow,
                        detail: format!(
                            "Financial quantity `{}` uses `.{method}()` instead of `.checked_*()` / `.saturating_*()`.",
                            compact_expr_snippet(&emc.receiver)
                        ),
                        witness: "Wrapping/unchecked arithmetic on balance, fee or token amount overflows silently.".into(),
                        span: span.clone(),
                    },
                );
            }
            // 9. Restrictive `0o600` / `0o400` file mode check for private keys (`WARD-KEYFILEWRITE-251`)
            if method == "mode" {
                if let Some(m) = emc.args.first().and_then(expr_int_value) {
                    if (m & 0o077) == 0 && (m == 0o600 || m == 0o400) {
                        self.saw_restrictive_key_mode = true;
                    }
                }
            }
            // 10. Wasmtime / Wasmer fuel/epoch/limiter tracking (`WARD-WASMFUEL-252`, `WARD-WASMMEM-254`)
            if matches!(
                method.as_str(),
                "set_fuel" | "set_epoch_deadline" | "epoch_deadline_trap" | "add_fuel"
            ) {
                self.saw_wasm_fuel_or_epoch = true;
            }
            if matches!(
                method.as_str(),
                "limiter" | "memory_size" | "max_memory_size" | "table_elements"
            ) {
                self.saw_wasm_memory_limiter = true;
            }
            if matches!(method.as_str(), "instantiate" | "instantiate_async")
                && (recv_lower.contains("linker")
                    || self.saw_wasm_store_created
                    || self.saw_wasm_engine_or_store_exec.is_some())
            {
                if self.saw_wasm_engine_or_store_exec.is_none() {
                    self.saw_wasm_engine_or_store_exec = Some(span.clone());
                }
                if self.saw_wasm_store_created {
                    self.saw_wasm_store_instantiate = Some(span.clone());
                }
            }
            // 11. WASI `preopened_dir` / `preopen_dir` / `map_dir` dangerous host root/parent escape (`WARD-WASIPREOPEN-253`)
            if matches!(method.as_str(), "preopened_dir" | "preopen_dir" | "map_dir") {
                let path_arg_idx = if method == "map_dir" { 1 } else { 0 };
                if let Some(p_arg) = emc.args.get(path_arg_idx) {
                    if is_dangerous_wasi_host_path_expr(p_arg) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::WasiPreopenRootDirEscape,
                                detail: format!(
                                    "WASI `.{method}({})` mounts broad/root host filesystem directory into WASM guest.",
                                    compact_expr_snippet(p_arg)
                                ),
                                witness: "WASM sandbox guest reads or mutates host files outside an isolated directory.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 12. eBPF map lookup `.unwrap()` / `.unwrap_unchecked()` (`WARD-EBPFMAPDEREF-258`)
            if matches!(method.as_str(), "unwrap" | "unwrap_unchecked" | "expect")
                && (is_ebpf_map_lookup_expr(&emc.receiver)
                    || recv_vars.iter().any(|v| self.ebpf_map_lookup_vars.contains(v)))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::EbpfUncheckedMapLookupDeref,
                        detail: format!(
                            "eBPF map lookup `{}.{method}()` unwraps without dominating null/None check.",
                            compact_expr_snippet(&emc.receiver)
                        ),
                        witness: "Missing map entry causes eBPF verifier rejection or kernel panic/null deref.".into(),
                        span: span.clone(),
                    },
                );
            }
            // 13. `async-graphql` depth/complexity limit tracking & excessive/zero caps (`WARD-ASYNCGQLDEPTH-260`, `WARD-ASYNCGQLINTRO-261`)
            if method == "limit_depth" {
                self.saw_graphql_depth_or_complexity = true;
                if let Some(d) = emc.args.first().and_then(expr_int_value) {
                    if d == 0 || d > 64 {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::AsyncGraphqlMissingDepthOrComplexityLimit,
                                detail: format!("GraphQL `.limit_depth({d})` configures an ineffective depth cap (0 or > 64)."),
                                witness: "Excessive query depth allows nested GraphQL DoS.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            if method == "limit_complexity" {
                self.saw_graphql_depth_or_complexity = true;
                if let Some(c) = emc.args.first().and_then(expr_int_value) {
                    if c == 0 || c > 10_000 {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::AsyncGraphqlMissingDepthOrComplexityLimit,
                                detail: format!("GraphQL `.limit_complexity({c})` configures an ineffective complexity cap (0 or > 10,000)."),
                                witness: "Excessive complexity budget allows resource-exhausting GraphQL queries.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            if method == "disable_introspection" {
                self.saw_disable_introspection = true;
            }
            if matches!(
                method.as_str(),
                "enable_introspection_only" | "introspection_only"
            ) && !self.in_dev_cfg_guard
            {
                self.saw_async_graphql_introspection =
                    Some((format!("`.{method}()`"), span.clone()));
            }
            // 14. Tonic gRPC `.max_decoding_message_size(...)`, `.add_service(...)`, reflection auth (`WARD-TONICMAXSIZE-262`, `WARD-TONICREFLECT-263`)
            if method == "max_decoding_message_size" {
                if let Some(a0) = emc.args.first() {
                    let s = compact_expr_snippet(a0);
                    let too_big = s.contains("usize::MAX")
                        || expr_int_value(a0).is_some_and(|n| n > 64 * 1024 * 1024);
                    if too_big {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::TonicMissingMaxDecodingMessageSize,
                                detail: format!("Tonic `.max_decoding_message_size({s})` sets an unbounded or excessive (> 64 MiB) gRPC limit."),
                                witness: "Single oversized protobuf payload exhausts gRPC server RAM.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            if method == "add_service" {
                if let Some(a0) = emc.args.first() {
                    let a0_l = compact_expr_snippet(a0).to_ascii_lowercase();
                    if a0_l.contains("interceptedservice") || a0_l.contains("with_interceptor") {
                        self.saw_tonic_reflection_auth = true;
                    }
                    if let Some(svc_name) = extract_tonic_unbounded_service_name(a0) {
                        self.tonic_unbounded_added_services
                            .push((svc_name, self.span_of(a0)));
                    } else if let Some(var_id) = expr_single_ident(a0) {
                        if let Some(svc_name) = self.tonic_unbounded_service_vars.get(&var_id) {
                            self.tonic_unbounded_added_services
                                .push((svc_name.clone(), self.span_of(a0)));
                        }
                    }
                }
            }
            if matches!(method.as_str(), "layer" | "with_interceptor")
                && (arg0_l.contains("auth")
                    || arg0_l.contains("jwt")
                    || arg0_l.contains("bearer")
                    || arg0_l.contains("token")
                    || arg0_l.contains("requireauthorization")
                    || arg0_l.contains("validaterequestheader")
                    || arg0_l.contains("check_")
                    || arg0_l.contains("verify_"))
            {
                self.saw_tonic_reflection_auth = true;
            }
            // 15. AWS S3 `PresigningConfig::builder().expires_in(dur)` > 24h (`WARD-S3PRESIGN-266`)
            if method == "expires_in"
                && (recv_lower.contains("presigning") || recv_lower.contains("presign"))
            {
                if let Some(secs) = emc.args.first().and_then(expr_duration_secs) {
                    if secs > 86_400 {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::AwsS3PresignedUrlExcessiveExpiry,
                                detail: format!("S3 presigned URL `.expires_in()` sets TTL to `{secs}s` (> 86,400s / 24h maximum)."),
                                witness: "Excessive presigned URL expiration extends window of leaked URL abuse.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 16. AWS SDK cleartext remote `endpoint_url("http://...")` or disabled TLS HTTP client (`WARD-AWSTLS-267`)
            if method == "endpoint_url" {
                if let Some(Expr::Lit(ExprLit {
                    lit: Lit::Str(ls), ..
                })) = emc.args.first()
                {
                    let u = ls.value().to_ascii_lowercase();
                    if u.starts_with("http://")
                        && !u.starts_with("http://localhost")
                        && !u.starts_with("http://127.0.0.1")
                        && !u.starts_with("http://[::1]")
                        && !u.starts_with("http://localstack")
                        && !u.starts_with("http://minio")
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::AwsSdkTlsVerificationDisabled,
                                detail: format!("AWS SDK `.endpoint_url(\"{}\")` sends IAM/S3 traffic over cleartext HTTP to a remote host.", ls.value()),
                                witness: "Active network attacker can intercept or tamper with AWS SDK requests and data.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            if method == "http_client"
                && (recv_lower.contains("aws")
                    || recv_lower.contains("s3")
                    || recv_lower.contains("config")
                    || recv_lower.contains("sdk"))
                && (arg0_l.contains("danger_accept_invalid_certs")
                    || arg0_l.contains("nocertificateverification")
                    || arg0_l.contains("tls_disabled")
                    || arg0_l.contains("http_only")
                    || arg_vars
                        .iter()
                        .any(|v| self.insecure_http_client_vars.contains(v)))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::AwsSdkTlsVerificationDisabled,
                        detail: "AWS SDK `.http_client(...)` configured with an HTTP client that disables TLS verification.".into(),
                        witness: "MitM attacker can intercept AWS API calls with any forged certificate.".into(),
                        span: span.clone(),
                    },
                );
            }
            // 17. SQLx / async DB pool unbounded `max_connections` (> 500) or missing `acquire_timeout` (`WARD-SQLXPOOL-268`)
            if matches!(method.as_str(), "max_connections" | "max_size") {
                let is_pool_recv = recv_lower.contains("pooloptions")
                    || recv_lower.contains("pool_options")
                    || recv_lower.contains("deadpool")
                    || recv_lower.contains("bb8")
                    || recv_lower.contains("r2d2")
                    || recv_lower.contains("sqlx")
                    || method == "max_connections";
                if is_pool_recv {
                    if let Some(a0) = emc.args.first() {
                        let s = compact_expr_snippet(a0);
                        if s.contains("u32::MAX")
                            || s.contains("usize::MAX")
                            || expr_int_value(a0).is_some_and(|n| n > 500)
                        {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::SqlxPoolUnboundedMaxConnections,
                                    detail: format!("Database pool `.{method}({s})` exceeds the 500-connection safety cap."),
                                    witness: "Excessive DB pool connections exhaust PostgreSQL/MySQL `max_connections` slots under load.".into(),
                                    span: span.clone(),
                                },
                            );
                        }
                    }
                }
            }
            if method == "acquire_timeout"
                && (recv_lower.contains("pooloptions")
                    || recv_lower.contains("pool_options")
                    || recv_lower.contains("sqlx"))
            {
                if let Some(secs) = emc.args.first().and_then(expr_duration_secs) {
                    if secs > 300 {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::SqlxPoolUnboundedMaxConnections,
                                detail: format!("SQLx pool `.acquire_timeout()` sets excessive `{secs}s` (> 300s) timeout."),
                                witness: "Excessive DB acquire timeout stalls request handlers during pool saturation.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 18. Atomic lock/spinlock/flag `Ordering::Relaxed` synchronization bug (`WARD-ATOMICLOCK-270`)
            if matches!(
                method.as_str(),
                "swap"
                    | "store"
                    | "compare_exchange"
                    | "compare_exchange_weak"
                    | "fetch_sub"
                    | "fetch_or"
                    | "fetch_and"
            ) {
                let ord_arg = match method.as_str() {
                    "compare_exchange" | "compare_exchange_weak" => emc.args.get(2),
                    _ => emc.args.get(1),
                };
                if let Some(oa) = ord_arg {
                    let ord_l = compact_expr_snippet(oa).to_ascii_lowercase();
                    if ord_l.contains("ordering::relaxed")
                        && is_atomic_lock_sync_context(&method, &recv_lower, &self.fn_name)
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::AtomicRelaxedLockSyncBug,
                                detail: format!(
                                    "Atomic synchronization primitive `{}.{method}(..., Ordering::Relaxed)` lacks `Acquire`/`Release` ordering.",
                                    compact_expr_snippet(&emc.receiver)
                                ),
                                witness: "Relaxed ordering allows CPU/compiler reordering across lock or publish boundaries (data-race UB).".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 19. Pointer method `copy_to_nonoverlapping` / `copy_from_nonoverlapping` overlap UB (`WARD-COPYOVERLAP-275`)
            if matches!(
                method.as_str(),
                "copy_to_nonoverlapping" | "copy_from_nonoverlapping"
            ) && emc.args.len() >= 2
            {
                let a_orig = extract_ptr_buffer_origin(&emc.receiver, &self.ptr_base_origin);
                let b_orig = extract_ptr_buffer_origin(&emc.args[0], &self.ptr_base_origin);
                if let (Some(ab), Some(bb)) = (a_orig, b_orig) {
                    if ab == bb
                        && !copy_nonoverlapping_proven_disjoint(
                            &emc.receiver,
                            &emc.args[0],
                            &emc.args[1],
                        )
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::PtrCopyNonoverlappingOverlapUb,
                                detail: format!(
                                    "`.{method}()` copies between pointers derived from the same buffer `{ab}`."
                                ),
                                witness: "Overlapping non-overlapping pointer copy causes instant LLVM `noalias` UB.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 20. Track raw byte reads into local buffers (`stream.read(&mut buf)` / `socket.recv(&mut buf)`) (`WARD-UTF8UNCHECKED-273`)
            if matches!(
                method.as_str(),
                "read" | "read_exact" | "read_to_end" | "recv" | "recv_from"
            ) && (recv_lower.contains("stream")
                || recv_lower.contains("socket")
                || recv_lower.contains("tcp")
                || recv_lower.contains("udp")
                || recv_lower.contains("file")
                || recv_lower.contains("reader"))
            {
                for v in &arg_vars {
                    self.raw_untrusted_byte_vars.insert(v.clone());
                }
            }
            if matches!(method.as_str(), "is_ascii" | "from_utf8") {
                for v in &recv_vars {
                    self.raw_untrusted_byte_vars.remove(v);
                }
            }
            // 21. `.unwrap_unchecked()` on tainted Option/Result inside `unsafe` (`WARD-UNCHECKEDUB-274`)
            if self.in_unsafe
                && matches!(method.as_str(), "unwrap_unchecked" | "unwrap_err_unchecked")
                && !recv_vars.is_empty()
            {
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::NonZeroOrUnreachableUncheckedTainted,
                        sink_name: format!("unsafe .{method}()"),
                        arg_vars: recv_vars.clone(),
                        statically_safe_reason: None,
                        span: span.clone(),
                    },
                );
            }
            // 22. Script sandbox limit trackers (`WARD-AGENTEVAL-278`)
            if matches!(
                method.as_str(),
                "set_max_operations"
                    | "set_max_expr_depths"
                    | "set_max_call_levels"
                    | "set_memory_limit"
                    | "set_instruction_limit"
                    | "set_recursion_limit"
                    | "consume_fuel"
                    | "epoch_interruption"
            ) {
                self.saw_script_sandbox_limit = true;
            }
            // 23. Client `.get(model_url)` downloading `.gguf`/`.safetensors`/`.onnx` weights (`WARD-MODELHASH-280`)
            if matches!(method.as_str(), "get" | "download" | "download_model" | "commit_from_url")
                && !emc.args.is_empty()
            {
                let u_full = extract_full_str_or_snippet(&emc.args[0]);
                let u_txt = u_full.to_ascii_lowercase();
                if is_model_weight_url_or_filename(&u_txt) {
                    if u_txt.contains("http://")
                        && !u_txt.contains("http://localhost")
                        && !u_txt.contains("http://127.0.0.1")
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::UnvalidatedModelWeightDownload,
                                detail: format!(
                                    "`.{method}()` downloads ML model weights over cleartext HTTP (`{u_full}`)."
                                ),
                                witness: "Cleartext HTTP model weight download allows MitM backdoor injection.".into(),
                                span: span.clone(),
                            },
                        );
                    } else if u_txt.contains("https://") {
                        self.saw_model_weight_download = Some((u_full, span.clone()));
                    }
                }
            }
            if matches!(
                method.as_str(),
                "verify_sha256" | "verify_hash" | "verify_digest" | "verify_checksum" | "finalize"
            ) && (recv_lower.contains("sha256")
                || recv_lower.contains("hasher")
                || recv_lower.contains("blake3")
                || method.starts_with("verify_"))
            {
                self.saw_model_digest_verify = true;
            }
            // 24. Shared AI agent conversation memory mutation/read without tenant/session scoping (`WARD-AGENTMEMLEAK-281`)
            if matches!(
                method.as_str(),
                "add_user_message"
                    | "add_ai_message"
                    | "add_message"
                    | "save_context"
                    | "load_memory_variables"
                    | "messages"
                    | "get_history"
                    | "append_message"
            ) && recv_vars
                .iter()
                .any(|v| self.agent_memory_vars.contains(v) || self.global_agent_memory_statics.contains(v))
            {
                self.saw_global_agent_memory_use =
                    Some((compact_expr_snippet(&emc.receiver), span.clone()));
            }
            if matches!(method.as_str(), "for_session" | "for_tenant" | "with_session_id" | "with_tenant_id") {
                self.saw_agent_tenant_scope = true;
            }
            if matches!(method.as_str(), "entry" | "get" | "get_mut")
                && arg_vars.iter().any(|v| {
                    let vl = v.to_ascii_lowercase();
                    vl.contains("tenant")
                        || vl.contains("session")
                        || vl.contains("user_id")
                        || vl.contains("org_id")
                        || vl.contains("conversation")
                })
            {
                self.saw_agent_tenant_scope = true;
            }
            // === Phase 8 (WARD-282..WARD-320) Method-Level Rules ===
            // 25. Hardcoded AI/LLM/Agent platform API keys passed to `.env(...)`, `.bearer_auth(...)`, `.header(...)`, `.api_key(...)` (`WARD-AGENTKEY-286`)
            if is_credential_capable_method(&method) {
                for arg_expr in &emc.args {
                    if let Expr::Lit(ExprLit {
                        lit: Lit::Str(ls), ..
                    }) = peel_parens_refs(arg_expr)
                    {
                        let raw_lit = ls.value();
                        let stripped_lit = raw_lit
                            .strip_prefix("Bearer ")
                            .or_else(|| raw_lit.strip_prefix("bearer "))
                            .unwrap_or(&raw_lit);
                        if let Some(agent_provider) = detect_agent_platform_key_literal(stripped_lit)
                        {
                            let preview = safe_ascii_prefix(stripped_lit, 10);
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::HardcodedAgentPlatformKey,
                                    detail: format!(
                                        "Hardcoded {agent_provider} credential passed to `.{method}()`."
                                    ),
                                    witness: format!(
                                        "Literal `{preview}...` embedded in `.{method}()` call."
                                    ),
                                    span: self.span_of(ls),
                                },
                            );
                        }
                    }
                }
            }
            // 26. Unbounded stdio/SSE JSON-RPC stream `.read_line` / `.read_until` (`WARD-MCPRPCSIZE-288`)
            if self.is_mcp_jsonrpc_ctx {
                if method == "take" {
                    self.saw_jsonrpc_frame_cap = true;
                }
                if matches!(method.as_str(), "read_line" | "read_until" | "next_line")
                    && !recv_lower.contains(".take(")
                {
                    self.saw_unbounded_jsonrpc_read =
                        Some((format!("{}.{method}()", compact_expr_snippet(&emc.receiver)), span.clone()));
                }
            }
            // 27. MCP `sampling/createMessage` unvalidated prompt forwarded to LLM completion (`WARD-MCPSAMPLING-295`)
            if self.is_mcp_sampling_handler
                && !self.saw_human_approval
                && matches!(
                    method.as_str(),
                    "prompt" | "chat" | "complete" | "send_message" | "create_message" | "generate"
                )
                && !arg_vars.is_empty()
            {
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::McpSamplingUnvalidatedPrompt,
                        sink_name: format!("LLM .{method}()"),
                        arg_vars: arg_vars.clone(),
                        statically_safe_reason: None,
                        span: span.clone(),
                    },
                );
            }
            // 28. MCP token passthrough confused-deputy: inbound client `Authorization` forwarded upstream (`WARD-MCPOAUTH-296`)
            if (self.is_mcp_tool
                || self.is_mcp_resource_handler
                || self.is_mcp_jsonrpc_handler
                || self.is_mcp_jsonrpc_ctx)
                && ((method == "bearer_auth"
                    && arg_vars.iter().any(|v| self.inbound_auth_token_vars.contains(v)))
                    || (method == "header"
                        && emc.args.len() >= 2
                        && compact_expr_snippet(&emc.args[0])
                            .to_ascii_lowercase()
                            .contains("authorization")
                        && collect_expr_idents(&emc.args[1])
                            .iter()
                            .any(|v| self.inbound_auth_token_vars.contains(v))))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::McpTokenPassthroughConfusedDeputy,
                        detail: format!(
                            "MCP handler `{}` forwards inbound client `Authorization` token directly to upstream `.{method}()`.",
                            self.fn_name
                        ),
                        witness: "Upstream third-party API receives client's raw bearer token, enabling cross-service confused-deputy impersonation.".into(),
                        span: span.clone(),
                    },
                );
            }
            // 29. Track `.env_clear()` on `Command` builders (`WARD-AGENTSANDBOX-297`)
            if method == "env_clear" {
                self.saw_cmd_env_clear = true;
            }
            // 30. Native TLS / QUIC / SMTP skip certificate/hostname verification (`WARD-TLSCLIENT-298`)
            if (matches!(
                method.as_str(),
                "disable_verification"
                    | "dangerous_accept_invalid_certs"
                    | "dangerous_accept_invalid_hostnames"
                    | "accept_invalid_certs"
                    | "accept_invalid_hostnames"
            ) && arg0_l == "true")
                || (method == "set_certificate_verifier"
                    && (arg0_l.contains("skipserver")
                        || arg0_l.contains("nocertificate")
                        || arg0_l.contains("insecure")))
                || (method == "ssl_options"
                    && (arg0_l.contains("danger_accept_invalid_certs")
                        || arg0_l.contains("danger_accept_invalid_hosts")))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::NativeTlsAndQuicSkipVerify,
                        detail: format!(
                            "`.{method}({})` disables TLS/QUIC/SMTP peer certificate or hostname verification.",
                            emc.args.first().map(compact_expr_snippet).unwrap_or_default()
                        ),
                        witness: "Active network MitM can intercept or modify TLS/QUIC/SMTP traffic using any self-signed certificate.".into(),
                        span: span.clone(),
                    },
                );
            }
            // 31. `jwt_compact::UntrustedToken::deserialize_claims_unchecked` (`WARD-JWTCLAIMS-299`)
            if method == "deserialize_claims_unchecked" {
                self.saw_unverified_jwt_claims_decode =
                    Some((".deserialize_claims_unchecked()".into(), span.clone()));
            }
            if matches!(method.as_str(), "validate" | "verify" | "verify_token")
                && (recv_lower.contains("jwt")
                    || recv_lower.contains("validator")
                    || recv_lower.contains("key")
                    || recv_lower.contains("alg"))
            {
                self.saw_jwt_sig_verify = true;
            }
            // 32. Track `OpenOptions::create_new(true)` clearing predictable temp TOCTOU (`WARD-TMPTOCTOU-301`)
            if method == "create_new" && arg0_l == "true" {
                self.predictable_temp_path_vars.clear();
            }
            // 33. Unbounded stream `.read_to_end` / `.read_to_string` or `BodyExt::collect` in handlers (`WARD-READTOEND-302`)
            if self.is_handler_like
                && matches!(method.as_str(), "read_to_end" | "read_to_string")
                && !recv_lower.contains(".take(")
                && (recv_vars.iter().any(|v| self.network_stream_vars.contains(v))
                    || recv_lower.contains("tcpstream")
                    || recv_lower.contains("unixstream")
                    || recv_lower.contains("tlsstream")
                    || recv_lower.contains("incoming"))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::UnboundedStreamReadToEndDos,
                        detail: format!(
                            "Handler `{}` calls unbounded `.{method}()` on network/request stream `{}` without `.take(MAX_BYTES)`.",
                            self.fn_name,
                            compact_expr_snippet(&emc.receiver)
                        ),
                        witness: "Multi-gigabyte network stream grows buffer until process OOM abort.".into(),
                        span: span.clone(),
                    },
                );
            }
            if self.is_handler_like
                && method == "collect"
                && emc.args.is_empty()
                && recv_vars.iter().any(|v| self.network_stream_vars.contains(v))
                && !recv_lower.contains("limited::new")
                && !self.saw_explicit_body_limit_layer
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::UnboundedStreamReadToEndDos,
                        detail: format!(
                            "Handler `{}` collects raw `Incoming`/`Body` `{}` into memory without `http_body_util::Limited`.",
                            self.fn_name,
                            compact_expr_snippet(&emc.receiver)
                        ),
                        witness: "Unbounded streaming HTTP body exhausts server RAM in a single request.".into(),
                        span: span.clone(),
                    },
                );
            }
            // 34. CORS `AllowOrigin::mirror_request()` / `predicate(|_, _| true)` or reverse-order `.allow_credentials(true).allow_origin(Any)` (`WARD-CORSMIRROR-306`)
            if !matches!(self.fn_name.as_str(), "permissive" | "very_permissive")
                && method == "allow_credentials"
                && arg0_l == "true"
                && (recv_lower.contains("mirror_request")
                    || (recv_lower.contains("alloworigin::predicate")
                        && recv_lower.contains("true")))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::CorsOriginReflectionWithCredentials,
                        detail: "CORS reflects caller `Origin` (`mirror_request` / unconditional `predicate`) with `allow_credentials(true)`.".into(),
                        witness: "Arbitrary attacker origin receives `Access-Control-Allow-Origin: <evil>` + `Access-Control-Allow-Credentials: true`.".into(),
                        span: span.clone(),
                    },
                );
            }
            if !matches!(self.fn_name.as_str(), "permissive" | "very_permissive")
                && method == "allow_origin"
                && recv_lower.contains("allow_credentials(true)")
                && (arg0_l == "any"
                    || arg0_l.ends_with("::any")
                    || arg0_l.contains("mirror_request")
                    || (arg0_l.contains("predicate") && arg0_l.contains("true")))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::CorsOriginReflectionWithCredentials,
                        detail: format!(
                            "CORS `.allow_credentials(true).allow_origin({})` permits arbitrary credentialed cross-origin requests.",
                            emc.args.first().map(compact_expr_snippet).unwrap_or_default()
                        ),
                        witness: "Any external origin can issue authenticated cross-site requests and read responses.".into(),
                        span: span.clone(),
                    },
                );
            }
            // 35. HKDF domain-separation `info` collision across multiple `.expand(info, okm)` calls (`WARD-HKDFEMPTY-309`)
            if method == "expand" && emc.args.len() >= 2 {
                let is_hkdf = recv_lower.contains("hkdf")
                    || recv_lower.contains("prk")
                    || recv_vars.iter().any(|v| {
                        let vl = v.to_ascii_lowercase();
                        vl.contains("hkdf")
                            || vl.contains("prk")
                            || self.var_types.get(v).is_some_and(|t| {
                                let tl = t.to_ascii_lowercase();
                                tl.contains("hkdf") || tl.contains("prk")
                            })
                    });
                if is_hkdf {
                    if let Some(info_label) = extract_const_hkdf_info_label(&emc.args[0]) {
                        let recv_key = compact_expr_snippet(&emc.receiver);
                        if !self
                            .hkdf_expand_labels
                            .insert((recv_key.clone(), info_label.clone()))
                        {
                            self.push_stmt(
                                cur,
                                IrStmt::ConfigFinding {
                                    rule: RuleId::HkdfDomainSeparationCollision,
                                    detail: format!(
                                        "HKDF `{recv_key}.expand({info_label}, ...)` reuses identical `info` context label across multiple subkey derivations."
                                    ),
                                    witness: "Identical `(PRK, info)` inputs derive identical output key material for distinct cryptographic keys.".into(),
                                    span: span.clone(),
                                },
                            );
                        }
                    }
                }
            }
            // 36. Track TLS 1.3 early-data anti-replay check (`WARD-TLS13EARLY-310`) & IMDSv2 token header (`WARD-IMDSV1-314`)
            if method.contains("anti_replay") || method.contains("strike_register") || method.contains("check_replay") {
                self.saw_early_data_replay_guard = true;
            }
            if method == "header"
                && arg0_l.contains("x-aws-ec2-metadata-token")
            {
                self.saw_imdsv2_token = true;
            }
            // 37. Security/audit channel `.try_send(...).ok()` silent drop (`WARD-AUDITDROP-312`)
            if method == "ok" && emc.args.is_empty() && expr_is_audit_channel_send(&emc.receiver) {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::SecurityAuditChannelSilentDrop,
                        detail: format!(
                            "Security/audit event `{}.ok()` silently discards channel send failure.",
                            compact_expr_snippet(&emc.receiver)
                        ),
                        witness: "Audit channel saturation drops security records silently without backpressure or alerting.".into(),
                        span: span.clone(),
                    },
                );
            }
            // 38. AWS STS `assume_role().role_arn(tainted).send()` missing `.external_id(...)` (`WARD-STSCONFUSED-313`)
            if method == "role_arn"
                && (recv_lower.contains("assume_role") || recv_lower.contains("sts"))
                && !emc.args.is_empty()
                && !expr_is_string_literal(&emc.args[0])
                && !recv_lower.contains(".external_id(")
            {
                // Check if `.external_id(` is chained later? Defer if chained, or check on `.send()`!
            }
            if method == "send"
                && recv_lower.contains("assume_role")
                && recv_lower.contains(".role_arn(")
                && !recv_lower.contains(".external_id(")
            {
                if let Some(arn_ids) = extract_chained_role_arn_idents(&emc.receiver) {
                    if !arn_ids.is_empty() {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::AwsStsAssumeRoleMissingExternalId,
                                sink_name: "sts.assume_role().send()".into(),
                                arg_vars: arn_ids,
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 39. HTTP/2 unbounded `max_concurrent_streams(None | u32::MAX)` or excessive `max_frame_size` (`WARD-HTTP2LIMIT-317`)
            if matches!(
                method.as_str(),
                "http2_max_concurrent_streams" | "max_concurrent_streams"
            ) && (arg0_l == "none"
                || arg0_l.contains("u32::max")
                || arg0_l.contains("usize::max"))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::Http2UnboundedStreamsOrWindowSize,
                        detail: format!(
                            "HTTP/2 `.{method}({})` removes concurrent stream cap (Rapid Reset / stream multiplexing DoS).",
                            emc.args.first().map(compact_expr_snippet).unwrap_or_default()
                        ),
                        witness: "Single HTTP/2 client can open unlimited concurrent streams on one TCP connection (CVE-2023-44487).".into(),
                        span: span.clone(),
                    },
                );
            }
            if matches!(method.as_str(), "http2_max_frame_size" | "max_frame_size") {
                if let Some(a0) = emc.args.first() {
                    if expr_int_value(a0).is_some_and(|n| n > 4 * 1024 * 1024) {
                        self.push_stmt(
                            cur,
                            IrStmt::ConfigFinding {
                                rule: RuleId::Http2UnboundedStreamsOrWindowSize,
                                detail: format!(
                                    "HTTP/2 `.{method}({})` configures frame size > 4 MiB.",
                                    compact_expr_snippet(a0)
                                ),
                                witness: "Oversized HTTP/2 frame buffer allocation amplifies per-connection memory exhaustion.".into(),
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
            // 40. Prompt template `.render_str(&tainted, ...)` (`WARD-PROMPTFMT-287`)
            if matches!(method.as_str(), "render_str" | "from_template")
                && !emc.args.is_empty()
                && !expr_is_string_literal(&emc.args[0])
                && (recv_lower.contains("prompt")
                    || self.fn_name.to_ascii_lowercase().contains("prompt")
                    || self.fn_name.to_ascii_lowercase().contains("agent")
                    || self.fn_name.to_ascii_lowercase().contains("llm"))
            {
                let ids = collect_expr_idents(&emc.args[0]);
                if !ids.is_empty() {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::PromptTemplateFormatInjection,
                            sink_name: format!(".{method}()"),
                            arg_vars: ids,
                            statically_safe_reason: None,
                            span: span.clone(),
                        },
                    );
                }
            }
        }

        // Redis `cmd("EVAL").arg(tainted)` Lua injection (`WARD-REDISEVAL-209`) & `pipe.cmd(tainted)` (`WARD-REDISRESP-210`)
        if !self.is_test && method == "arg" && !emc.args.is_empty() {
            let is_redis_eval = recv_lower.contains("cmd(\"eval\")")
                || recv_lower.contains("cmd(\"eval_ro\")")
                || recv_lower.contains("cmd(\"evalsha\")")
                || recv_lower.contains("cmd(\"fcall\")")
                || recv_lower.contains("cmd(\"eval_ro\"")
                || recv_lower.contains("cmd(\"eval\"");
            if is_redis_eval && !expr_is_string_literal(&emc.args[0]) {
                let ids = collect_expr_idents(&emc.args[0]);
                if !ids.is_empty() {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::RedisLuaEvalInjection,
                            sink_name: "redis::cmd(\"EVAL\").arg()".into(),
                            arg_vars: ids,
                            statically_safe_reason: None,
                            span: span.clone(),
                        },
                    );
                    return cur;
                }
            }
        }
        if !self.is_test
            && method == "cmd"
            && !emc.args.is_empty()
            && (recv_lower.contains("pipe") || recv_lower.contains("redis"))
            && !expr_is_string_literal(&emc.args[0])
        {
            let ids = collect_expr_idents(&emc.args[0]);
            if !ids.is_empty() {
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::RedisRawRespInjection,
                        sink_name: "redis::Pipeline::cmd()".into(),
                        arg_vars: ids,
                        statically_safe_reason: None,
                        span: span.clone(),
                    },
                );
                return cur;
            }
        }

        // Unbounded ORM pagination limit (`WARD-PAGINATION-206`)
        if !self.is_test && self.is_handler_like {
            let page_arg_idx = if method == "paginate" && emc.args.len() >= 2 {
                Some(1)
            } else if !emc.args.is_empty()
                && (matches!(method.as_str(), "per_page" | "page_size")
                    || (method == "limit"
                        && (recv_lower.contains("find")
                            || recv_lower.contains("select")
                            || recv_lower.contains("query")
                            || recv_lower.contains("entity")
                            || recv_lower.contains("table")
                            || recv_lower.contains("filter")
                            || recv_lower.contains("sea_orm")
                            || recv_lower.contains("diesel"))))
            {
                Some(0)
            } else {
                None
            };
            if let Some(pidx) = page_arg_idx {
                let parg = &emc.args[pidx];
                let ps = compact_expr_snippet(parg);
                if !expr_is_int_literal(parg)
                    && !ps.contains(".min(")
                    && !ps.contains(".clamp(")
                {
                    let ids = collect_expr_idents(parg);
                    if !ids.is_empty() {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::UnboundedPaginationLimit,
                                sink_name: format!("ORM .{method}()"),
                                arg_vars: ids,
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
                }
            }
        }

        // Unrestricted upload filename flowing into object storage `.put_object()` / `.key()` / `.put()` (`WARD-UPLOAD-059`)
        if !self.is_test
            && matches!(method.as_str(), "key" | "put" | "put_object" | "upload")
            && !emc.args.is_empty()
            && !expr_is_string_literal(&emc.args[0])
        {
            let a0_ids = collect_expr_idents(&emc.args[0]);
            if !a0_ids.is_empty() {
                let (inline_san, _) = infer_expr_sanitization(&emc.args[0], self.registry);
                if !inline_san.intersects(TaintMask::UPLOAD) {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::UnrestrictedFileUpload,
                            sink_name: format!("object_storage.{method}()"),
                            arg_vars: a0_ids,
                            statically_safe_reason: None,
                            span: span.clone(),
                        },
                    );
                }
            }
        }

        // 2. Declarative Registry Method-Sink Lookup (SQL, SSTI, Script eval, LDAP, Email, CSV, XML, Upload)
        if let Some(spec) = self.registry.lookup_method_sink(&method, &recv_lower) {
            let is_unsafe_mem_method = spec.rule == RuleId::UnsafeOutOfBoundsWrite
                && matches!(
                    method.as_str(),
                    "set_len"
                        | "get_unchecked_mut"
                        | "copy_from_nonoverlapping"
                        | "copy_to_nonoverlapping"
                        | "write_bytes"
                );
            if is_unsafe_mem_method && !self.in_unsafe {
                // Safe stdlib/filesystem methods with the same name (e.g. `std::fs::File::set_len`)
                // cannot compile as `unsafe fn Vec::set_len` outside an `unsafe` block.
            } else if is_unsafe_mem_method
                && method == "set_len"
                && emc.args.first().is_some_and(|a| {
                    extract_base_receiver_ident(&emc.receiver)
                        .and_then(|v| self.vec_capacity_vars.get(&v))
                        .is_some_and(|cap| expr_single_ident(a).as_deref() == Some(cap.as_str()))
                })
            {
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: spec.rule,
                        sink_name: format!(".{method}()"),
                        arg_vars: Vec::new(),
                        statically_safe_reason: Some(
                            "Vec::set_len matches exact capacity allocated via Vec::with_capacity".into(),
                        ),
                        span,
                    },
                );
                return cur;
            } else if spec.rule == RuleId::UnrestrictedFileUpload && emc.args.is_empty() {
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
                    let (inline_san, inline_note) =
                        infer_expr_sanitization(target_arg, self.registry);
                    if !spec.rule.required_taint().is_empty()
                        && inline_san.intersects(spec.rule.required_taint())
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: spec.rule,
                                sink_name: format!(".{method}()"),
                                arg_vars: Vec::new(),
                                statically_safe_reason: Some(
                                    inline_note.unwrap_or_else(|| "inline sanitizer clears taint".into()),
                                ),
                                span,
                            },
                        );
                        return cur;
                    }
                    let target_ids = collect_expr_idents(target_arg);
                    // Prove `.split_at()` safe when preceded by ASCII validation (`.to_str()` on HTTP HeaderValue / `.is_ascii()`)
                    // paired with an explicit non-empty check (`is_empty()`).
                    let split_at_safe = spec.rule == RuleId::UntrustedSplitAtPanic
                        && (recv_lower.contains(".to_str()") || recv_lower.contains(".is_ascii()"))
                        && recv_lower.contains("is_empty()");
                    let method_safe_reason = if split_at_safe {
                        Some("ASCII-validated non-empty string split_at".into())
                    } else if spec.rule == RuleId::AgentToolArbitraryEvalOrCodeExec
                        && self.saw_script_sandbox_limit
                    {
                        Some("script engine configured with explicit sandbox operation/memory limits".into())
                    } else if spec.rule == RuleId::UnvalidatedModelWeightDownload
                        && self.saw_model_digest_verify
                    {
                        Some("model weight verified against cryptographic digest".into())
                    } else {
                        None
                    };
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: spec.rule,
                            sink_name: format!(".{method}()"),
                            arg_vars: target_ids.clone(),
                            statically_safe_reason: method_safe_reason,
                            span: span.clone(),
                        },
                    );
                    if matches!(spec.rule, RuleId::CodeScriptInjection | RuleId::CommandInjection) {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::UnsandboxedLlmCodeExec,
                                sink_name: format!("LLM -> .{method}()"),
                                arg_vars: target_ids.clone(),
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                        if spec.rule == RuleId::CodeScriptInjection && !self.saw_script_sandbox_limit {
                            self.push_stmt(
                                cur,
                                IrStmt::Sink {
                                    rule: RuleId::AgentToolArbitraryEvalOrCodeExec,
                                    sink_name: format!("Agent -> .{method}()"),
                                    arg_vars: target_ids.clone(),
                                    statically_safe_reason: None,
                                    span: span.clone(),
                                },
                            );
                        }
                    }
                    if matches!(spec.rule, RuleId::SqlInjection | RuleId::SeaOrmRawExprInjection) {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::LlmOutputToSqlInjection,
                                sink_name: format!("LLM -> .{method}()"),
                                arg_vars: target_ids.clone(),
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
                    if spec.rule == RuleId::Ssrf {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::LlmOutputToSsrf,
                                sink_name: format!("LLM -> .{method}()"),
                                arg_vars: target_ids.clone(),
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
                    if self.is_mcp_resource_handler
                        && matches!(spec.rule, RuleId::PathTraversal | RuleId::Ssrf)
                    {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::McpResourceReadUnvalidatedUri,
                                sink_name: format!("MCP read_resource -> .{method}()"),
                                arg_vars: target_ids.clone(),
                                statically_safe_reason: None,
                                span: span.clone(),
                            },
                        );
                    }
                    if self.is_mcp_jsonrpc_handler
                        || target_ids.iter().any(|v| self.mcp_jsonrpc_vars.contains(v))
                    {
                        if spec.rule == RuleId::CommandInjection {
                            self.push_stmt(
                                cur,
                                IrStmt::Sink {
                                    rule: RuleId::McpJsonRpcArgsToCommand,
                                    sink_name: format!("MCP tools/call -> .{method}()"),
                                    arg_vars: target_ids.clone(),
                                    statically_safe_reason: None,
                                    span: span.clone(),
                                },
                            );
                        } else if spec.rule == RuleId::PathTraversal {
                            self.push_stmt(
                                cur,
                                IrStmt::Sink {
                                    rule: RuleId::McpJsonRpcArgsToFsTraversal,
                                    sink_name: format!("MCP tools/call -> .{method}()"),
                                    arg_vars: target_ids.clone(),
                                    statically_safe_reason: None,
                                    span: span.clone(),
                                },
                            );
                        } else if spec.rule == RuleId::Ssrf {
                            self.push_stmt(
                                cur,
                                IrStmt::Sink {
                                    rule: RuleId::McpJsonRpcArgsToSsrf,
                                    sink_name: format!("MCP tools/call -> .{method}()"),
                                    arg_vars: target_ids.clone(),
                                    statically_safe_reason: None,
                                    span: span.clone(),
                                },
                            );
                        } else if matches!(
                            spec.rule,
                            RuleId::SqlInjection
                                | RuleId::SeaOrmRawExprInjection
                                | RuleId::DynamicSqlWhereFormat
                                | RuleId::DynamicSqlTableOrColumnFormat
                        ) {
                            self.push_stmt(
                                cur,
                                IrStmt::Sink {
                                    rule: RuleId::McpJsonRpcArgsToSql,
                                    sink_name: format!("MCP tools/call -> .{method}()"),
                                    arg_vars: target_ids,
                                    statically_safe_reason: None,
                                    span,
                                },
                            );
                        }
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
                        arg_vars: ids.clone(),
                        statically_safe_reason: None,
                        span: span.clone(),
                    },
                );
                if self.is_mcp_tool {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::McpToolCommandInjection,
                            sink_name: format!("MCP tool -> Command::shell.{method}()"),
                            arg_vars: ids.clone(),
                            statically_safe_reason: None,
                            span: span.clone(),
                        },
                    );
                }
                if self.is_mcp_jsonrpc_handler
                    || ids.iter().any(|v| self.mcp_jsonrpc_vars.contains(v))
                {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::McpJsonRpcArgsToCommand,
                            sink_name: format!("MCP tools/call -> Command::shell.{method}()"),
                            arg_vars: ids,
                            statically_safe_reason: None,
                            span,
                        },
                    );
                }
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
            let is_http_client = recv_looks_like_http_client(&emc.receiver)
                || recv_vars.iter().any(|v| self.http_client_vars.contains(v));
            let url_arg_idx = if method == "request" && emc.args.len() >= 2 {
                1
            } else {
                0
            };
            // Distinguish 2-arg JSON-RPC calls `client.request("rpc_method", (params,))` from
            // HTTP `reqwest::Client::request(Method::GET, url)`: if arg 0 is a non-HTTP-verb
            // string literal or arg 1 is a tuple literal, arg 1 is RPC params, not a URL.
            let is_rpc_request = method == "request"
                && emc.args.len() >= 2
                && (matches!(&emc.args[1], Expr::Tuple(_))
                    || matches!(
                        &emc.args[0],
                        Expr::Lit(ExprLit { lit: Lit::Str(ls), .. })
                        if !matches!(
                            ls.value().to_ascii_uppercase().as_str(),
                            "GET" | "POST" | "PUT" | "PATCH" | "DELETE" | "HEAD" | "OPTIONS" | "CONNECT" | "TRACE"
                        )
                    ));
            if is_http_client && !is_rpc_request && !expr_is_string_literal(&emc.args[url_arg_idx]) {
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
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::LlmOutputToSsrf,
                        sink_name: format!("LLM -> HttpClient::{method}()"),
                        arg_vars: ids.clone(),
                        statically_safe_reason: None,
                        span: span.clone(),
                    },
                );
                if self.is_mcp_resource_handler {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::McpResourceReadUnvalidatedUri,
                            sink_name: format!("MCP read_resource HttpClient::{method}()"),
                            arg_vars: ids.clone(),
                            statically_safe_reason: None,
                            span: span.clone(),
                        },
                    );
                }
                if self.is_agent_fetcher {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::AgentFetcherSsrf,
                            sink_name: format!("Agent fetcher HttpClient::{method}()"),
                            arg_vars: ids.clone(),
                            statically_safe_reason: None,
                            span: span.clone(),
                        },
                    );
                }
                if self.is_mcp_jsonrpc_handler
                    || ids.iter().any(|v| self.mcp_jsonrpc_vars.contains(v))
                {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::McpJsonRpcArgsToSsrf,
                            sink_name: format!("MCP tools/call -> HttpClient::{method}()"),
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
            // Skip infallible static/system constructors, server-configured app state lookups
            // (`req.rocket().state::<T>()`, `.app_data::<T>()`) and already-parsed `Uri::path_and_query()`.
            let is_server_state_lookup = recv_txt.contains(".state::<")
                || recv_txt.ends_with(".state()")
                || recv_txt.contains(".app_data::<")
                || recv_txt.ends_with(".app_data()")
                || recv_txt.contains(".extensions().get::<")
                || recv_txt.contains(".extensions().get(");
            let is_valid_uri_rebuild = recv_txt.contains("uri::builder()")
                && recv_txt.contains(".path_and_query(")
                && recv_txt.contains(".uri().path_and_query()");
            let is_infallible_split_next = expr_is_infallible_split_next(
                &emc.receiver,
                &self.nonempty_split_iter_vars,
            );
            let is_some_wrapped_state = expr_unwrap_base_in_set(
                &emc.receiver,
                &self.option_some_wrapped_vars,
            );
            if !recv_txt.contains("systemtime")
                && !recv_txt.contains("from_static")
                && !recv_txt.contains("serde_json::to_")
                && !is_server_state_lookup
                && !is_valid_uri_rebuild
                && !is_infallible_split_next
                && !is_some_wrapped_state
            {
                // For `Response::builder().status(...).header(...).body(payload).expect(...)`,
                // `.body(payload)` itself never fails due to `payload`; only untrusted `.status()`/`.header()`/`.uri()` can error.
                let effective_vars = if let Some(builder_meta_vars) =
                    extract_http_response_builder_fallible_vars(&emc.receiver)
                {
                    builder_meta_vars
                } else {
                    recv_vars
                };
                if !effective_vars.is_empty() {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::RemotePanicDos,
                            sink_name: format!(".{method}() on untrusted value"),
                            arg_vars: effective_vars,
                            statically_safe_reason: None,
                            span,
                        },
                    );
                }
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
            vars.extend(arg_vars.clone());
            self.push_stmt(
                cur,
                IrStmt::Sink {
                    rule: RuleId::UnsafeTaintedReach,
                    sink_name: format!("unsafe .{method}()"),
                    arg_vars: vars,
                    statically_safe_reason: None,
                    span: span.clone(),
                },
            );
            if matches!(method.as_str(), "get_unchecked" | "get_unchecked_mut")
                && !emc.args.is_empty()
                && !expr_is_int_literal(&emc.args[0])
            {
                let idx_vars = collect_expr_idents(&emc.args[0]);
                if !idx_vars.is_empty() {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::NonZeroOrUnreachableUncheckedTainted,
                            sink_name: format!("unsafe .{method}()"),
                            arg_vars: idx_vars,
                            statically_safe_reason: None,
                            span,
                        },
                    );
                }
            }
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
                let (true_facts, _) = extract_condition_guards_with_regex(
                    &cond,
                    self.regex_patterns,
                    &self.local_regex_patterns,
                );
                for fact in true_facts {
                    self.push_stmt(
                        cur,
                        IrStmt::Guard {
                            fact,
                            span: self.span_of(mac),
                        },
                    );
                }
                let (bounded_true, _) = extract_range_bounded_vars(&cond);
                self.range_bounded_vars.extend(bounded_true);
            }
        }
        if matches!(name.as_str(), "assert_eq" | "debug_assert_eq") {
            let toks = mac.tokens.to_string().replace(' ', "");
            if toks.contains("size_of::<") && (toks.ends_with(",0") || toks.contains(",0,")) {
                self.saw_zst_size_assert = true;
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
        // `no_std` interrupt handler panicking macros (`WARD-ISRPANIC-259`)
        if self.is_interrupt_handler
            && !self.is_test
            && matches!(
                name.as_str(),
                "panic" | "todo" | "unimplemented" | "unreachable" | "assert" | "assert_eq" | "assert_ne"
            )
        {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::NoStdPanicInInterruptHandler,
                    detail: format!("`{name}!()` inside interrupt/exception handler `{}` can panic and halt firmware.", self.fn_name),
                    witness: "Panic inside an ISR halts or double-faults the embedded system.".into(),
                    span: self.span_of(mac),
                },
            );
        }
        // Inline assembly (`asm!`) taking untrusted runtime operand (`WARD-INLINEASM-256`)
        if !self.is_test && matches!(name.as_str(), "asm" | "naked_asm") {
            let asm_vars = extract_inline_asm_runtime_vars(&mac.tokens);
            if !asm_vars.is_empty() {
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::InlineAsmUntrustedInput,
                        sink_name: format!("{name}!(...)"),
                        arg_vars: asm_vars,
                        statically_safe_reason: None,
                        span: self.span_of(mac),
                    },
                );
            }
        }
        // Detect non-cancel-safe futures inside `tokio::select!` (`WARD-SELECTCANCEL-123`).
        // Inspect ONLY polled branch futures (before `=>` at top-level depth), NOT arm handler
        // bodies after `=> { ... }` which only execute once the branch has already completed.
        if !self.is_test && name == "select" {
            let mpath = mac
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect::<Vec<_>>()
                .join("::");
            if (mpath == "select" || mpath.ends_with("tokio::select"))
                && select_polled_futures_have_cancel_hazard(&mac.tokens)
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
        let catch_unwind_effective = self.in_catch_unwind && self.panic_abort_profile.is_none();
        if self.is_extern_c
            && !catch_unwind_effective
            && !self.is_test
            && matches!(name.as_str(), "panic" | "todo" | "unimplemented" | "unreachable")
        {
            let (detail, witness) = match (self.panic_abort_profile, self.in_catch_unwind) {
                (Some(prof), true) => (
                    format!(
                        "`{name}!()` invoked inside `extern \"C\"` function: `std::panic::catch_unwind` is a no-op because `Cargo.toml` sets `{prof} panic = \"abort\"`."
                    ),
                    format!(
                        "Under `{prof} panic = \"abort\"`, `catch_unwind` cannot catch panics and `{name}!()` immediately aborts the host process instead of returning a C error code."
                    ),
                ),
                (Some(prof), false) => (
                    format!(
                        "`{name}!()` invoked inside `extern \"C\"` function under `{prof} panic = \"abort\"` (`catch_unwind` cannot catch panics in abort mode)."
                    ),
                    format!(
                        "Under `{prof} panic = \"abort\"`, `{name}!()` inside `extern \"C\"` immediately aborts the host process; return an explicit C error code via `match`, `Option` or `Result`."
                    ),
                ),
                (None, _) => (
                    format!("`{name}!()` invoked inside `extern \"C\"` function without `catch_unwind`."),
                    "Unwinding across plain `extern \"C\"` forces an immediate process abort on Rust 1.81+ (and undefined behavior on pre-1.81 toolchains).".into(),
                ),
            };
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::FfiUncaughtPanicUb,
                    detail,
                    witness,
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
                        vars: logged_vars.clone(),
                        macro_name: name.clone(),
                        snippet,
                        span: self.span_of(mac),
                    },
                );
                // Sensitive PII logged in cleartext (`WARD-PIILOG-199`)
                if let Some(pii_var) = logged_vars.iter().find(|v| is_sensitive_pii_var_name(v)) {
                    self.push_stmt(
                        cur,
                        IrStmt::ConfigFinding {
                            rule: RuleId::SensitivePiiInLogs,
                            detail: format!("Sensitive PII variable `{pii_var}` logged directly in `{name}!(...)`."),
                            witness: format!("Cleartext `{pii_var}` persists in log aggregators, violating GDPR/PCI-DSS."),
                            span: self.span_of(mac),
                        },
                    );
                }
                // Terminal ANSI escape injection (`WARD-ANSIINJ-164`)
                if self.is_handler_like
                    && matches!(name.as_str(), "println" | "eprintln" | "print" | "eprint")
                {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::TerminalEscapeInjection,
                            sink_name: format!("{name}!(untrusted handler input)"),
                            arg_vars: logged_vars.clone(),
                            statically_safe_reason: None,
                            span: self.span_of(mac),
                        },
                    );
                }
                // Log forging with untrusted newlines in audit/auth logs (`WARD-LOGFORGE-163`)
                if self.is_handler_like
                    && matches!(name.as_str(), "info" | "warn" | "error" | "debug")
                {
                    let fn_l = self.fn_name.to_ascii_lowercase();
                    let fmt_l = extract_first_format_literal(&mac.tokens)
                        .unwrap_or_default()
                        .to_ascii_lowercase();
                    let is_security_log = fn_l.contains("audit")
                        || fn_l.contains("login")
                        || fn_l.contains("signin")
                        || fn_l.contains("security")
                        || fmt_l.contains("audit")
                        || fmt_l.contains("login")
                        || fmt_l.contains("auth ");
                    if is_security_log {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::LogForgingUntrustedNewlines,
                                sink_name: format!("{name}!(security/audit log)"),
                                arg_vars: logged_vars,
                                statically_safe_reason: None,
                                span: self.span_of(mac),
                            },
                        );
                    }
                }
            }
        }
        // MongoDB `bson::doc!` `$where`/`$regex`/`$expr`/`$function` operator injection (`WARD-MONGOOP-211`)
        if !self.is_test && name == "doc" {
            let toks = mac.tokens.to_string();
            let toks_l = toks.to_ascii_lowercase();
            let toks_compact = toks_l.replace(' ', "");
            let has_danger_op = toks_l.contains("\"$where\"")
                || toks_l.contains("\"$regex\"")
                || toks_l.contains("\"$expr\"")
                || toks_l.contains("\"$function\"")
                || toks_l.contains("\"$accumulator\"");
            if has_danger_op
                && !toks_compact.contains("regex::escape")
                && !toks_compact.contains("escape_regex")
            {
                let mut set = HashSet::new();
                let mut vars = Vec::new();
                extract_macro_idents(&mac.tokens, &mut set, &mut vars);
                if !vars.is_empty() {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::MongoDbOperatorInjection,
                            sink_name: "mongodb::bson::doc!($where/$regex/$expr)".into(),
                            arg_vars: vars,
                            statically_safe_reason: None,
                            span: self.span_of(mac),
                        },
                    );
                }
            }
        }
        // MiniJinja `minijinja::render!(tpl, ...)` macro SSTI (`WARD-MINIJINJA-217`)
        if !self.is_test && name == "render" {
            let mpath = mac
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect::<Vec<_>>()
                .join("::");
            let toks = mac.tokens.to_string();
            if mpath == "minijinja::render" || (mpath == "render" && toks.contains("=>")) {
                if extract_first_format_literal(&mac.tokens).is_some() {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::MiniJinjaMacroSsti,
                            sink_name: "minijinja::render!()".into(),
                            arg_vars: Vec::new(),
                            statically_safe_reason: Some("compile-time literal MiniJinja template".into()),
                            span: self.span_of(mac),
                        },
                    );
                } else {
                    let first_part = toks.split(',').next().unwrap_or(&toks).trim();
                    if let Ok(first_expr) = syn::parse_str::<Expr>(first_part) {
                        let vars = collect_expr_idents(&first_expr);
                        if !vars.is_empty() {
                            self.push_stmt(
                                cur,
                                IrStmt::Sink {
                                    rule: RuleId::MiniJinjaMacroSsti,
                                    sink_name: "minijinja::render!(dynamic template)".into(),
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
        // HTTP header / Content-Disposition / Set-Cookie / Host Header / CRLF / GraphQL / SVG / SQL WHERE / LIKE / JSON injection via `format!(...)`
        if name == "format" && !self.is_test {
            if let Some(first_lit) = extract_first_format_literal(&mac.tokens) {
                let lower = first_lit.to_ascii_lowercase();
                let trimmed_l = lower.trim();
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
                if (lower.starts_with("https://") || lower.starts_with("http://"))
                    && vars.iter().any(|v| self.forwarded_host_vars.contains(v))
                {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::ForwardedHostHeaderUrlPoisoning,
                            sink_name: "format!(X-Forwarded-Host URL)".into(),
                            arg_vars: vars.clone(),
                            statically_safe_reason: None,
                            span: self.span_of(mac),
                        },
                    );
                }
                if (lower.contains("filename=")
                    || lower.contains("set-cookie:")
                    || lower.contains("http/1.1 ")
                    || lower.contains("http/1.0 "))
                    && !vars.is_empty()
                {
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
                // Raw CRLF HTTP response splitting (`WARD-CRLF-159`)
                if first_lit.contains("\r\n")
                    && (lower.contains("http/1.")
                        || lower.contains("location:")
                        || lower.contains("set-cookie:")
                        || lower.contains("content-type:"))
                    && !vars.is_empty()
                {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::RawCrlfResponseSplit,
                            sink_name: "format!(raw HTTP CRLF response)".into(),
                            arg_vars: vars.clone(),
                            statically_safe_reason: None,
                            span: self.span_of(mac),
                        },
                    );
                }
                // Dynamic GraphQL query/mutation string interpolation (`WARD-GQLINJ-162`).
                // In Rust `format!()`, literal GraphQL selection-set braces MUST be escaped as `{{`/`}}`,
                // distinguishing GraphQL documents from plain English messages starting with "Subscription ... {var}".
                let looks_like_gql = (trimmed_l.starts_with("query ")
                    || trimmed_l.starts_with("query{")
                    || trimmed_l.starts_with("mutation ")
                    || trimmed_l.starts_with("mutation{")
                    || trimmed_l.starts_with("subscription ")
                    || trimmed_l.starts_with("subscription{")
                    || lower.contains("query {{")
                    || lower.contains("mutation {{"))
                    && lower.contains("{{")
                    && lower.contains("}}");
                if looks_like_gql && !vars.is_empty() {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::GraphqlDynamicQueryFormat,
                            sink_name: "format!(GraphQL query/mutation)".into(),
                            arg_vars: vars.clone(),
                            statically_safe_reason: None,
                            span: self.span_of(mac),
                        },
                    );
                }
                // Untrusted SVG interpolation (`WARD-SVGXSS-166`)
                if lower.contains("<svg")
                    && (lower.contains("</svg>") || lower.contains("xmlns=") || lower.contains("viewbox="))
                    && !vars.is_empty()
                {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::UntrustedSvgHtmlRender,
                            sink_name: "format!(<svg> markup)".into(),
                            arg_vars: vars.clone(),
                            statically_safe_reason: None,
                            span: self.span_of(mac),
                        },
                    );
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
                // Dynamic SQL WHERE/AND/OR/HAVING clause interpolation (`WARD-SQLWHERE-167`)
                let looks_like_dyn_where = (lower.contains("where {")
                    || lower.contains(" and {")
                    || lower.contains(" or {")
                    || lower.contains("having {"))
                    && (lower.contains("select ")
                        || lower.contains("delete from ")
                        || lower.contains("update ")
                        || lower.starts_with("where "));
                if looks_like_dyn_where && !vars.is_empty() {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::DynamicSqlWhereFormat,
                            sink_name: "format!(dynamic SQL WHERE/AND/OR clause)".into(),
                            arg_vars: vars.clone(),
                            statically_safe_reason: None,
                            span: self.span_of(mac),
                        },
                    );
                }
                // Unescaped SQL LIKE wildcard pattern (`format!("%{}%", q)` or `LIKE '%{}%'`) (`WARD-SQLLIKE-168`)
                let is_like_wildcard = lower.contains("like '%{")
                    || lower.contains("ilike '%{")
                    || (self.is_handler_like
                        && (trimmed_l == "%{}%"
                            || (trimmed_l.starts_with("%{") && trimmed_l.ends_with("}%"))));
                if is_like_wildcard && !vars.is_empty() {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::UnescapedSqlLikeWildcard,
                            sink_name: "format!(SQL LIKE '%{}%' wildcard)".into(),
                            arg_vars: vars.clone(),
                            statically_safe_reason: None,
                            span: self.span_of(mac),
                        },
                    );
                }
                // Manual JSON string assembly (`format!("{{\"key\":\"{}\"}}", v)`) (`WARD-JSONINJ-169`)
                let looks_like_manual_json = trimmed_l.starts_with('{')
                    && trimmed_l.ends_with('}')
                    && (first_lit.contains("\":\"{") || first_lit.contains("\": \"{"))
                    && !vars.is_empty();
                if looks_like_manual_json {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::ManualJsonStringFormat,
                            sink_name: "format!(manual JSON string)".into(),
                            arg_vars: vars.clone(),
                            statically_safe_reason: None,
                            span: self.span_of(mac),
                        },
                    );
                }
                // LDAP Distinguished Name interpolation (`WARD-LDAPDN-212`)
                let looks_like_ldap_dn = lower.contains("dc=")
                    && (lower.contains("uid={")
                        || lower.contains("cn={")
                        || lower.contains("ou={")
                        || lower.contains("sn={")
                        || lower.contains("mail={")
                        || lower.contains("o={"));
                if looks_like_ldap_dn && !vars.is_empty() {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::LdapDnInjection,
                            sink_name: "format!(LDAP Distinguished Name)".into(),
                            arg_vars: vars.clone(),
                            statically_safe_reason: None,
                            span: self.span_of(mac),
                        },
                    );
                }
                // Raw Redis RESP protocol frame interpolation (`WARD-REDISRESP-210`)
                if first_lit.starts_with('*') && first_lit.contains("\r\n$") && !vars.is_empty() {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::RedisRawRespInjection,
                            sink_name: "format!(raw Redis RESP wire frame)".into(),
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
    if let Ok(Lit::Str(s)) = attr.parse_args::<Lit>() {
        return Some((method.to_string(), s.value()));
    }
    // Support Rocket multi-argument route attributes like `#[post("/items", data = "<req>")]`
    if let Ok(list) = attr.meta.require_list() {
        if let Some(first_lit) = extract_first_format_literal(&list.tokens) {
            if first_lit.starts_with('/') {
                return Some((method.to_string(), first_lit));
            }
        }
    }
    None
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
    let is_form = ty.starts_with("Form<") || ty.contains("::Form<") || ty.contains("<Form<");
    ty.contains("Query<")
        || ty.contains("Path<")
        || ty.contains("Json<")
        || is_form
        || ty.contains("RawQuery")
        || ty.contains("HeaderMap")
        || ty.contains("Multipart")
        || ty.contains("TypedHeader<")
        || ty.contains("rocket::Data")
        || ty.contains("salvo::Request")
        || ty.contains("poem::Request")
        || exact_bytes
        || (ty.contains("HttpRequest") && !ty.contains("HttpRequest<"))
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
                "write" | "create" | "create_new" | "remove_file" | "remove_dir" | "remove_dir_all"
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
        || matches!(
            lower.as_str(),
            "decorator_signature"
                | "target_signature"
                | "source_signature"
                | "fn_signature"
                | "func_signature"
                | "function_signature"
                | "method_signature"
                | "type_signature"
                | "call_signature"
                | "callable_signature"
                | "abi_signature"
                | "wasm_signature"
                | "overload_signature"
                | "signature_scheme"
                | "signature_schemes"
                | "signature_alg"
                | "signature_algorithm"
                | "signature_algorithms"
                | "signature_source"
        )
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
        || lower.contains("expected_secret")
        || lower.contains("shared_secret")
        || lower.contains("client_secret")
        || lower.contains("expected_token")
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

fn extract_condition_guards_with_regex(
    cond: &Expr,
    global_regexes: &HashMap<String, String>,
    local_regexes: &HashMap<String, String>,
) -> (Vec<GuardFact>, Vec<GuardFact>) {
    // Handles `!expr` by swapping true/false guard sets
    if let Expr::Unary(syn::ExprUnary {
        op: syn::UnOp::Not(_),
        expr,
        ..
    }) = cond
    {
        let (t, f) = extract_condition_guards_with_regex(expr, global_regexes, local_regexes);
        return (f, t);
    }

    // Handles parenthesized conditions `!(a && b)`
    if let Expr::Paren(ep) = cond {
        return extract_condition_guards_with_regex(&ep.expr, global_regexes, local_regexes);
    }

    // Handles `a && b` (both hold on true branch)
    if let Expr::Binary(syn::ExprBinary {
        left,
        op: BinOp::And(_),
        right,
        ..
    }) = cond
    {
        let (mut lt, _) = extract_condition_guards_with_regex(left, global_regexes, local_regexes);
        let (rt, _) = extract_condition_guards_with_regex(right, global_regexes, local_regexes);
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
        let (_, mut lf) = extract_condition_guards_with_regex(left, global_regexes, local_regexes);
        let (_, rf) = extract_condition_guards_with_regex(right, global_regexes, local_regexes);
        lf.extend(rf);
        return (Vec::new(), lf);
    }

    let txt = compact_expr_snippet(cond).to_ascii_lowercase();
    let vars = collect_expr_idents(cond);
    let mut true_facts = Vec::new();
    let mut false_facts = Vec::new();

    // 1. Static literal `matches!(expr, "a.com" | "b.com")` allowlist guard
    if let Some((target_vars, reason)) = extract_matches_macro_guard(cond) {
        for v in target_vars {
            true_facts.push(GuardFact {
                target_var: Some(v),
                sanitizes: TaintMask::ALL_INPUT,
                establishes_auth: false,
                establishes_csrf: false,
                reason: reason.clone(),
            });
        }
    }

    // 2. Anchored `regex::is_match` allowlist guard (`RE.is_match(&x)`, `Regex::new(r"^[a-z0-9_-]+$").unwrap().is_match(&x)`)
    if let Some((target_vars, pat)) = extract_anchored_regex_guard(cond, global_regexes, local_regexes) {
        let mask = strict_parser_allowlist_mask();
        let reason = format!("dominating anchored regex allowlist `/{pat}/`");
        for v in target_vars {
            true_facts.push(GuardFact {
                target_var: Some(v),
                sanitizes: mask,
                establishes_auth: false,
                establishes_csrf: false,
                reason: reason.clone(),
            });
        }
    }

    // 3. `Path::components()` Component::Normal allowlist / ParentDir+RootDir rejection checks
    if let Some((comp_vars, on_true, reason)) = extract_path_components_guard(cond) {
        let dest = if on_true { &mut true_facts } else { &mut false_facts };
        for v in comp_vars {
            dest.push(GuardFact {
                target_var: Some(v),
                sanitizes: TaintMask::PATH.union(TaintMask::ZIP),
                establishes_auth: false,
                establishes_csrf: false,
                reason: reason.clone(),
            });
        }
    }

    // 4. `parse::<u64>()` / `Uuid::parse_str()` / `u64::from_str()` dominating condition guards
    if let Some((target_vars, on_true, reason)) = extract_parse_condition_guard(cond) {
        let mask = strict_parser_allowlist_mask();
        let dest = if on_true { &mut true_facts } else { &mut false_facts };
        for v in target_vars {
            dest.push(GuardFact {
                target_var: Some(v),
                sanitizes: mask,
                establishes_auth: false,
                establishes_csrf: false,
                reason: reason.clone(),
            });
        }
    }

    // 5. Path traversal / canonicalize + starts_with containment checks
    if txt.contains("starts_with(") {
        if txt.contains("base") || txt.contains("root") || txt.contains("dir") {
            for v in &vars {
                true_facts.push(GuardFact {
                    target_var: Some(v.clone()),
                    sanitizes: TaintMask::PATH.union(TaintMask::ZIP),
                    establishes_auth: false,
                    establishes_csrf: false,
                    reason: "dominating `starts_with(base)` containment check".into(),
                });
            }
        } else if !txt.contains("starts_with('-')")
            && !txt.contains("starts_with(\"-\")")
            && !txt.contains("starts_with('/')")
            && !txt.contains("starts_with(\"/\")")
            && !txt.contains("starts_with(\"http")
        {
            // Generic `canon.starts_with(&sandbox)`: cleared in lattice.rs ONLY when receiver was canonicalized!
            if let Expr::MethodCall(emc) = cond {
                if emc.method == "starts_with" {
                    for v in collect_expr_idents(&emc.receiver) {
                        true_facts.push(GuardFact {
                            target_var: Some(v),
                            sanitizes: TaintMask::EMPTY,
                            establishes_auth: false,
                            establishes_csrf: false,
                            reason: "canonicalize() + starts_with() containment check".into(),
                        });
                    }
                }
            }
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

    // Allocation / slice upper-bound check (`if n > MAX { return Err(...); }`, `if i <= kv.len()`,
    // `if ranges.len() == 1`, `if ranges.len() >= 1`, `if ranges.len() > 0`)
    if let Expr::Binary(eb) = cond {
        let lhs_has_len = compact_expr_snippet(&eb.left)
            .to_ascii_lowercase()
            .contains(".len()");
        let rhs_has_len = compact_expr_snippet(&eb.right)
            .to_ascii_lowercase()
            .contains(".len()");
        if lhs_has_len
            && matches!(eb.op, BinOp::Eq(_) | BinOp::Ge(_) | BinOp::Gt(_))
            && (expr_int_value(&eb.right).is_some_and(|v| v >= 1)
                || (matches!(eb.op, BinOp::Gt(_)) && expr_int_value(&eb.right) == Some(0)))
        {
            for v in collect_expr_idents(&eb.left) {
                true_facts.push(GuardFact {
                    target_var: Some(v),
                    sanitizes: TaintMask::PANIC,
                    establishes_auth: false,
                    establishes_csrf: false,
                    reason: "dominating non-empty `.len()` guard".into(),
                });
            }
        }
        let rhs_is_const_bound = expr_int_value(&eb.right).is_some()
            || expr_single_ident(&eb.right).is_some_and(|id| {
                id.len() >= 2
                    && id
                        .bytes()
                        .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
            });
        let bound_mask = if lhs_has_len || rhs_has_len {
            TaintMask::ALLOC
                .union(TaintMask::UNSAFE_MEM)
                .union(TaintMask::PANIC)
        } else if rhs_is_const_bound {
            TaintMask::ALLOC.union(TaintMask::UNSAFE_MEM)
        } else {
            TaintMask::ALLOC
        };
        if matches!(eb.op, BinOp::Gt(_) | BinOp::Ge(_)) {
            for v in &vars {
                false_facts.push(GuardFact {
                    target_var: Some(v.clone()),
                    sanitizes: bound_mask,
                    establishes_auth: false,
                    establishes_csrf: false,
                    reason: "dominating upper-bound allocation/length check".into(),
                });
            }
        } else if matches!(eb.op, BinOp::Lt(_) | BinOp::Le(_)) {
            for v in &vars {
                true_facts.push(GuardFact {
                    target_var: Some(v.clone()),
                    sanitizes: bound_mask,
                    establishes_auth: false,
                    establishes_csrf: false,
                    reason: "dominating upper-bound allocation/length check".into(),
                });
            }
        }
    }

    // Dominating map/header membership guard (`if !headers.contains_key(K) { return Err(...); }`) clears PANIC
    if txt.contains(".contains_key(") {
        for v in &vars {
            true_facts.push(GuardFact {
                target_var: Some(v.clone()),
                sanitizes: TaintMask::PANIC,
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating `.contains_key()` membership guard".into(),
            });
        }
    }

    // Non-empty guard (`if s.is_empty() { return ...; }` / `if !s.is_empty() && s[0]`) clears PANIC on false branch
    if txt.contains(".is_empty()") {
        for v in &vars {
            false_facts.push(GuardFact {
                target_var: Some(v.clone()),
                sanitizes: TaintMask::PANIC,
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating `.is_empty()` non-empty guard".into(),
            });
        }
    }

    // Option/Result presence guards (`if x.is_none() { return ...; }`, `if x.is_err() { return ...; }`,
    // `if x.is_some() { x.unwrap() }`, `if x.is_ok() { x.unwrap() }`) prove `.unwrap()`/`.expect()` infallible.
    if let Expr::MethodCall(emc) = peel_parens_refs(cond) {
        let m = emc.method.to_string();
        if emc.args.is_empty() && matches!(m.as_str(), "is_none" | "is_err" | "is_some" | "is_ok") {
            let recv_vars = collect_expr_idents(&emc.receiver);
            let target_vec = if matches!(m.as_str(), "is_none" | "is_err") {
                &mut false_facts
            } else {
                &mut true_facts
            };
            for v in recv_vars {
                target_vec.push(GuardFact {
                    target_var: Some(v),
                    sanitizes: TaintMask::PANIC,
                    establishes_auth: false,
                    establishes_csrf: false,
                    reason: format!("dominating `.{m}()` Option/Result presence guard"),
                });
            }
        }
    }

    // ASCII byte-range guards (`(0x20..=0x7E).contains(&v)`, `(b'A'..=b'Z').contains(&v)`, `v < 0x80`,
    // `v <= 0x7f`, `v.is_ascii()`) prove a byte is valid UTF-8, clearing UNSAFE_MEM for `from_utf8_unchecked`.
    for v in extract_ascii_range_guard_vars(cond) {
        true_facts.push(GuardFact {
            target_var: Some(v),
            sanitizes: TaintMask::UNSAFE_MEM,
            establishes_auth: false,
            establishes_csrf: false,
            reason: "dominating ASCII byte range guard (< 0x80, valid UTF-8)".into(),
        });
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

    // SSRF / egress IP guard (respects `.is_err()` / `if let Err(_)` polarity so
    // `if validate_siem_endpoint(...).is_err() { return ...; }` sanitizes the continuation branch!)
    if txt.contains("is_globally_routable")
        || txt.contains("is_allowed_egress")
        || txt.contains("validate_siem")
        || txt.contains("validate_url")
        || txt.contains("validate_origin")
    {
        let is_err_polarity = txt.ends_with(".is_err()")
            || matches!(cond, Expr::Let(el) if compact_pat_snippet(&el.pat).starts_with("Err("));
        let dest = if is_err_polarity {
            &mut false_facts
        } else {
            &mut true_facts
        };
        for v in &vars {
            dest.push(GuardFact {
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
            Expr::Binary(eb) => {
                matches!(eb.op, BinOp::Lt(_) | BinOp::Le(_) | BinOp::Ne(_))
                    || (matches!(eb.op, BinOp::Eq(_)) && expr_int_value(&eb.right) == Some(0))
            }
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
    if txt.contains(".file_name()") {
        for v in collect_pat_idents(pat) {
            facts.push(GuardFact {
                target_var: Some(v),
                sanitizes: TaintMask::PATH.union(TaintMask::ZIP).union(TaintMask::HEADER),
                establishes_auth: false,
                establishes_csrf: false,
                reason: "Path::file_name() strips directory components".into(),
            });
        }
    }
    if txt.contains("uuid::parse_str") || txt.contains(".parse::<u") || txt.contains(".parse::<i") {
        let mask = strict_parser_allowlist_mask();
        for v in collect_pat_idents(pat) {
            facts.push(GuardFact {
                target_var: Some(v),
                sanitizes: mask,
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating `let ... else` strict parser validation".into(),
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
    // Static-literal match arm allowlist (`"a.com" | "b.com" => { ... }`)
    if pat_is_static_literal_allowlist(pat) {
        let mut facts = Vec::new();
        for v in collect_expr_idents(scrut) {
            facts.push(GuardFact {
                target_var: Some(v),
                sanitizes: TaintMask::ALL_INPUT,
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating static-literal match arm allowlist".into(),
            });
        }
        return facts;
    }
    if ptxt.starts_with("Ok(") || ptxt.starts_with("Some(") {
        return extract_let_else_facts(pat, scrut);
    }
    Vec::new()
}

fn infer_checked_call_guard(
    callee: &str,
    args: &[String],
    expr: &Expr,
    registry: &RuleRegistry,
) -> Option<GuardFact> {
    let lower = callee.to_ascii_lowercase();
    let short_l = lower.rsplit("::").next().unwrap_or(&lower);
    let txt = compact_expr_snippet(expr).to_ascii_lowercase();
    let first_arg_var = || {
        args.first()
            .and_then(|s| s.split('|').find(|v| !v.is_empty()))
            .map(String::from)
    };
    if registry.is_csrf_function(short_l)
        || lower.contains("verify_csrf")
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
    if registry.is_auth_function(short_l)
        || lower.contains("resolve_session")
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
    if lower.contains("validate_upload_ext") || lower.contains("sanitize_upload_name") {
        return Some(GuardFact {
            target_var: first_arg_var(),
            sanitizes: TaintMask::UPLOAD.union(TaintMask::PATH),
            establishes_auth: false,
            establishes_csrf: false,
            reason: format!("checked `?` upload filename validator `{callee}`"),
        });
    }
    if lower.contains("validate_siem")
        || lower.contains("validate_url")
        || lower.contains("validate_origin")
        || lower.contains("validate_ssrf_url")
        || lower.contains("check_ssrf")
        || lower.contains("assert_public_ip")
        || lower.contains("is_safe_outbound_url")
    {
        return Some(GuardFact {
            target_var: first_arg_var(),
            sanitizes: TaintMask::SSRF
                .union(TaintMask::LLM_OUT)
                .union(TaintMask::MCP_TOOL),
            establishes_auth: false,
            establishes_csrf: false,
            reason: format!("checked `?` SSRF validator `{callee}`"),
        });
    }
    if lower.contains("validate_readonly_sql") || lower.contains("allowlist_sql") {
        return Some(GuardFact {
            target_var: first_arg_var(),
            sanitizes: TaintMask::SQLI.union(TaintMask::LLM_OUT),
            establishes_auth: false,
            establishes_csrf: false,
            reason: format!("checked `?` SQL validator `{callee}`"),
        });
    }
    if lower.contains("verify_model_digest")
        || lower.contains("verify_sha256")
        || lower.contains("verify_blake3")
        || lower.contains("verify_onnx_digest")
        || lower.contains("verify_gguf_digest")
    {
        return Some(GuardFact {
            target_var: first_arg_var(),
            sanitizes: TaintMask::MODEL.union(TaintMask::PATH),
            establishes_auth: false,
            establishes_csrf: false,
            reason: format!("checked `?` model digest verifier `{callee}`"),
        });
    }
    if lower.contains("ensure_workspace_path") || lower.contains("resolve_within_workspace") {
        return Some(GuardFact {
            target_var: first_arg_var(),
            sanitizes: TaintMask::PATH.union(TaintMask::MCP_TOOL),
            establishes_auth: false,
            establishes_csrf: false,
            reason: format!("checked `?` workspace containment guard `{callee}`"),
        });
    }
    // Standalone checked `Uuid::parse_str(&id)?;` or `raw.parse::<u64>()?;` or `u64::from_str(&raw)?;`
    if lower == "uuid::parse_str"
        || lower.ends_with("::uuid::parse_str")
        || txt.contains(".parse::<u")
        || txt.contains(".parse::<i")
        || txt.contains(".parse::<bool")
        || txt.contains(".parse::<f")
        || matches!(
            lower.as_str(),
            "u8::from_str"
                | "u16::from_str"
                | "u32::from_str"
                | "u64::from_str"
                | "u128::from_str"
                | "usize::from_str"
                | "i8::from_str"
                | "i16::from_str"
                | "i32::from_str"
                | "i64::from_str"
                | "i128::from_str"
                | "isize::from_str"
                | "uuid::from_str"
        )
    {
        let target = first_arg_var();
        if target.is_some() {
            return Some(GuardFact {
                target_var: target,
                sanitizes: strict_parser_allowlist_mask(),
                establishes_auth: false,
                establishes_csrf: false,
                reason: format!("checked `?` strict parser `{callee}`"),
            });
        }
    }
    None
}

fn infer_expr_sanitization(expr: &Expr, registry: &RuleRegistry) -> (TaintMask, Option<String>) {
    infer_expr_sanitization_with_lower(expr, None, registry)
}

fn infer_expr_sanitization_with_lower(
    expr: &Expr,
    precomputed_lower: Option<&str>,
    registry: &RuleRegistry,
) -> (TaintMask, Option<String>) {
    // Fast-path: bare numeric/bool/char/byte literals and unit `()` never match sanitizer calls
    match expr {
        Expr::Lit(ExprLit {
            lit: Lit::Int(_) | Lit::Float(_) | Lit::Bool(_) | Lit::Char(_) | Lit::Byte(_),
            ..
        }) => return (TaintMask::EMPTY, None),
        Expr::Tuple(t) if t.elems.is_empty() => return (TaintMask::EMPTY, None),
        _ => {}
    }
    // Exhaustive static-literal `match` or `if/else` allowlist (e.g. `match q.sort.as_str() { "name" => "name", _ => "id" }`)
    if expr_is_exhaustive_literal_select(expr) {
        return (
            TaintMask::ALL_INPUT
                .union(TaintMask::LLM_OUT)
                .union(TaintMask::MCP_TOOL)
                .union(TaintMask::UPLOAD)
                .union(TaintMask::ZIP)
                .union(TaintMask::KID)
                .union(TaintMask::RAG),
            Some("exhaustive static-literal match/branch allowlist".into()),
        );
    }
    // Handle `format!("...", arg1, arg2)`: sanitized iff ALL non-literal format args sanitize that taint
    // AND the format string itself has no inline `{ident}` interpolations bypassing the explicit args.
    if let Expr::Macro(em) = expr {
        let is_fmt = em
            .mac
            .path
            .segments
            .last()
            .is_some_and(|s| s.ident == "format");
        if is_fmt {
            if let Ok(args) = syn::parse::Parser::parse2(
                syn::punctuated::Punctuated::<Expr, syn::Token![,]>::parse_terminated,
                em.mac.tokens.clone(),
            ) {
                if let Some(Expr::Lit(ExprLit {
                    lit: Lit::Str(fmt_lit),
                    ..
                })) = args.first()
                {
                    let fmt_str = fmt_lit.value();
                    let has_inline_named_var = fmt_str.as_bytes().windows(2).any(|w| {
                        w[0] == b'{' && (w[1].is_ascii_alphabetic() || w[1] == b'_')
                    });
                    if !has_inline_named_var && args.len() >= 2 {
                        let mut intersected: Option<TaintMask> = None;
                        let mut first_reason: Option<String> = None;
                        for arg in args.iter().skip(1) {
                            if expr_is_string_literal(arg) {
                                continue;
                            }
                            let (m, r) = infer_expr_sanitization(arg, registry);
                            intersected = Some(match intersected {
                                Some(prev) => TaintMask(prev.0 & m.0),
                                None => m,
                            });
                            if first_reason.is_none() {
                                first_reason = r;
                            }
                        }
                        if let Some(mask) = intersected {
                            if !mask.is_empty() {
                                return (mask, first_reason);
                            }
                        }
                    }
                }
            }
        }
    }
    let owned_txt;
    let txt: &str = match precomputed_lower {
        Some(s) => s,
        None => {
            owned_txt = compact_expr_snippet(expr).to_ascii_lowercase();
            &owned_txt
        }
    };
    // Server-configured framework state/limits (`req.rocket().state::<T>()`, `req.limits().get(...)`,
    // `.app_data::<T>()`, `.extensions().get::<T>()`) originate from server configuration/middleware,
    // never attacker-supplied HTTP input.
    if txt.contains(".rocket().state::<")
        || txt.contains(".rocket().state()")
        || txt.contains(".limits().get(")
        || txt.contains(".app_data::<")
        || txt.contains(".extensions().get::<")
    {
        return (
            TaintMask::ALL_INPUT,
            Some("server-configured framework state/extensions/limits".into()),
        );
    }
    // Empty container constructors (`Vec::with_capacity(n)`, `String::with_capacity(n)`, `Vec::new()`)
    // produce an initially empty buffer containing zero untrusted elements (capacity `n` itself is
    // checked directly at the `with_capacity` sink).
    if expr_is_empty_container_constructor(expr) {
        return (
            TaintMask::ALL_INPUT,
            Some("newly constructed empty container".into()),
        );
    }
    let (mut mask, mut reason) = registry.match_sanitizer(txt);
    // Avoid over-sanitizing when an untrusted fallback is provided to `.unwrap_or(tainted)` / `.unwrap_or_else(|| tainted)`
    if !mask.is_empty() && expr_has_tainted_fallback_arg(expr) {
        mask = TaintMask::EMPTY;
        reason = None;
    }
    // Length of an already-allocated in-memory slice/collection (e.g. `let n = b.len();` or
    // `headers.iter().map(|h| h.name.len() + h.value.len()).sum()`) clears ALLOC taint when bound
    // to a local variable and passed to `Vec::with_capacity(n)`.
    if expr_is_existing_collection_len(expr) || expr_is_len_sum_iter(expr) {
        mask = mask.union(TaintMask::ALLOC);
        if reason.is_none() {
            reason = Some("capacity bounded by existing in-memory `.len()`".into());
        }
    }
    if expr_is_safe_relative_format(expr) {
        mask = mask.union(TaintMask::REDIRECT);
        if reason.is_none() {
            reason = Some("fixed relative-path prefix".into());
        }
    }
    // `http::uri::PathAndQuery` can only represent a relative path+query (never a scheme or authority/host),
    // so it cannot redirect an outbound HTTP request to an attacker-controlled host (SSRF).
    if txt.contains("pathandquery::try_from(")
        || txt.contains("pathandquery::from_str(")
        || txt.contains("pathandquery::from_static(")
    {
        mask = mask.union(TaintMask::SSRF);
        if reason.is_none() {
            reason = Some("typed http::uri::PathAndQuery (cannot alter scheme or host)".into());
        }
    }
    (mask, reason)
}

fn expr_is_upload_filename(expr: &Expr, has_multipart: bool) -> bool {
    let s = compact_expr_snippet(expr).to_ascii_lowercase();
    if !s.contains(".file_name()") {
        return false;
    }
    if has_multipart {
        return true;
    }
    s.contains("field.file_name()")
        || s.contains("part.file_name()")
        || s.contains("upload.file_name()")
        || s.contains("multipart")
        || s.contains("temp_file.file_name()")
        || s.contains("tempfile.file_name()")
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
        Expr::Lit(ExprLit {
            lit: Lit::Byte(lb), ..
        }) => Some(lb.value() as u64),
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
            | "signing_key"
            | "signing_key_bytes"
            | "private_key"
            | "encryption_key"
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
        || lhs_l.contains("llm_sql")
        || lhs_l.contains("llm_url")
        || lhs_l.contains("model_output")
        || lhs_l.contains("model_response")
        || lhs_l.contains("assistant_reply")
        || lhs_l.contains("ai_code")
        || lhs_l.contains("generated_code")
        || lhs_l.contains("generated_sql")
        || lhs_l.contains("generated_script")
        || lhs_l.contains("llm_script")
        || lhs_l.contains("agent_code")
        || lhs_l.contains("agent_script")
        || lhs_l.contains("agent_output")
        || lhs_l.contains("agent_url");
    let rhs_hit = rhs_l.contains("chat_completion")
        || rhs_l.contains("complete_prompt")
        || rhs_l.contains("call_llm")
        || rhs_l.contains("ask_llm")
        || rhs_l.contains("invoke_model")
        || rhs_l.contains("generate_text")
        || rhs_l.contains(".completions(")
        || rhs_l.contains("agent.prompt(")
        || rhs_l.contains("agent.chat(")
        || rhs_l.contains("rig_agent.prompt(")
        || rhs_l.contains("send_chat_request(")
        || rhs_l.contains("chain.invoke(")
        || rhs_l.contains("llm.invoke(")
        || rhs_l.contains("kalosm_chat(");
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

fn expr_is_ffi_non_nul_str_cast(
    ec: &syn::ExprCast,
    str_params: &HashSet<String>,
    cstr_vars: &HashSet<String>,
    len_delimited_vars: &HashSet<String>,
) -> bool {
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
        || inner_txt.contains('\0')
    {
        return false;
    }
    if let Expr::MethodCall(emc) = &*ec.expr {
        if emc.method == "as_ptr" {
            // Explicitly NUL-terminated string literal (`"foo\0".as_ptr()`) is sound!
            if let Expr::Lit(ExprLit {
                lit: Lit::Str(ls), ..
            }) = &*emc.receiver
            {
                return !ls.value().ends_with('\0');
            }
            if let Some(id) = expr_single_ident(&emc.receiver) {
                if cstr_vars.contains(&id) || len_delimited_vars.contains(&id) {
                    return false;
                }
                if str_params.contains(&id) {
                    return true;
                }
            }
            // If any base identifier of the receiver is passed with its `.len()` as a sibling FFI arg,
            // it's a length-delimited buffer call (`sqlite3_bind_text64`, `mysql_real_query`, etc.).
            if collect_expr_idents(&emc.receiver)
                .iter()
                .any(|id| len_delimited_vars.contains(id))
            {
                return false;
            }
            // Flag `s.as_bytes().as_ptr()`, `s.as_str().as_ptr()`, or obvious String/str vars
            let recv_l = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
            if recv_l.ends_with(".as_bytes()")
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

fn expr_contains_substr(expr: &Expr, needle: &str) -> bool {
    match expr {
        Expr::Lit(ExprLit {
            lit: Lit::Str(ls), ..
        }) => ls.value().to_ascii_lowercase().contains(needle),
        Expr::Macro(em) => em.mac.tokens.to_string().to_ascii_lowercase().contains(needle),
        Expr::Call(ec) => ec.args.iter().any(|a| expr_contains_substr(a, needle)),
        Expr::MethodCall(emc) => {
            expr_contains_substr(&emc.receiver, needle)
                || emc.args.iter().any(|a| expr_contains_substr(a, needle))
        }
        Expr::Array(ea) => ea.elems.iter().any(|e| expr_contains_substr(e, needle)),
        Expr::Reference(er) => expr_contains_substr(&er.expr, needle),
        Expr::Paren(ep) => expr_contains_substr(&ep.expr, needle),
        _ => false,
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
    let fn_is_archive = contains_word_token(
        &fn_lower,
        &["zip", "tar", "tarball", "unzip", "unpack", "extract", "archive"],
    );
    let recv_is_archive = contains_word_token(
        &txt,
        &["zip", "zipfile", "ziparchive", "tar", "tarball", "archive"],
    );
    (recv_is_archive || (fn_is_archive && contains_word_token(&txt, &["entry", "file", "member"])))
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
                extract_format_inline_idents(&raw, &mut set, &mut out);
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
        Expr::Path(ep) => ep
            .path
            .segments
            .last()
            .map(|s| {
                let n = s.ident.to_string().to_ascii_lowercase();
                n.ends_with("_len") || n.ends_with("_size") || n.ends_with("_count")
            })
            .unwrap_or(false),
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
        Expr::Try(et) => expr_is_length_or_literal(&et.expr),
        Expr::Reference(er) => expr_is_length_or_literal(&er.expr),
        Expr::Paren(ep) => expr_is_length_or_literal(&ep.expr),
        _ => false,
    }
}

fn normalize_lex_path(p: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in p.components() {
        match comp {
            std::path::Component::ParentDir => {
                out.pop();
            }
            std::path::Component::CurDir => {}
            other => out.push(other.as_os_str()),
        }
    }
    out
}

/// Returns true if the expression accesses a non-secret metadata field (e.g. `.id`, `.active_ws_id`, `.user_id`).
fn expr_is_non_secret_field(expr: &Expr) -> bool {
    match expr {
        Expr::Field(ef) => {
            if let syn::Member::Named(id) = &ef.member {
                let s = id.to_string();
                return s == "id"
                    || s.ends_with("_id")
                    || s.ends_with("_email")
                    || s.ends_with("_error")
                    || s.ends_with("_err")
                    || s.ends_with("_type")
                    || s.ends_with("_version")
                    || s.ends_with("_url")
                    || s.ends_with("_path")
                    || s.ends_with("_at")
                    || s.ends_with("_ms")
                    || s.ends_with("_len")
                    || s.ends_with("_size")
                    || s.ends_with("_count")
                    || s.ends_with("_offset")
                    || s.ends_with("_ty")
                    || s.starts_with("number_of_")
                    || s == "role"
                    || s == "email"
                    || s == "name"
                    || s == "status"
                    || s == "kind"
                    || s == "mode"
                    || s == "ty"
                    || s == "version"
                    || s == "params"
                    || s == "parameters"
                    || s == "generic_context";
            }
            false
        }
        Expr::Index(ei) => {
            if let Expr::Lit(ExprLit {
                lit: Lit::Str(ls), ..
            }) = &*ei.index
            {
                let k = ls.value().to_ascii_lowercase();
                return matches!(
                    k.as_str(),
                    "mediatype" | "media_type" | "type" | "kind" | "alg" | "version" | "apiversion"
                );
            }
            false
        }
        Expr::MethodCall(emc) => {
            let m = emc.method.to_string();
            matches!(
                m.as_str(),
                "certificate_type" | "kind" | "status" | "version" | "scheme" | "media_type"
            ) || expr_is_non_secret_field(&emc.receiver)
        }
        Expr::Call(_) => {
            let txt = compact_expr_snippet(expr).to_ascii_lowercase();
            txt.starts_with("some(char::from(")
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
            if matches!(p.as_str(), "Ok" | "Some" | "Box::new" | "Arc::new" | "Mutex::new" | "RwLock::new")
                && ec.args.len() == 1
            {
                if let Some(inner) = expr_primary_callee(&ec.args[0]) {
                    return Some(inner);
                }
            }
            if p.is_empty() { None } else { Some(p) }
        }
        Expr::MethodCall(emc) => {
            let m = emc.method.to_string();
            if is_transparent_combinator(&m, &emc.args) {
                if let Some(inner) = expr_primary_callee(&emc.receiver) {
                    return Some(inner);
                }
            }
            Some(m)
        }
        Expr::Try(et) => expr_primary_callee(&et.expr),
        Expr::Await(ea) => expr_primary_callee(&ea.base),
        Expr::Reference(er) => expr_primary_callee(&er.expr),
        Expr::Paren(ep) => expr_primary_callee(&ep.expr),
        _ => None,
    }
}

type ExtractedCall = (String, Vec<String>, Vec<Vec<String>>, bool);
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
    fn push_var(s: String, excluded: &HashSet<String>, set: &mut HashSet<String>, out: &mut Vec<String>) {
        let root = s.split('.').next().unwrap_or(&s);
        if excluded.contains(root) {
            return;
        }
        if set.insert(s.clone()) {
            out.push(s);
        }
    }
    fn walk_block_value(
        b: &Block,
        excluded: &HashSet<String>,
        set: &mut HashSet<String>,
        out: &mut Vec<String>,
        depth: usize,
    ) {
        if depth >= MAX_AST_DEPTH {
            return;
        }
        // Collect explicit `return` value expressions + tail expression (avoids pulling dead/condition-only vars)
        let mut saw_tail = false;
        if let Some(Stmt::Expr(tail, None)) = b.stmts.last() {
            saw_tail = true;
            walk(tail, excluded, set, out, depth + 1);
        }
        for s in &b.stmts {
            if let Stmt::Expr(Expr::Return(er), _) = s {
                if let Some(ref inner) = er.expr {
                    walk(inner, excluded, set, out, depth + 1);
                }
            }
        }
        if !saw_tail {
            for s in &b.stmts {
                if let Stmt::Expr(e, _) = s {
                    walk(e, excluded, set, out, depth + 1);
                }
            }
        }
    }
    fn walk(
        e: &Expr,
        excluded: &HashSet<String>,
        set: &mut HashSet<String>,
        out: &mut Vec<String>,
        depth: usize,
    ) {
        if depth >= MAX_AST_DEPTH {
            return;
        }
        match e {
            Expr::Path(ep) => {
                if ep.path.segments.len() == 1 {
                    let s = ep.path.segments[0].ident.to_string();
                    push_var(s, excluded, set, out);
                }
            }
            Expr::Field(ef) => {
                if let Some(fp) = extract_field_path(ef) {
                    push_var(fp, excluded, set, out);
                } else {
                    walk(&ef.base, excluded, set, out, depth + 1);
                }
            }
            Expr::Call(ec) => {
                for a in &ec.args {
                    walk(a, excluded, set, out, depth + 1);
                }
            }
            Expr::MethodCall(emc) => {
                walk(&emc.receiver, excluded, set, out, depth + 1);
                // 1. Error-path combinators only construct the `Err` branch and NEVER contribute
                //    variables into the `Ok`/`Some` value.
                // 2. Pure boolean-predicate combinators (`.filter(|x| ...)`, `.find(|x| ...)`,
                //    `.partition(|x| ...)`, etc.) yield a subset of `emc.receiver` and NEVER
                //    inject predicate-captured variables into yielded element values.
                // 3. Collection/map lookups (`map.get(key)`, `map.get_mut(key)`, `map.remove(key)`)
                //    return values stored in `emc.receiver`, NOT the lookup key itself.
                let m = emc.method.to_string();
                let is_error_combinator = matches!(
                    m.as_str(),
                    "map_err" | "context" | "with_context" | "ok_or" | "ok_or_else"
                );
                let is_bool_predicate_combinator = matches!(
                    m.as_str(),
                    "filter" | "find" | "rfind" | "retain" | "take_while" | "skip_while" | "partition"
                );
                let is_collection_lookup = emc.args.len() == 1
                    && matches!(m.as_str(), "get" | "get_mut" | "remove" | "get_key_value")
                    && !recv_looks_like_http_client(&emc.receiver);
                if !is_error_combinator && !is_bool_predicate_combinator && !is_collection_lookup {
                    for a in &emc.args {
                        walk(a, excluded, set, out, depth + 1);
                    }
                }
            }
            Expr::Binary(eb) => {
                walk(&eb.left, excluded, set, out, depth + 1);
                walk(&eb.right, excluded, set, out, depth + 1);
            }
            Expr::Unary(eu) => walk(&eu.expr, excluded, set, out, depth + 1),
            Expr::Reference(er) => walk(&er.expr, excluded, set, out, depth + 1),
            Expr::Try(et) => walk(&et.expr, excluded, set, out, depth + 1),
            Expr::Await(ea) => walk(&ea.base, excluded, set, out, depth + 1),
            Expr::Paren(ep) => walk(&ep.expr, excluded, set, out, depth + 1),
            Expr::Cast(ec) => walk(&ec.expr, excluded, set, out, depth + 1),
            Expr::Index(ei) => {
                walk(&ei.expr, excluded, set, out, depth + 1);
                walk(&ei.index, excluded, set, out, depth + 1);
            }
            Expr::Macro(em) => {
                // Extract variable references (including field paths `q.email`) inside `format!("... {x}", y)`
                extract_macro_idents(&em.mac.tokens, set, out);
            }
            Expr::Tuple(et) => {
                for el in &et.elems {
                    walk(el, excluded, set, out, depth + 1);
                }
            }
            Expr::Struct(es) => {
                for f in &es.fields {
                    walk(&f.expr, excluded, set, out, depth + 1);
                }
                if let Some(ref rest) = es.rest {
                    walk(rest, excluded, set, out, depth + 1);
                }
            }
            Expr::Closure(ec) => {
                let mut inner_ex = excluded.clone();
                for p in &ec.inputs {
                    for id in collect_pat_idents(p) {
                        inner_ex.insert(id);
                    }
                }
                walk(&ec.body, &inner_ex, set, out, depth + 1);
            }
            Expr::Async(ea) => {
                walk_block_value(&ea.block, excluded, set, out, depth + 1);
            }
            Expr::Block(eb) => {
                walk_block_value(&eb.block, excluded, set, out, depth + 1);
            }
            Expr::If(ei) => {
                // Value of `if cond { a } else { b }` flows ONLY from branches, NOT from `cond`!
                walk_block_value(&ei.then_branch, excluded, set, out, depth + 1);
                if let Some((_, ref else_e)) = ei.else_branch {
                    walk(else_e, excluded, set, out, depth + 1);
                }
            }
            Expr::Match(em) => {
                // Value of `match scrut { pat => body }` flows ONLY from non-diverging arm bodies!
                for arm in &em.arms {
                    if expr_diverges(&arm.body) {
                        continue;
                    }
                    let arm_pat_vars: HashSet<String> = collect_pat_idents(&arm.pat).into_iter().collect();
                    if arm_pat_vars.is_empty() {
                        walk(&arm.body, excluded, set, out, depth + 1);
                    } else {
                        let mut body_set = HashSet::new();
                        let mut body_out = Vec::new();
                        walk(&arm.body, excluded, &mut body_set, &mut body_out, depth + 1);
                        let arm_is_sanitized = pat_is_static_literal_allowlist(&arm.pat)
                            || compact_pat_snippet(&arm.pat).contains("Normal(");
                        for v in body_out {
                            let root = v.split('.').next().unwrap_or(&v);
                            if arm_pat_vars.contains(root) {
                                if !arm_is_sanitized {
                                    // Preserve connection to both pattern binding and scrutinee
                                    push_var(v, excluded, set, out);
                                }
                            } else {
                                push_var(v, excluded, set, out);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    let empty_ex = HashSet::new();
    walk(expr, &empty_ex, &mut set, &mut out, 0);
    out
}

/// Extracts inline `{ident}` captures from Rust format string literals, supporting full Unicode
/// identifiers (e.g. `format!("... '{ユーザー入力}'")`) while skipping escaped `{{` braces.
fn extract_format_inline_idents(raw: &str, set: &mut HashSet<String>, out: &mut Vec<String>) {
    let mut chars = raw.char_indices().peekable();
    while let Some((_, ch)) = chars.next() {
        if ch == '{' {
            if matches!(chars.peek(), Some(&(_, '{'))) {
                chars.next();
                continue;
            }
            let Some(&(start, first_c)) = chars.peek() else {
                break;
            };
            if !(first_c.is_alphabetic() || first_c == '_') {
                continue;
            }
            let mut end = start;
            while let Some(&(pos, c)) = chars.peek() {
                if c.is_alphanumeric() || c == '_' {
                    end = pos + c.len_utf8();
                    chars.next();
                } else {
                    break;
                }
            }
            if end > start && matches!(chars.peek(), Some(&(_, '}' | ':'))) {
                let name = &raw[start..end];
                if set.insert(name.to_string()) {
                    out.push(name.to_string());
                }
            }
        }
    }
}

fn extract_macro_idents(
    tokens: &proc_macro2::TokenStream,
    set: &mut HashSet<String>,
    out: &mut Vec<String>,
) {
    extract_macro_idents_depth(tokens, set, out, 0);
}

fn extract_macro_idents_depth(
    tokens: &proc_macro2::TokenStream,
    set: &mut HashSet<String>,
    out: &mut Vec<String>,
    depth: usize,
) {
    if depth >= MAX_AST_DEPTH {
        return;
    }
    let tts: Vec<proc_macro2::TokenTree> = tokens.clone().into_iter().collect();
    let mut idx = 0usize;
    while idx < tts.len() {
        match &tts[idx] {
            proc_macro2::TokenTree::Ident(id) => {
                // Skip named format argument keys (`key = expr`)
                let is_named_key = matches!(
                    tts.get(idx + 1),
                    Some(proc_macro2::TokenTree::Punct(p)) if p.as_char() == '='
                ) && !matches!(
                    tts.get(idx + 2),
                    Some(proc_macro2::TokenTree::Punct(p)) if p.as_char() == '='
                );
                if is_named_key {
                    idx += 2;
                    continue;
                }
                // Glue field chains (`q.filename`, `req.sql`, `pair.0`) while stopping before method calls (`.trim()`)
                let mut combined = id.to_string();
                let mut j = idx + 1;
                while j + 1 < tts.len() {
                    let is_dot = matches!(
                        &tts[j],
                        proc_macro2::TokenTree::Punct(p) if p.as_char() == '.'
                    );
                    if !is_dot {
                        break;
                    }
                    let next_is_call = matches!(
                        tts.get(j + 2),
                        Some(proc_macro2::TokenTree::Group(g)) if g.delimiter() == proc_macro2::Delimiter::Parenthesis
                    ) || matches!(
                        tts.get(j + 2),
                        Some(proc_macro2::TokenTree::Punct(p)) if p.as_char() == ':'
                    );
                    if next_is_call {
                        break;
                    }
                    match &tts[j + 1] {
                        proc_macro2::TokenTree::Ident(fld) => {
                            combined.push('.');
                            combined.push_str(&fld.to_string());
                            j += 2;
                        }
                        proc_macro2::TokenTree::Literal(lit) => {
                            let ls = lit.to_string();
                            if ls.chars().all(|c| c.is_ascii_digit()) {
                                combined.push('.');
                                combined.push_str(&ls);
                                j += 2;
                            } else {
                                break;
                            }
                        }
                        _ => break,
                    }
                }
                if set.insert(combined.clone()) {
                    out.push(combined);
                }
                idx = j;
            }
            proc_macro2::TokenTree::Literal(lit) => {
                let raw = lit.to_string();
                extract_format_inline_idents(&raw, set, out);
                idx += 1;
            }
            proc_macro2::TokenTree::Group(g) => {
                extract_macro_idents_depth(&g.stream(), set, out, depth + 1);
                idx += 1;
            }
            _ => {
                idx += 1;
            }
        }
    }
}

fn type_to_compact_string(ty: &Type) -> String {
    let mut out = String::with_capacity(24);
    push_type_compact(ty, &mut out);
    out
}

fn push_type_compact(ty: &Type, out: &mut String) {
    match ty {
        Type::Path(tp) => {
            for (idx, seg) in tp.path.segments.iter().enumerate() {
                if idx > 0 {
                    out.push_str("::");
                }
                let _ = write!(out, "{}", seg.ident);
                if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                    out.push('<');
                    let mut first = true;
                    for a in &ab.args {
                        if let syn::GenericArgument::Type(t) = a {
                            if !first {
                                out.push(',');
                            }
                            first = false;
                            push_type_compact(t, out);
                        }
                    }
                    out.push('>');
                }
            }
        }
        Type::Reference(tr) => push_type_compact(&tr.elem, out),
        Type::Array(ta) => {
            out.push('[');
            push_type_compact(&ta.elem, out);
            out.push_str(";N]");
        }
        Type::Tuple(tt) => {
            out.push('(');
            for (idx, elem) in tt.elems.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                push_type_compact(elem, out);
            }
            out.push(')');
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
                for (idx, seg) in i.path.segments.iter().enumerate() {
                    if idx > 0 {
                        self.0.push_str("::");
                    }
                    let _ = write!(self.0, "{}", seg.ident);
                }
            }
        }
        fn visit_ident(&mut self, i: &'ast syn::Ident) {
            if self.0.len() < 96 {
                if !self.0.is_empty() && !self.0.ends_with(['.', ':', '(', '!']) {
                    self.0.push(' ');
                }
                let _ = write!(self.0, "{i}");
            }
        }
        fn visit_lit_str(&mut self, i: &'ast syn::LitStr) {
            if self.0.len() < 96 {
                self.0.push('"');
                let val = i.value();
                for ch in val.chars().take(24) {
                    self.0.push(ch);
                }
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
            let _ = write!(self.0, "{}", i.method);
            if let Some(ref tf) = i.turbofish {
                self.0.push_str("::<");
                for (idx, arg) in tf.args.iter().enumerate() {
                    if idx > 0 {
                        self.0.push(',');
                    }
                    if let syn::GenericArgument::Type(t) = arg {
                        push_type_compact(t, &mut self.0);
                    }
                }
                self.0.push('>');
            }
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
                syn::Member::Named(id) => {
                    let _ = write!(self.0, "{id}");
                }
                syn::Member::Unnamed(idx) => {
                    let _ = write!(self.0, "{}", idx.index);
                }
            }
        }
        fn visit_expr_index(&mut self, i: &'ast syn::ExprIndex) {
            self.visit_expr(&i.expr);
            self.0.push('[');
            self.visit_expr(&i.index);
            self.0.push(']');
        }
        fn visit_block(&mut self, i: &'ast syn::Block) {
            let last_idx = i.stmts.len().saturating_sub(1);
            for (idx, stmt) in i.stmts.iter().enumerate() {
                if self.0.len() >= 128 && idx < last_idx {
                    continue;
                }
                self.visit_stmt(stmt);
            }
        }
        fn visit_expr_match(&mut self, i: &'ast syn::ExprMatch) {
            self.visit_expr(&i.expr);
            for arm in &i.arms {
                if self.0.len() >= 128 {
                    break;
                }
                self.visit_arm(arm);
            }
        }
        fn visit_expr_array(&mut self, i: &'ast syn::ExprArray) {
            for elem in &i.elems {
                if self.0.len() >= 128 {
                    break;
                }
                self.visit_expr(elem);
            }
        }
    }
    let mut v = SnippetVisitor(String::with_capacity(64));
    v.visit_expr(expr);
    v.0
}

fn compact_pat_snippet(pat: &Pat) -> String {
    match pat {
        Pat::Ident(pi) => pi.ident.to_string(),
        Pat::Wild(_) => "_".into(),
        Pat::Lit(pl) => match &pl.lit {
            Lit::Int(li) => li.base10_digits().to_string(),
            Lit::Str(ls) => format!("\"{}\"", ls.value()),
            Lit::Bool(lb) => lb.value.to_string(),
            _ => String::new(),
        },
        Pat::Path(pp) => pp
            .path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect::<Vec<_>>()
            .join("::"),
        Pat::Reference(pr) => compact_pat_snippet(&pr.pat),
        Pat::Or(po) => po
            .cases
            .iter()
            .map(compact_pat_snippet)
            .collect::<Vec<_>>()
            .join("|"),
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

fn return_type_has_raw_ptr(ret: &syn::ReturnType) -> bool {
    let syn::ReturnType::Type(_, ty) = ret else {
        return false;
    };
    fn has_ptr(t: &Type) -> bool {
        match t {
            Type::Ptr(_) => true,
            Type::Tuple(tt) => tt.elems.iter().any(has_ptr),
            Type::Path(tp) => tp.path.segments.iter().any(|s| {
                if let syn::PathArguments::AngleBracketed(ab) = &s.arguments {
                    ab.args.iter().any(|a| matches!(a, syn::GenericArgument::Type(inner) if has_ptr(inner)))
                } else {
                    false
                }
            }),
            _ => false,
        }
    }
    has_ptr(ty)
}

fn expr_allocates_stack_local(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(_) | Expr::Array(_) | Expr::Repeat(_) | Expr::Struct(_) | Expr::Tuple(_) => true,
        Expr::Call(ec) => {
            let p = expr_path_string(&ec.func);
            !p.contains("into_raw") && !p.contains("null") && !p.contains("alloc")
        }
        Expr::Macro(em) => {
            let m = em.mac.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
            matches!(m.as_str(), "vec" | "format")
        }
        _ => false,
    }
}

fn expr_returns_dangling_local_ptr(expr: &Expr, stack_vars: &HashSet<String>) -> Option<String> {
    match expr {
        Expr::Paren(ep) => expr_returns_dangling_local_ptr(&ep.expr, stack_vars),
        Expr::Cast(ec) => {
            if matches!(&*ec.ty, Type::Ptr(_)) {
                if let Expr::Reference(er) = &*ec.expr {
                    if let Some(id) = expr_single_ident(&er.expr) {
                        if stack_vars.contains(&id) {
                            return Some(id);
                        }
                    }
                }
                return expr_returns_dangling_local_ptr(&ec.expr, stack_vars);
            }
            None
        }
        Expr::MethodCall(emc) if matches!(emc.method.to_string().as_str(), "as_ptr" | "as_mut_ptr") => {
            if let Some(id) = expr_single_ident(&emc.receiver) {
                if stack_vars.contains(&id) {
                    return Some(id);
                }
            }
            None
        }
        Expr::Macro(em) => {
            let m = em.mac.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
            if matches!(m.as_str(), "addr_of" | "addr_of_mut") {
                let inner = em.mac.tokens.to_string().trim().to_string();
                if stack_vars.contains(&inner) {
                    return Some(inner);
                }
            }
            None
        }
        _ => None,
    }
}

fn expr_mut_deref_target(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Paren(ep) => expr_mut_deref_target(&ep.expr),
        Expr::Unsafe(eu) if eu.block.stmts.len() == 1 => {
            if let Stmt::Expr(inner, None) = &eu.block.stmts[0] {
                return expr_mut_deref_target(inner);
            }
            None
        }
        Expr::Reference(er) if er.mutability.is_some() => {
            if let Expr::Unary(eu) = &*er.expr {
                if matches!(eu.op, syn::UnOp::Deref(_)) {
                    let key = compact_expr_snippet(&eu.expr);
                    if !key.is_empty() {
                        return Some(key);
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn call_transmutes_to_bare_fn(ec: &ExprCall) -> bool {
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
                if let Some(dst) = types.last() {
                    if !matches!(dst, Type::BareFn(_)) {
                        return false;
                    }
                    // When both source and destination types are explicit, only flag casts from
                    // raw integers (`usize`/`u64`/...) or raw data pointers (`*const`/`*mut`),
                    // not fn-pointer-to-fn-pointer ABI/alias coercions (e.g. `RawFiberEntry`).
                    if types.len() == 2 {
                        let src_ty = types[0];
                        if matches!(src_ty, Type::BareFn(_)) {
                            return false;
                        }
                        if matches!(src_ty, Type::Ptr(_)) {
                            return true;
                        }
                        let src = type_to_compact_string(src_ty);
                        return matches!(
                            src.as_str(),
                            "usize" | "isize" | "u64" | "i64" | "u32" | "i32"
                        );
                    }
                    return true;
                }
            }
        }
    }
    false
}

fn call_transmutes_int_to_enum(ec: &ExprCall) -> bool {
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
                    let src = type_to_compact_string(types[0]);
                    let dst = type_to_compact_string(types[1]);
                    let src_is_int = matches!(
                        src.as_str(),
                        "u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64" | "usize" | "isize"
                    );
                    if !src_is_int {
                        return false;
                    }
                    if dst == "bool" || dst == "char" {
                        return true;
                    }
                    let dst_short = dst.rsplit("::").next().unwrap_or(&dst);
                    let starts_upper = dst_short
                        .chars()
                        .next()
                        .map(|c| c.is_ascii_uppercase())
                        .unwrap_or(false);
                    let is_safe_wrapper = dst_short.starts_with("MaybeUninit")
                        || dst_short.starts_with("Wrapping")
                        || dst_short.starts_with("ManuallyDrop")
                        || dst_short.starts_with("NonZero")
                        || dst_short.starts_with("Atomic")
                        || dst_short.contains('<');
                    return starts_upper && !is_safe_wrapper && !matches!(types[1], Type::Ptr(_) | Type::Array(_) | Type::Reference(_));
                }
            }
        }
    }
    false
}

fn expr_is_zero_size_layout(expr: &Expr) -> bool {
    let s = compact_expr_snippet(expr).to_ascii_lowercase();
    if s.contains("layout::from_size_align(0,")
        || s.contains("layout::from_size_align_unchecked(0,")
    {
        return true;
    }
    if let Expr::Call(ec) = expr {
        let p = expr_path_string(&ec.func);
        if p.ends_with("Layout::new") {
            if let Expr::Path(ep) = &*ec.func {
                if let Some(last) = ep.path.segments.last() {
                    if let syn::PathArguments::AngleBracketed(ab) = &last.arguments {
                        for a in &ab.args {
                            if let syn::GenericArgument::Type(Type::Tuple(tt)) = a {
                                if tt.elems.is_empty() {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    false
}

fn regex_literal_is_catastrophic(pat: &str) -> bool {
    pat.contains("+)+")
        || pat.contains("*)+")
        || pat.contains("+)*")
        || pat.contains("*)*")
        || pat.contains(")+{")
        || pat.contains(")*{")
        || pat.contains("++")
        || (pat.contains("(.*") && pat.contains(")+"))
}

fn extract_from_mode_arg(expr: &Expr) -> Option<u64> {
    match expr {
        Expr::Reference(er) => extract_from_mode_arg(&er.expr),
        Expr::Paren(ep) => extract_from_mode_arg(&ep.expr),
        Expr::Call(ec) => {
            let p = expr_path_string(&ec.func);
            if p.ends_with("from_mode") {
                return ec.args.first().and_then(expr_int_value);
            }
            None
        }
        _ => None,
    }
}

fn expr_secret_literal_byte_len(expr: &Expr) -> Option<usize> {
    match expr {
        Expr::Reference(er) => expr_secret_literal_byte_len(&er.expr),
        Expr::Paren(ep) => expr_secret_literal_byte_len(&ep.expr),
        Expr::MethodCall(emc) if emc.method == "as_bytes" && emc.args.is_empty() => {
            expr_secret_literal_byte_len(&emc.receiver)
        }
        Expr::Lit(ExprLit {
            lit: Lit::Str(ls), ..
        }) => Some(ls.value().len()),
        Expr::Lit(ExprLit {
            lit: Lit::ByteStr(lbs),
            ..
        }) => Some(lbs.value().len()),
        Expr::Repeat(er) => expr_int_value(&er.len).map(|n| n as usize),
        Expr::Array(ea) => Some(ea.elems.len()),
        _ => None,
    }
}

fn expr_is_const_nonce_arg(expr: &Expr) -> bool {
    match expr {
        Expr::Reference(er) => expr_is_const_nonce_arg(&er.expr),
        Expr::Paren(ep) => expr_is_const_nonce_arg(&ep.expr),
        Expr::MethodCall(emc)
            if matches!(
                emc.method.to_string().as_str(),
                "into" | "as_slice" | "as_ref" | "as_bytes"
            ) =>
        {
            expr_is_const_nonce_arg(&emc.receiver)
        }
        Expr::Call(ec) => {
            let p = expr_path_string(&ec.func);
            if p.ends_with("from_slice") || p.ends_with("from") {
                return ec.args.first().map(expr_is_const_nonce_arg).unwrap_or(false);
            }
            false
        }
        Expr::Repeat(_) | Expr::Array(_) => true,
        Expr::Lit(ExprLit {
            lit: Lit::ByteStr(_) | Lit::Str(_),
            ..
        }) => true,
        _ => expr_is_byte_or_const_array(expr),
    }
}

fn expr_is_setuid_call(expr: &Expr) -> bool {
    match expr {
        Expr::Paren(ep) => expr_is_setuid_call(&ep.expr),
        Expr::Unsafe(eu) if eu.block.stmts.len() == 1 => {
            if let Stmt::Expr(inner, _) = &eu.block.stmts[0] {
                return expr_is_setuid_call(inner);
            }
            false
        }
        Expr::Call(ec) => matches!(
            expr_path_string(&ec.func).as_str(),
            "libc::setuid"
                | "libc::seteuid"
                | "libc::setgid"
                | "libc::setegid"
                | "nix::unistd::setuid"
                | "nix::unistd::seteuid"
                | "nix::unistd::setgid"
        ),
        _ => false,
    }
}

fn is_sensitive_pii_var_name(name: &str) -> bool {
    let l = name.to_ascii_lowercase();
    if l.ends_with("_masked") || l.ends_with("_last4") || l.ends_with("_hash") || l.ends_with("_len") {
        return false;
    }
    matches!(
        l.as_str(),
        "ssn"
            | "social_security_number"
            | "credit_card"
            | "card_number"
            | "cc_number"
            | "pan_number"
            | "cvv"
            | "cvc"
            | "passport_number"
            | "drivers_license"
            | "iban"
            | "bank_account_number"
            | "routing_number"
            | "tax_id"
            | "national_id"
    )
}

fn member_name(m: &syn::Member) -> String {
    member_to_string(m)
}

// ---------------------------------------------------------------------------
// v0.8.2 Prover & Interprocedural AST Lowering Helpers
// ---------------------------------------------------------------------------

fn strict_parser_allowlist_mask() -> TaintMask {
    TaintMask::SQLI
        .union(TaintMask::PATH)
        .union(TaintMask::CMD)
        .union(TaintMask::SSRF)
        .union(TaintMask::REDIRECT)
        .union(TaintMask::XSS)
        .union(TaintMask::REGEX)
        .union(TaintMask::HEADER)
        .union(TaintMask::ZIP)
        .union(TaintMask::NOSQL)
        .union(TaintMask::SSTI)
        .union(TaintMask::SCRIPT)
        .union(TaintMask::LDAP)
        .union(TaintMask::EMAIL)
        .union(TaintMask::WS_URL)
        .union(TaintMask::DNS)
        .union(TaintMask::JSON_STR)
        .union(TaintMask::SVG)
        .union(TaintMask::KID)
}

fn is_stdlib_container_or_primitive_type(ty: &str) -> bool {
    matches!(
        ty,
        "String"
            | "str"
            | "Vec"
            | "Option"
            | "Result"
            | "Path"
            | "PathBuf"
            | "HeaderMap"
            | "HashMap"
            | "BTreeMap"
            | "HashSet"
            | "BTreeSet"
            | "Bytes"
            | "BytesMut"
            | "Value"
            | "bool"
            | "char"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
            | "f32"
            | "f64"
    )
}

fn extract_inner_struct_type_name(ty_str: &str) -> Option<String> {
    let mut cur = ty_str.trim();
    for _ in 0..5 {
        let short = cur.rsplit("::").next().unwrap_or(cur);
        if let Some((outer, rest)) = short.split_once('<') {
            if matches!(
                outer,
                "Arc"
                    | "Rc"
                    | "Box"
                    | "Mutex"
                    | "RwLock"
                    | "RefCell"
                    | "Option"
                    | "Result"
                    | "State"
                    | "Json"
                    | "Query"
                    | "Form"
                    | "Path"
                    | "Extension"
            ) {
                let inner = rest.trim_end_matches('>');
                let first_arg = inner.split(',').next().unwrap_or("").trim();
                if !first_arg.is_empty() {
                    cur = first_arg;
                    continue;
                }
            }
            let base = outer.trim();
            return if !base.is_empty()
                && base.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                && !is_stdlib_container_or_primitive_type(base)
            {
                Some(base.to_string())
            } else {
                None
            };
        }
        break;
    }
    let short = cur.rsplit("::").next().unwrap_or(cur).trim();
    if !short.is_empty()
        && short.chars().next().is_some_and(|c| c.is_ascii_uppercase())
        && short.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && !is_stdlib_container_or_primitive_type(short)
    {
        Some(short.to_string())
    } else {
        None
    }
}

fn infer_expr_struct_type(expr: &Expr, var_types: &HashMap<String, String>) -> Option<String> {
    let inner = peel_transparent_wrappers(expr);
    match inner {
        Expr::Struct(es) => {
            let name = es.path.segments.last()?.ident.to_string();
            if !is_stdlib_container_or_primitive_type(&name) {
                Some(name)
            } else {
                None
            }
        }
        Expr::Call(ec) => {
            let p = expr_path_string(&ec.func);
            let mut segs = p.rsplit("::");
            let method = segs.next()?;
            let ty = segs.next()?;
            if matches!(method, "new" | "from" | "default" | "builder" | "build")
                && ty.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                && !is_stdlib_container_or_primitive_type(ty)
            {
                Some(ty.to_string())
            } else {
                None
            }
        }
        Expr::MethodCall(emc) => {
            let m = emc.method.to_string();
            if matches!(
                m.as_str(),
                "clone"
                    | "lock"
                    | "read"
                    | "write"
                    | "try_lock"
                    | "try_read"
                    | "try_write"
                    | "unwrap"
                    | "expect"
                    | "ok"
                    | "as_ref"
                    | "as_mut"
                    | "deref"
                    | "context"
                    | "with_context"
                    | "map_err"
                    | "ok_or"
                    | "ok_or_else"
                    | "borrow"
                    | "borrow_mut"
            ) {
                infer_expr_struct_type(&emc.receiver, var_types)
            } else {
                None
            }
        }
        Expr::Path(ep) if ep.path.segments.len() == 1 => {
            let v = ep.path.segments[0].ident.to_string();
            var_types.get(&v).cloned()
        }
        _ => None,
    }
}

fn extract_base_receiver_ident(expr: &Expr) -> Option<String> {
    let mut cur = expr;
    loop {
        match cur {
            Expr::Path(ep) if ep.path.segments.len() == 1 => {
                return Some(ep.path.segments[0].ident.to_string());
            }
            Expr::Reference(er) => cur = &er.expr,
            Expr::Paren(ep) => cur = &ep.expr,
            Expr::Unary(eu) => cur = &eu.expr,
            Expr::Try(et) => cur = &et.expr,
            Expr::Await(ea) => cur = &ea.base,
            Expr::MethodCall(emc)
                if matches!(
                    emc.method.to_string().as_str(),
                    "lock"
                        | "read"
                        | "write"
                        | "unwrap"
                        | "expect"
                        | "as_ref"
                        | "as_mut"
                        | "deref"
                        | "borrow"
                        | "borrow_mut"
                        | "clone"
                ) =>
            {
                cur = &emc.receiver;
            }
            _ => return None,
        }
    }
}

fn is_transparent_combinator(
    method: &str,
    args: &syn::punctuated::Punctuated<Expr, syn::token::Comma>,
) -> bool {
    match method {
        "context"
        | "with_context"
        | "map_err"
        | "ok_or"
        | "ok_or_else"
        | "unwrap"
        | "expect"
        | "ok"
        | "as_ref"
        | "as_deref"
        | "as_str"
        | "as_path"
        | "clone"
        | "to_owned"
        | "to_string"
        | "into"
        | "to_path_buf"
        | "into_inner"
        | "unwrap_or_default" => true,
        // Only treat `.unwrap_or(fallback)` / `.unwrap_or_else(|| fallback)` as transparent
        // when the fallback expression references NO external variables (i.e. static literal/constant).
        "unwrap_or" | "unwrap_or_else" | "or" | "or_else" => {
            args.iter().all(|a| collect_expr_idents(a).is_empty())
        }
        _ => false,
    }
}

fn expr_has_tainted_fallback_arg(expr: &Expr) -> bool {
    match expr {
        Expr::MethodCall(emc) => {
            let m = emc.method.to_string();
            if matches!(m.as_str(), "unwrap_or" | "unwrap_or_else" | "or" | "or_else")
                && emc.args.iter().any(|a| !collect_expr_idents(a).is_empty())
            {
                return true;
            }
            expr_has_tainted_fallback_arg(&emc.receiver)
        }
        Expr::Try(et) => expr_has_tainted_fallback_arg(&et.expr),
        Expr::Await(ea) => expr_has_tainted_fallback_arg(&ea.base),
        Expr::Paren(ep) => expr_has_tainted_fallback_arg(&ep.expr),
        Expr::Reference(er) => expr_has_tainted_fallback_arg(&er.expr),
        _ => false,
    }
}

fn encode_arg_slot(expr: &Expr) -> String {
    let vars = collect_expr_idents(expr);
    vars.join("|")
}

fn member_to_string(m: &syn::Member) -> String {
    match m {
        syn::Member::Named(id) => id.to_string(),
        syn::Member::Unnamed(idx) => idx.index.to_string(),
    }
}

fn has_mcp_resource_attr(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|a| {
        let seg = a
            .path()
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        matches!(seg.as_str(), "resource" | "mcp_resource")
    })
}

fn collect_unsync_raw_ptr_structs(items: &[Item]) -> HashMap<String, (&'static str, bool)> {
    let mut out = HashMap::new();
    for item in items {
        if let Item::Struct(st) = item {
            let mut has_sync = false;
            let mut has_unsync_cell_or_rc = false;
            let mut has_raw_mut_ptr = false;
            for f in st.fields.iter() {
                let ty = type_to_compact_string(&f.ty);
                if ty.contains("PhantomData") {
                    continue;
                }
                if ty.contains("Mutex")
                    || ty.contains("RwLock")
                    || ty.contains("Atomic")
                    || ty.contains("OnceLock")
                    || ty.contains("Barrier")
                    || ty.contains("Condvar")
                {
                    has_sync = true;
                }
                if (ty.contains("Rc<") || ty.contains("RefCell<") || ty.contains("Cell<"))
                    && !ty.contains("UnsafeCell<")
                    && !ty.contains("OnceCell<")
                {
                    has_unsync_cell_or_rc = true;
                }
                if type_has_non_opaque_raw_mut_ptr(&f.ty) {
                    has_raw_mut_ptr = true;
                }
            }
            if has_unsync_cell_or_rc {
                out.insert(st.ident.to_string(), ("unsynchronized Rc/RefCell/Cell", has_sync));
            } else if has_raw_mut_ptr {
                out.insert(st.ident.to_string(), ("raw *mut pointer", has_sync));
            }
        }
    }
    out
}

fn askama_source_has_unsanitized_safe_filter(toks: &str) -> bool {
    let lower = toks.to_ascii_lowercase();
    let mut idx = 0;
    while let Some(pos) = lower[idx..].find("|safe").or_else(|| lower[idx..].find("| safe")) {
        let abs = idx + pos;
        let before = lower[..abs].trim_end();
        let var_start = before
            .rfind(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))
            .map(|p| p + 1)
            .unwrap_or(0);
        let var_name = before[var_start..].trim();
        let is_sanitized_name = var_name.contains("sanitized")
            || var_name.contains("safe_")
            || var_name.contains("escaped")
            || var_name.contains("clean")
            || var_name.contains("trusted")
            || var_name.contains("purified");
        if !is_sanitized_name {
            return true;
        }
        idx = abs + 5;
    }
    false
}

fn handlebars_literal_has_unsanitized_triple_stache(tpl: &str) -> bool {
    let mut idx = 0;
    while let Some(pos) = tpl[idx..].find("{{{") {
        let start = idx + pos + 3;
        let end = tpl[start..]
            .find("}}}")
            .map(|e| start + e)
            .unwrap_or(tpl.len());
        let expr_l = tpl[start..end].trim().to_ascii_lowercase();
        let is_sanitized = expr_l.contains("sanitized")
            || expr_l.contains("safe_")
            || expr_l.contains("escaped")
            || expr_l.contains("clean")
            || expr_l.contains("trusted");
        if !is_sanitized {
            return true;
        }
        idx = end.saturating_add(3).min(tpl.len());
    }
    false
}

fn is_remote_host_uri(uri: &str, scheme: &str) -> bool {
    let lower = uri.trim().to_ascii_lowercase();
    let Some(rest) = lower.strip_prefix(scheme) else {
        return false;
    };
    let host_part = rest.rsplit('@').next().unwrap_or(rest);
    let host_only = host_part.split('/').next().unwrap_or(host_part);
    !host_only.is_empty()
        && !host_only.starts_with("localhost")
        && !host_only.starts_with("127.0.0.1")
        && !host_only.starts_with("[::1]")
        && !host_only.starts_with("::1")
        && !host_only.starts_with("0.0.0.0")
}

fn extract_dangerous_static_root(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Reference(er) => extract_dangerous_static_root(&er.expr),
        Expr::Paren(ep) => extract_dangerous_static_root(&ep.expr),
        Expr::Array(ea) => ea.elems.iter().find_map(extract_dangerous_static_root),
        Expr::Lit(ExprLit {
            lit: Lit::Str(ls), ..
        }) => {
            let v = ls.value();
            let t = v.trim();
            if matches!(
                t,
                "." | "./" | "/" | ".." | "../" | "/etc" | "/root" | "/home" | "/var" | "/proc"
            ) {
                Some(v)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn expr_is_uninit_slice_or_prim_array(expr: &Expr) -> bool {
    if expr_is_array_of_maybe_uninit(expr) {
        return false;
    }
    let s = compact_expr_snippet(expr).replace(' ', "");
    s.contains("MaybeUninit::<[") && s.contains(">::uninit(")
}

/// Checks for word-boundary token matches inside identifier/expression strings (split on non-alphanumeric
/// and `_`) so `"tar"` never matches `"start"` or `"target"`.
fn contains_word_token(s: &str, words: &[&str]) -> bool {
    s.split(|c: char| !c.is_ascii_alphanumeric())
        .any(|tok| !tok.is_empty() && words.contains(&tok))
}

fn has_wasm_cfg_attr(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|a| {
        if !a.path().is_ident("cfg") {
            return false;
        }
        let s = quote_like_attr(a).to_ascii_lowercase().replace(' ', "");
        (s.contains("target_family=\"wasm\"") || s.contains("target_arch=\"wasm32\""))
            && !s.contains("not(target_family=\"wasm\")")
            && !s.contains("not(target_arch=\"wasm32\")")
    })
}

fn quote_like_attr(attr: &Attribute) -> String {
    match &attr.meta {
        syn::Meta::List(ml) => ml.tokens.to_string(),
        _ => String::new(),
    }
}

/// Returns true for custom typed HTTP auth extractors like `ActixAuth`, `TenantAuth`, `ActixAccessManage`,
/// or middleware-injected `Extension<Session>` / `Extension<AuthContext>` while rejecting configuration/optional/error wrappers.
fn is_custom_auth_extractor_type(ty: &str) -> bool {
    let trimmed = ty.trim();
    if trimmed.starts_with("Option<")
        || trimmed.contains("Data<")
        || trimmed.contains("State<")
    {
        return false;
    }
    if let Some(rest) = trimmed
        .strip_prefix("Extension<")
        .or_else(|| trimmed.split_once("::Extension<").map(|(_, r)| r))
        .and_then(|s| s.strip_suffix('>'))
    {
        let inner = rest
            .trim()
            .trim_start_matches("Arc<")
            .trim_end_matches('>')
            .trim();
        let inner_short = inner
            .split('<')
            .next()
            .unwrap_or(inner)
            .rsplit("::")
            .next()
            .unwrap_or(inner);
        return matches!(
            inner_short,
            "Session"
                | "AuthSession"
                | "AuthContext"
                | "AuthenticatedUser"
                | "CurrentUser"
                | "Claims"
                | "Principal"
                | "Auth"
                | "SessionTokenHash"
        );
    }
    let no_ref = trimmed.trim_start_matches('&').trim_start_matches("mut ").trim();
    let base = no_ref.split('<').next().unwrap_or(no_ref).trim();
    let short = base.rsplit("::").next().unwrap_or(base);
    if short.ends_with("Config")
        || short.ends_with("Settings")
        || short.ends_with("Error")
        || short.ends_with("Mode")
        || short.ends_with("Scheme")
        || short.ends_with("Policy")
        || short.ends_with("Header")
        || short.ends_with("Options")
        || short.ends_with("Params")
        || short.ends_with("Request")
    {
        return false;
    }
    short == "Auth"
        || short.ends_with("Auth")
        || short.ends_with("AuthGuard")
        || short.ends_with("AccessManage")
        || short.ends_with("AccessGuard")
}

/// Returns true if a struct field type can hold raw cleartext secret data (strings/bytes/keys),
/// excluding non-secret schema/configuration descriptor structs such as OpenAPI `MetaOAuthFlow`.
fn is_secret_data_field_type(ty: &str) -> bool {
    let mut cur = ty.trim();
    loop {
        cur = cur.trim_start_matches('&').trim_start_matches("mut ").trim();
        let unwrapped = ["Option<", "Vec<", "Box<", "Arc<", "Rc<", "Cow<"]
            .iter()
            .find_map(|p| cur.strip_prefix(p).and_then(|s| s.strip_suffix('>')));
        match unwrapped {
            Some(inner) => cur = inner.trim(),
            None => break,
        }
    }
    // Strip lifetime prefixes like `'a, str` or `'a [u8]`
    let cur = if let Some(rest) = cur.strip_prefix('\'') {
        rest.trim_start_matches(|c: char| c.is_ascii_alphanumeric() || c == '_')
            .trim_start_matches(',')
            .trim()
    } else {
        cur
    };
    let lower = cur.to_ascii_lowercase();
    cur.is_empty()
        || cur == "String"
        || cur.ends_with("::String")
        || cur == "str"
        || cur.contains("[u8")
        || cur == "u8"
        || lower == "bytes"
        || lower.ends_with("::bytes")
        || lower.contains("fixedbytes")
        || cur == "B256"
        || cur.ends_with("::B256")
        || lower.contains("compactstring")
        || lower.contains("smolstr")
        || lower.contains("password")
        || lower.contains("secret")
        || lower.contains("token")
        || lower.contains("key")
        || lower.contains("credential")
}

fn extract_pin_new_unchecked_target(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Unsafe(eu) if eu.block.stmts.len() == 1 => {
            if let Stmt::Expr(inner, _) = &eu.block.stmts[0] {
                return extract_pin_new_unchecked_target(inner);
            }
            None
        }
        Expr::Block(eb) if eb.block.stmts.len() == 1 => {
            if let Stmt::Expr(inner, _) = &eb.block.stmts[0] {
                return extract_pin_new_unchecked_target(inner);
            }
            None
        }
        Expr::Paren(ep) => extract_pin_new_unchecked_target(&ep.expr),
        Expr::Call(ec) => {
            let p = expr_path_string(&ec.func);
            if matches!(
                p.as_str(),
                "Pin::new_unchecked" | "std::pin::Pin::new_unchecked" | "core::pin::Pin::new_unchecked"
            ) {
                if let Some(Expr::Reference(er)) = ec.args.first() {
                    if er.mutability.is_some() {
                        return expr_single_ident(&er.expr);
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn peel_parens_refs(mut expr: &Expr) -> &Expr {
    loop {
        match expr {
            Expr::Paren(ep) => expr = &ep.expr,
            Expr::Reference(er) => expr = &er.expr,
            _ => return expr,
        }
    }
}

fn peel_transparent_wrappers(mut expr: &Expr) -> &Expr {
    loop {
        match expr {
            Expr::Paren(ep) => expr = &ep.expr,
            Expr::Reference(er) => expr = &er.expr,
            Expr::Try(et) => expr = &et.expr,
            Expr::Await(ea) => expr = &ea.base,
            Expr::Call(ec) if ec.args.len() == 1 => {
                let p = expr_path_string(&ec.func);
                if matches!(
                    p.as_str(),
                    "Arc::new"
                        | "std::sync::Arc::new"
                        | "alloc::sync::Arc::new"
                        | "Rc::new"
                        | "std::rc::Rc::new"
                        | "Box::new"
                        | "std::boxed::Box::new"
                        | "Mutex::new"
                        | "std::sync::Mutex::new"
                        | "tokio::sync::Mutex::new"
                        | "parking_lot::Mutex::new"
                        | "RwLock::new"
                        | "std::sync::RwLock::new"
                        | "tokio::sync::RwLock::new"
                        | "parking_lot::RwLock::new"
                        | "RefCell::new"
                        | "std::cell::RefCell::new"
                        | "Some"
                        | "Ok"
                ) {
                    expr = &ec.args[0];
                    continue;
                }
                return expr;
            }
            _ => return expr,
        }
    }
}

fn peel_ok_some_newtype(mut expr: &Expr) -> &Expr {
    loop {
        match expr {
            Expr::Paren(ep) => expr = &ep.expr,
            Expr::Reference(er) => expr = &er.expr,
            Expr::Try(et) => expr = &et.expr,
            Expr::Await(ea) => expr = &ea.base,
            Expr::Call(ec) if ec.args.len() == 1 => {
                let p = expr_path_string(&ec.func);
                let short = p.rsplit("::").next().unwrap_or(&p);
                // Peel `Ok(...)`, `Some(...)`, or newtype tuple-struct wrapper `SanitizedPath(...)`
                if matches!(short, "Ok" | "Some")
                    || (!short.is_empty()
                        && short.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                        && !p.contains("::"))
                {
                    expr = &ec.args[0];
                    continue;
                }
                return expr;
            }
            _ => return expr,
        }
    }
}

fn expr_is_error_or_unit_return(expr: &Expr) -> bool {
    let e = peel_parens_refs(expr);
    match e {
        Expr::Tuple(et) if et.elems.is_empty() => true,
        Expr::Path(ep) => {
            let p = expr_path_string(e);
            p == "None" || p.ends_with("::None") || ep.path.segments.last().is_some_and(|s| s.ident == "None")
        }
        Expr::Call(ec) => {
            let p = expr_path_string(&ec.func);
            let short = p.rsplit("::").next().unwrap_or(&p);
            if short == "Err" {
                return true;
            }
            if short == "Ok" && ec.args.len() == 1 {
                if let Expr::Tuple(et) = peel_parens_refs(&ec.args[0]) {
                    if et.elems.is_empty() {
                        return true;
                    }
                }
            }
            false
        }
        _ => false,
    }
}

fn extract_field_path(ef: &syn::ExprField) -> Option<String> {
    let member = member_to_string(&ef.member);
    let base = extract_value_path(&ef.base)?;
    Some(format!("{base}.{member}"))
}

fn extract_value_path(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Path(ep) if ep.path.segments.len() == 1 => {
            Some(ep.path.segments[0].ident.to_string())
        }
        Expr::Field(ef) => extract_field_path(ef),
        Expr::Paren(ep) => extract_value_path(&ep.expr),
        Expr::Reference(er) => extract_value_path(&er.expr),
        Expr::Unary(syn::ExprUnary {
            op: syn::UnOp::Deref(_),
            expr,
            ..
        }) => extract_value_path(expr),
        Expr::Try(et) => extract_value_path(&et.expr),
        Expr::Await(ea) => extract_value_path(&ea.base),
        Expr::MethodCall(emc)
            if matches!(
                emc.method.to_string().as_str(),
                "lock"
                    | "read"
                    | "write"
                    | "try_lock"
                    | "try_read"
                    | "try_write"
                    | "unwrap"
                    | "expect"
                    | "as_ref"
                    | "as_mut"
                    | "deref"
                    | "deref_mut"
                    | "borrow"
                    | "borrow_mut"
                    | "clone"
            ) =>
        {
            extract_value_path(&emc.receiver)
        }
        _ => None,
    }
}

fn call_transmutes_lifetime_to_static(ec: &ExprCall) -> bool {
    fn ref_has_static_lifetime(ty: &Type) -> bool {
        match ty {
            Type::Reference(tr) => tr
                .lifetime
                .as_ref()
                .map(|lt| lt.ident == "static")
                .unwrap_or(false),
            _ => false,
        }
    }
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
                    return ref_has_static_lifetime(types[1]) && !ref_has_static_lifetime(types[0]);
                }
            }
        }
    }
    false
}

/// Detects `impl fmt::Debug for T` implementations that explicitly redact their inner value
/// (e.g. `write!(f, "****")`, `write!(f, "<redacted>")`, `finish_non_exhaustive()`).
fn impl_debug_redacts_value(items: &[syn::ImplItem]) -> bool {
    use syn::visit::Visit;
    struct DebugFmtVisitor {
        has_redaction: bool,
        leaks_inner: bool,
    }
    impl DebugFmtVisitor {
        fn inspect_text(&mut self, raw: &str) {
            let lower = raw.to_ascii_lowercase();
            if lower.contains("***")
                || lower.contains("redacted")
                || lower.contains("hidden")
                || lower.contains("masked")
                || lower.contains("finish_non_exhaustive")
            {
                self.has_redaction = true;
            }
            if lower.contains("self.0") || lower.contains("self . 0") {
                self.leaks_inner = true;
            }
        }
    }
    impl<'ast> Visit<'ast> for DebugFmtVisitor {
        fn visit_macro(&mut self, node: &'ast syn::Macro) {
            self.inspect_text(&node.tokens.to_string());
        }
        fn visit_lit_str(&mut self, node: &'ast syn::LitStr) {
            self.inspect_text(&node.value());
        }
        fn visit_expr_method_call(&mut self, node: &'ast ExprMethodCall) {
            if node.method == "finish_non_exhaustive" {
                self.has_redaction = true;
            }
            syn::visit::visit_expr_method_call(self, node);
        }
        fn visit_expr_field(&mut self, node: &'ast syn::ExprField) {
            if let syn::Member::Unnamed(idx) = &node.member {
                if idx.index == 0 && expr_single_ident(&node.base).as_deref() == Some("self") {
                    self.leaks_inner = true;
                }
            }
            syn::visit::visit_expr_field(self, node);
        }
    }
    for ii in items {
        if let syn::ImplItem::Fn(m) = ii {
            if m.sig.ident == "fmt" {
                let mut v = DebugFmtVisitor {
                    has_redaction: false,
                    leaks_inner: false,
                };
                v.visit_block(&m.block);
                if v.has_redaction && !v.leaks_inner {
                    return true;
                }
            }
        }
    }
    false
}

fn call_transmutes_raw_ptr_to_ref(ec: &ExprCall) -> bool {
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
                    let src_s = type_to_compact_string(types[0]);
                    let src_is_ptr_or_addr = matches!(types[0], Type::Ptr(_))
                        || matches!(src_s.as_str(), "usize" | "isize");
                    let dst_is_ref = matches!(types[1], Type::Reference(_));
                    return src_is_ptr_or_addr && dst_is_ref;
                }
            }
        }
    }
    false
}

fn call_transmute_copy_widens_primitive(ec: &ExprCall) -> bool {
    fn prim_size(s: &str) -> Option<usize> {
        match s {
            "bool" | "u8" | "i8" => Some(1),
            "u16" | "i16" => Some(2),
            "u32" | "i32" | "f32" | "char" => Some(4),
            "u64" | "i64" | "f64" => Some(8),
            "u128" | "i128" => Some(16),
            _ => None,
        }
    }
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
                    let s0 = type_to_compact_string(types[0]);
                    let s1 = type_to_compact_string(types[1]);
                    if let (Some(a), Some(b)) = (prim_size(&s0), prim_size(&s1)) {
                        return a < b;
                    }
                }
            }
        }
    }
    false
}

fn extract_lvalue_paths(expr: &Expr) -> Vec<String> {
    if let Some(p) = extract_value_path(expr) {
        return vec![p];
    }
    collect_expr_idents(expr)
}

fn extract_mut_receiver_path(expr: &Expr) -> Option<String> {
    extract_value_path(expr)
}

fn infer_typed_parse_sanitization(pat: &Pat, rhs: &Expr) -> Option<(TaintMask, String)> {
    let Pat::Type(pt) = pat else {
        return None;
    };
    let rhs_l = compact_expr_snippet(rhs).to_ascii_lowercase();
    if !rhs_l.contains(".parse(") {
        return None;
    }
    let ty_str = type_to_compact_string(&pt.ty);
    let ty_short = ty_str.rsplit("::").next().unwrap_or(&ty_str);
    let is_strict_type = matches!(
        ty_short,
        "u8" | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
            | "f32"
            | "f64"
            | "bool"
            | "Uuid"
            | "IpAddr"
            | "Ipv4Addr"
            | "Ipv6Addr"
            | "SocketAddr"
            | "NonZeroU8"
            | "NonZeroU16"
            | "NonZeroU32"
            | "NonZeroU64"
            | "NonZeroUsize"
    );
    if is_strict_type {
        Some((
            strict_parser_allowlist_mask(),
            format!("strict typed `.parse()` to `{ty_short}`"),
        ))
    } else {
        None
    }
}

fn expr_uses_ct_eq(expr: &Expr) -> bool {
    let txt = compact_expr_snippet(expr).to_ascii_lowercase();
    expr_uses_ct_eq_lower(&txt)
}

fn expr_uses_ct_eq_lower(txt: &str) -> bool {
    txt.contains(".ct_eq(")
        || txt.contains("constanttimeeq::ct_eq(")
        || txt.contains("verify_slices_are_equal(")
}

fn extract_regex_literal_from_expr(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Call(ec) => {
            let p = expr_path_string(&ec.func);
            if p.ends_with("Regex::new") || p.ends_with("RegexBuilder::new") {
                if let Some(Expr::Lit(ExprLit {
                    lit: Lit::Str(ls), ..
                })) = ec.args.first()
                {
                    return Some(ls.value());
                }
            }
            for a in &ec.args {
                if let Some(found) = extract_regex_literal_from_expr(a) {
                    return Some(found);
                }
            }
            None
        }
        Expr::MethodCall(emc) => extract_regex_literal_from_expr(&emc.receiver),
        Expr::Try(et) => extract_regex_literal_from_expr(&et.expr),
        Expr::Paren(ep) => extract_regex_literal_from_expr(&ep.expr),
        Expr::Reference(er) => extract_regex_literal_from_expr(&er.expr),
        _ => None,
    }
}

/// Strictly verifies that a regex pattern is an anchored allowlist safe against injection payloads.
/// Rejects unanchored regexes (`[a-z]+`), catch-alls (`^.*$`, `^.+$`), negated classes (`^[^;]+$`)
/// and patterns containing dangerous metacharacters (`'`, `"`, `<`, `>`, `;`, `` ` ``, `..`).
fn is_anchored_safe_regex_pattern(pat: &str) -> bool {
    let anchored_start = pat.starts_with('^') || pat.starts_with("\\A");
    let anchored_end = pat.ends_with('$') || pat.ends_with("\\z");
    if !anchored_start || !anchored_end {
        return false;
    }
    if pat.contains(".*") || pat.contains(".+") || pat.contains("\\s\\S") || pat.contains("[^") {
        return false;
    }
    let inner = pat
        .trim_start_matches('^')
        .trim_start_matches("\\A")
        .trim_end_matches('$')
        .trim_end_matches("\\z");
    if inner.is_empty() {
        return false;
    }
    !inner.contains('\'')
        && !inner.contains('"')
        && !inner.contains('<')
        && !inner.contains('>')
        && !inner.contains(';')
        && !inner.contains('`')
        && !inner.contains("..")
}

fn extract_anchored_regex_guard(
    cond: &Expr,
    global_regexes: &HashMap<String, String>,
    local_regexes: &HashMap<String, String>,
) -> Option<(Vec<String>, String)> {
    let Expr::MethodCall(emc) = peel_parens_refs(cond) else {
        return None;
    };
    if emc.method != "is_match" || emc.args.is_empty() {
        return None;
    }
    let pat = extract_regex_literal_from_expr(&emc.receiver).or_else(|| {
        let recv_name = extract_base_receiver_ident(&emc.receiver)?;
        local_regexes
            .get(&recv_name)
            .or_else(|| global_regexes.get(&recv_name))
            .cloned()
    })?;
    if !is_anchored_safe_regex_pattern(&pat) {
        return None;
    }
    let target_vars = collect_expr_idents(&emc.args[0]);
    if target_vars.is_empty() {
        None
    } else {
        Some((target_vars, pat))
    }
}

fn pat_is_static_literal_allowlist(pat: &Pat) -> bool {
    match pat {
        Pat::Lit(_) => true,
        Pat::Or(po) => !po.cases.is_empty() && po.cases.iter().all(pat_is_static_literal_allowlist),
        Pat::Reference(pr) => pat_is_static_literal_allowlist(&pr.pat),
        Pat::Paren(pp) => pat_is_static_literal_allowlist(&pp.pat),
        Pat::TupleStruct(pts) => {
            let p = pts
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default();
            matches!(p.as_str(), "Some" | "Ok")
                && !pts.elems.is_empty()
                && pts.elems.iter().all(pat_is_static_literal_allowlist)
        }
        _ => false,
    }
}

/// Parses `matches!(expr, "a.com" | "b.com")` and returns target variables + proof reason
/// ONLY when every alternative in the pattern is a compile-time static literal (no wildcards/bindings).
fn extract_matches_macro_guard(cond: &Expr) -> Option<(Vec<String>, String)> {
    let Expr::Macro(em) = peel_parens_refs(cond) else {
        return None;
    };
    let mname = em.mac.path.segments.last()?.ident.to_string();
    if mname != "matches" {
        return None;
    }
    // Split macro tokens at the top-level comma: `<expr>, <pat> [if <guard>]`
    let mut expr_tokens = Vec::new();
    let mut pat_tokens = Vec::new();
    let mut seen_comma = false;
    for tt in em.mac.tokens.clone() {
        if !seen_comma {
            if matches!(&tt, proc_macro2::TokenTree::Punct(p) if p.as_char() == ',') {
                seen_comma = true;
            } else {
                expr_tokens.push(tt);
            }
        } else {
            pat_tokens.push(tt);
        }
    }
    if !seen_comma || expr_tokens.is_empty() || pat_tokens.is_empty() {
        return None;
    }
    let expr_stream: proc_macro2::TokenStream = expr_tokens.into_iter().collect();
    let pat_stream: proc_macro2::TokenStream = pat_tokens.into_iter().collect();
    let target_expr: Expr = syn::parse2(expr_stream).ok()?;
    let pat: Pat = syn::parse::Parser::parse2(Pat::parse_multi, pat_stream).ok()?;
    if !pat_is_static_literal_allowlist(&pat) {
        return None;
    }
    let vars = collect_expr_idents(&target_expr);
    if vars.is_empty() {
        None
    } else {
        Some((vars, "dominating `matches!(...)` static-literal allowlist".into()))
    }
}

/// Recognizes dominating `parse::<u64>()` / `Uuid::parse_str()` / `u64::from_str()` condition checks:
/// - `if q.id.parse::<u64>().is_err() { return Err(...); }`
/// - `if Uuid::parse_str(&q.id).is_ok() { ... }`
/// - `if let Ok(_) = q.id.parse::<u64>() { ... }`
/// - `if let Err(_) = Uuid::parse_str(&q.id) { return Err(...); }`
fn extract_parse_condition_guard(cond: &Expr) -> Option<(Vec<String>, bool, String)> {
    let c = peel_parens_refs(cond);
    if let Expr::MethodCall(emc) = c {
        let m = emc.method.to_string();
        if matches!(m.as_str(), "is_ok" | "is_err") {
            let recv_l = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
            let is_strict = recv_l.contains("uuid::parse_str(")
                || recv_l.contains(".parse::<u")
                || recv_l.contains(".parse::<i")
                || recv_l.contains(".parse::<bool")
                || recv_l.contains(".parse::<f")
                || recv_l.contains("::from_str(");
            if is_strict {
                let vars = collect_expr_idents(&emc.receiver);
                if !vars.is_empty() {
                    let on_true = m == "is_ok";
                    let reason = if recv_l.contains("uuid") {
                        "dominating `Uuid::parse_str()` validation".into()
                    } else {
                        "dominating strict numeric `.parse()` validation".into()
                    };
                    return Some((vars, on_true, reason));
                }
            }
        }
    }
    if let Expr::Let(el) = c {
        let ptxt = compact_pat_snippet(&el.pat);
        let is_ok = ptxt.starts_with("Ok(");
        let is_err = ptxt.starts_with("Err(");
        if is_ok || is_err {
            let rhs_l = compact_expr_snippet(&el.expr).to_ascii_lowercase();
            let is_strict = rhs_l.contains("uuid::parse_str(")
                || rhs_l.contains(".parse::<u")
                || rhs_l.contains(".parse::<i")
                || rhs_l.contains(".parse::<bool")
                || rhs_l.contains(".parse::<f")
                || rhs_l.contains("::from_str(");
            if is_strict {
                let vars = collect_expr_idents(&el.expr);
                if !vars.is_empty() {
                    let reason = if rhs_l.contains("uuid") {
                        "dominating `Uuid::parse_str()` validation".into()
                    } else {
                        "dominating strict numeric `.parse()` validation".into()
                    };
                    return Some((vars, is_ok, reason));
                }
            }
        }
    }
    None
}

fn expr_diverges(expr: &Expr) -> bool {
    match peel_parens_refs(expr) {
        Expr::Return(_) | Expr::Break(_) | Expr::Continue(_) => true,
        Expr::Macro(em) => {
            let m = em
                .mac
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default();
            matches!(m.as_str(), "panic" | "unreachable" | "todo" | "unimplemented")
        }
        Expr::Block(eb) => eb.block.stmts.last().is_some_and(|s| match s {
            Stmt::Expr(e, _) => expr_diverges(e),
            _ => false,
        }),
        _ => false,
    }
}

/// Distinguishes compiler/AST/Wasm type-system signature parameters (`VMSharedTypeIndex`, `Signature`)
/// from cryptographic signatures/MACs (`&[u8]`, `&str`, `Vec<u8>`, `Hmac`).
fn is_non_crypto_signature_param(var: &str, ty: &str) -> bool {
    let vl = var.to_ascii_lowercase();
    if !vl.contains("signature") {
        return false;
    }
    if vl.contains("hmac")
        || vl.contains("mac")
        || vl.contains("webhook")
        || vl.contains("stripe")
        || vl.contains("jwt")
        || vl.contains("jws")
        || vl.contains("ed25519")
        || vl.contains("ecdsa")
        || vl.contains("rsa")
    {
        return false;
    }
    let tl = ty.to_ascii_lowercase();
    let trimmed_base = ty
        .trim()
        .trim_start_matches('&')
        .trim_start_matches("mut ")
        .trim()
        .split('<')
        .next()
        .unwrap_or("")
        .rsplit("::")
        .next()
        .unwrap_or("");
    tl.contains("typeindex")
        || tl.contains("funcindex")
        || tl.contains("sigindex")
        || tl.contains("callablesignature")
        || tl.contains("typesignature")
        || tl.contains("fnsignature")
        || tl.contains("signaturescheme")
        || tl.contains("box<signature>")
        || tl.contains("option<signature>")
        || tl.contains("<signature>")
        || matches!(trimmed_base, "Signature" | "Signatures" | "SignatureScheme")
        || matches!(
            ty.trim_start_matches('&').trim(),
            "u8" | "u16" | "u32" | "u64" | "usize" | "i32" | "i64" | "bool"
        )
}

/// Collects variables whose `.len()` or `.count_bytes()` is passed as an argument in the same FFI call.
fn collect_sibling_len_vars(args: &syn::punctuated::Punctuated<Expr, syn::Token![,]>) -> Vec<String> {
    fn find_len_var(expr: &Expr) -> Option<String> {
        match expr {
            Expr::Cast(ec) => find_len_var(&ec.expr),
            Expr::Reference(er) => find_len_var(&er.expr),
            Expr::Paren(ep) => find_len_var(&ep.expr),
            Expr::Try(et) => find_len_var(&et.expr),
            Expr::Call(ec) => ec.args.first().and_then(find_len_var),
            Expr::MethodCall(emc) => {
                let m = emc.method.to_string();
                if matches!(m.as_str(), "len" | "count_bytes") && emc.args.is_empty() {
                    expr_single_ident(&emc.receiver)
                        .or_else(|| collect_expr_idents(&emc.receiver).into_iter().next())
                } else if matches!(m.as_str(), "try_into" | "unwrap" | "expect") {
                    find_len_var(&emc.receiver)
                } else {
                    None
                }
            }
            _ => None,
        }
    }
    args.iter().filter_map(find_len_var).collect()
}

/// Returns true if a `Regex::new`/`RegexSet::new` argument is loop-invariant (constant string literal,
/// literal array, or `UPPER_SNAKE_CASE` constant) and therefore hoistable to `OnceLock`/`LazyLock`.
fn expr_is_loop_invariant_regex_arg(expr: &Expr) -> bool {
    match expr {
        Expr::Reference(er) => expr_is_loop_invariant_regex_arg(&er.expr),
        Expr::Paren(ep) => expr_is_loop_invariant_regex_arg(&ep.expr),
        Expr::Lit(ExprLit {
            lit: Lit::Str(_), ..
        }) => true,
        Expr::Array(ea) => !ea.elems.is_empty() && ea.elems.iter().all(expr_is_loop_invariant_regex_arg),
        Expr::Path(ep) => ep.path.segments.last().is_some_and(|seg| {
            let s = seg.ident.to_string();
            !s.is_empty() && s.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
        }),
        _ => false,
    }
}

fn expr_is_static_literal_value(expr: &Expr) -> bool {
    match peel_parens_refs(expr) {
        Expr::Lit(_) => true,
        Expr::Block(eb) => matches!(
            eb.block.stmts.last(),
            Some(Stmt::Expr(e, None)) if expr_is_static_literal_value(e)
        ),
        Expr::MethodCall(emc)
            if matches!(
                emc.method.to_string().as_str(),
                "to_string" | "to_owned" | "into"
            ) =>
        {
            expr_is_static_literal_value(&emc.receiver)
        }
        Expr::Call(ec) if ec.args.len() == 1 => {
            let p = expr_path_string(&ec.func);
            let short = p.rsplit("::").next().unwrap_or(&p);
            (matches!(p.as_str(), "String::from" | "PathBuf::from" | "Some" | "Ok")
                || matches!(short, "Ok" | "Some" | "from"))
                && expr_is_static_literal_value(&ec.args[0])
        }
        _ => false,
    }
}

/// Returns true when every non-diverging arm/branch of a `match` or `if/else` returns a
/// compile-time static literal (e.g. `let col = match q.sort.as_str() { "name" => "name", _ => "id" };`).
fn expr_is_exhaustive_literal_select(expr: &Expr) -> bool {
    match peel_parens_refs(expr) {
        Expr::Block(eb) if eb.block.stmts.len() == 1 => {
            if let Stmt::Expr(inner, None) = &eb.block.stmts[0] {
                return expr_is_exhaustive_literal_select(inner);
            }
            false
        }
        Expr::Match(em) if !em.arms.is_empty() => {
            let mut saw_value_arm = false;
            for arm in &em.arms {
                if expr_diverges(&arm.body) {
                    continue;
                }
                if !expr_is_static_literal_value(&arm.body) {
                    return false;
                }
                saw_value_arm = true;
            }
            saw_value_arm
        }
        Expr::If(ei) => {
            let Some((_, ref else_e)) = ei.else_branch else {
                return false;
            };
            let then_ok = ei.then_branch.stmts.last().is_some_and(|s| match s {
                Stmt::Expr(e, None) => expr_is_static_literal_value(e) || expr_diverges(e),
                Stmt::Expr(e, Some(_)) => expr_diverges(e),
                _ => false,
            });
            let else_ok = expr_is_static_literal_value(else_e)
                || expr_diverges(else_e)
                || expr_is_exhaustive_literal_select(else_e);
            then_ok && else_ok
        }
        _ => false,
    }
}

fn expr_full_tokens_lower(expr: &Expr) -> String {
    fn walk(e: &Expr, out: &mut String) {
        match e {
            Expr::Macro(em) => {
                let m = em
                    .mac
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect::<Vec<_>>()
                    .join("::");
                out.push_str(&m);
                out.push_str("!(");
                out.push_str(&em.mac.tokens.to_string().replace(' ', ""));
                out.push(')');
            }
            Expr::Unary(syn::ExprUnary {
                op: syn::UnOp::Not(_),
                expr,
                ..
            }) => {
                out.push('!');
                walk(expr, out);
            }
            Expr::Paren(ep) => walk(&ep.expr, out),
            Expr::Block(eb) => {
                for s in &eb.block.stmts {
                    if let Stmt::Expr(inner, _) = s {
                        walk(inner, out);
                    }
                }
            }
            Expr::Match(em) => {
                out.push_str("match{");
                for arm in &em.arms {
                    out.push_str(&compact_pat_snippet(&arm.pat));
                    out.push_str("=>");
                    walk(&arm.body, out);
                    out.push(',');
                }
                out.push('}');
            }
            Expr::Binary(eb) => {
                walk(&eb.left, out);
                walk(&eb.right, out);
            }
            Expr::MethodCall(emc) => {
                walk(&emc.receiver, out);
                out.push('.');
                out.push_str(&emc.method.to_string());
                out.push('(');
                for a in &emc.args {
                    walk(a, out);
                }
                out.push(')');
            }
            Expr::Call(ec) => {
                out.push_str(&expr_path_string(&ec.func));
                out.push('(');
                for a in &ec.args {
                    walk(a, out);
                }
                out.push(')');
            }
            _ => out.push_str(&compact_expr_snippet(e)),
        }
    }
    let mut s = String::new();
    walk(expr, &mut s);
    s.to_ascii_lowercase()
}

fn extract_path_components_guard(cond: &Expr) -> Option<(Vec<String>, bool, String)> {
    let Expr::MethodCall(emc) = peel_parens_refs(cond) else {
        return None;
    };
    let m = emc.method.to_string();
    if !matches!(m.as_str(), "all" | "any") || emc.args.is_empty() {
        return None;
    }
    let recv_l = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
    if !recv_l.contains(".components()") {
        return None;
    }
    let Expr::Closure(cl) = peel_parens_refs(&emc.args[0]) else {
        return None;
    };
    let body_l = expr_full_tokens_lower(&cl.body);
    let vars = collect_expr_idents(&emc.receiver);
    if vars.is_empty() {
        return None;
    }
    if m == "all" && body_l.contains("component::normal") && !body_l.contains("!matches!") {
        return Some((
            vars,
            true,
            "dominating Path::components() Component::Normal allowlist".into(),
        ));
    }
    if m == "any"
        && ((body_l.contains("!matches!") && body_l.contains("component::normal"))
            || body_l.contains("parentdir")
            || body_l.contains("rootdir")
            || body_l.contains("prefix("))
    {
        return Some((
            vars,
            false,
            "dominating Path::components() traversal rejection".into(),
        ));
    }
    None
}

fn block_contains_await(block: &Block) -> bool {
    use syn::visit::Visit;
    struct AwaitVisitor(bool);
    impl<'ast> Visit<'ast> for AwaitVisitor {
        fn visit_expr_await(&mut self, _: &'ast syn::ExprAwait) {
            self.0 = true;
        }
    }
    let mut v = AwaitVisitor(false);
    v.visit_block(block);
    v.0
}

/// Extracts integer variables whose upper/non-zero range is validated by a condition
/// (`x <= N` / `x < N` -> bounded on `then` branch; `x > N` / `x >= N` -> bounded on continuation after early return).
fn extract_range_bounded_vars(cond: &Expr) -> (Vec<String>, Vec<String>) {
    match cond {
        Expr::Paren(ep) => extract_range_bounded_vars(&ep.expr),
        Expr::MethodCall(emc) if emc.method == "contains" && emc.args.len() == 1 => {
            if let Expr::Range(er) = peel_parens_refs(&emc.receiver) {
                let start_const = er.start.as_deref().map(expr_is_const_bound).unwrap_or(true);
                let end_const = er.end.as_deref().map(expr_is_const_bound).unwrap_or(false);
                if start_const && end_const {
                    if let Some(id) = expr_single_ident(&emc.args[0]) {
                        return (vec![id], Vec::new());
                    }
                }
            }
            (Vec::new(), Vec::new())
        }
        Expr::Binary(eb) => {
            if matches!(eb.op, BinOp::And(_)) {
                let (mut t1, _) = extract_range_bounded_vars(&eb.left);
                let (t2, _) = extract_range_bounded_vars(&eb.right);
                t1.extend(t2);
                return (t1, Vec::new());
            }
            if matches!(eb.op, BinOp::Or(_)) {
                let (_, mut f1) = extract_range_bounded_vars(&eb.left);
                let (_, f2) = extract_range_bounded_vars(&eb.right);
                f1.extend(f2);
                return (Vec::new(), f1);
            }
            if let Some(lhs_id) = expr_single_ident(&eb.left) {
                if expr_is_const_bound(&eb.right) {
                    match eb.op {
                        BinOp::Lt(_) | BinOp::Le(_) => return (vec![lhs_id], Vec::new()),
                        BinOp::Gt(_) | BinOp::Ge(_) => {
                            if expr_int_value(&eb.right) == Some(0) {
                                return (vec![lhs_id], Vec::new());
                            }
                            return (Vec::new(), vec![lhs_id]);
                        }
                        BinOp::Eq(_) if expr_int_value(&eb.right) == Some(0) => {
                            return (Vec::new(), vec![lhs_id]);
                        }
                        BinOp::Ne(_) if expr_int_value(&eb.right) == Some(0) => {
                            return (vec![lhs_id], Vec::new());
                        }
                        _ => {}
                    }
                }
            }
            (Vec::new(), Vec::new())
        }
        _ => (Vec::new(), Vec::new()),
    }
}

/// Proves `items.len().checked_sub(k).map(|idx| items[idx])` bounds-safe when `k >= 1`
/// (either a positive integer literal or a variable proved non-zero in the enclosing scope).
fn extract_checked_sub_len_guard(
    recv: &Expr,
    closure_arg: &Expr,
    nonzero_vars: &HashSet<String>,
) -> Vec<String> {
    let Expr::MethodCall(sub_mc) = recv else {
        return Vec::new();
    };
    if sub_mc.method != "checked_sub" || sub_mc.args.len() != 1 {
        return Vec::new();
    }
    let Expr::MethodCall(len_mc) = &*sub_mc.receiver else {
        return Vec::new();
    };
    if len_mc.method != "len" || !len_mc.args.is_empty() {
        return Vec::new();
    }
    let k_nonzero = expr_int_value(&sub_mc.args[0]).is_some_and(|v| v >= 1)
        || expr_single_ident(&sub_mc.args[0]).is_some_and(|id| nonzero_vars.contains(&id));
    if !k_nonzero {
        return Vec::new();
    }
    let Expr::Closure(cl) = closure_arg else {
        return Vec::new();
    };
    let mut guarded = collect_expr_idents(&len_mc.receiver);
    for p in &cl.inputs {
        guarded.extend(collect_pat_idents(p));
    }
    guarded
}

/// For `http::Response::builder().status(...).header(...).body(payload)` chains, returns ONLY the
/// variables flowing into fallible metadata methods (`.status()`, `.header()`, `.uri()`, `.version()`),
/// excluding `.body(payload)` because `http::response::Builder::body()` never errors due to the body payload.
fn extract_http_response_builder_fallible_vars(expr: &Expr) -> Option<Vec<String>> {
    let Expr::MethodCall(body_mc) = expr else {
        return None;
    };
    if body_mc.method != "body" || body_mc.args.len() != 1 {
        return None;
    }
    let mut cur: &Expr = &body_mc.receiver;
    let mut meta_vars = Vec::new();
    let mut saw_response_builder = false;
    loop {
        match cur {
            Expr::MethodCall(mc) => {
                let m = mc.method.to_string();
                if matches!(m.as_str(), "status" | "header" | "uri" | "version" | "extension") {
                    for a in &mc.args {
                        meta_vars.extend(collect_expr_idents(a));
                    }
                }
                if m == "builder" {
                    let r = compact_expr_snippet(&mc.receiver).to_ascii_lowercase();
                    if r.contains("response") {
                        saw_response_builder = true;
                        break;
                    }
                }
                cur = &mc.receiver;
            }
            Expr::Call(ec) => {
                let p = expr_path_string(&ec.func).to_ascii_lowercase();
                if p.ends_with("response::builder") {
                    saw_response_builder = true;
                }
                break;
            }
            Expr::Path(ep) => {
                let p = ep
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect::<Vec<_>>()
                    .join("::")
                    .to_ascii_lowercase();
                if p.contains("builder") {
                    // Local `mut builder` may have had untrusted `.header()` added earlier; don't waive it
                    return None;
                }
                break;
            }
            _ => break,
        }
    }
    if saw_response_builder {
        Some(meta_vars)
    } else {
        None
    }
}

/// Parses top-level `tokio::select!` tokens and checks ONLY the polled future expressions
/// (between `=` and `=>`), ignoring arm handler blocks (`=> { ... }`) which execute only after winning.
fn select_polled_futures_have_cancel_hazard(tokens: &proc_macro2::TokenStream) -> bool {
    use proc_macro2::{Delimiter, TokenTree};
    let tts: Vec<TokenTree> = tokens.clone().into_iter().collect();
    let mut i = 0usize;
    let mut in_future_expr = false;
    let mut future_buf = String::new();
    let mut saw_eq = false;

    while i < tts.len() {
        match &tts[i] {
            TokenTree::Punct(p) if p.as_char() == '=' => {
                // Check for `=>`
                if let Some(TokenTree::Punct(p2)) = tts.get(i + 1) {
                    if p2.as_char() == '>' {
                        // End of future expression; check collected future text!
                        let compact = future_buf.replace(' ', "");
                        if compact.contains(".read_line(")
                            || compact.contains(".read_exact(")
                            || compact.contains(".read_to_end(")
                            || compact.contains(".write_all(")
                        {
                            return true;
                        }
                        future_buf.clear();
                        in_future_expr = false;
                        saw_eq = false;
                        i += 2;
                        // Skip arm handler expression until next comma or block end
                        if let Some(TokenTree::Group(g)) = tts.get(i) {
                            if g.delimiter() == Delimiter::Brace {
                                i += 1;
                                // Optional trailing comma after `{ ... }`
                                if let Some(TokenTree::Punct(c)) = tts.get(i) {
                                    if c.as_char() == ',' {
                                        i += 1;
                                    }
                                }
                                continue;
                            }
                        }
                        // Non-brace arm handler: advance until top-level `,`
                        while i < tts.len() {
                            if let TokenTree::Punct(c) = &tts[i] {
                                if c.as_char() == ',' {
                                    i += 1;
                                    break;
                                }
                            }
                            i += 1;
                        }
                        continue;
                    }
                }
                if !saw_eq {
                    saw_eq = true;
                    in_future_expr = true;
                } else if in_future_expr {
                    future_buf.push('=');
                }
            }
            TokenTree::Punct(p) if p.as_char() == ';' && !in_future_expr => {
                // e.g. `biased;` directive
            }
            tt => {
                if in_future_expr {
                    future_buf.push_str(&tt.to_string());
                }
            }
        }
        i += 1;
    }
    false
}

/// Returns true ONLY when `ty` directly holds a typed mutable raw data pointer (`*mut T` where `T`
/// is not opaque `c_void`, or `Option<*mut T>`), ignoring `extern "C" fn(*mut c_void, ...)` callbacks
/// and opaque `*mut c_void` C FFI userdata tokens.
fn type_has_non_opaque_raw_mut_ptr(ty: &Type) -> bool {
    match ty {
        Type::Ptr(tp) if tp.mutability.is_some() => {
            if matches!(&*tp.elem, Type::Tuple(tt) if tt.elems.is_empty()) {
                return false;
            }
            let elem = type_to_compact_string(&tp.elem).to_ascii_lowercase();
            let short = elem.rsplit("::").next().unwrap_or(&elem);
            short != "c_void" && short != "void" && short != "()"
        }
        Type::Group(tg) => type_has_non_opaque_raw_mut_ptr(&tg.elem),
        Type::Paren(tp) => type_has_non_opaque_raw_mut_ptr(&tp.elem),
        Type::Path(tp) => {
            if let Some(last) = tp.path.segments.last() {
                let seg_name = last.ident.to_string();
                if matches!(seg_name.as_str(), "Option" | "NonNull" | "ManuallyDrop") {
                    if let syn::PathArguments::AngleBracketed(ab) = &last.arguments {
                        return ab.args.iter().any(|a| match a {
                            syn::GenericArgument::Type(inner) => {
                                type_has_non_opaque_raw_mut_ptr(inner)
                            }
                            _ => false,
                        });
                    }
                }
            }
            false
        }
        _ => false,
    }
}

/// Returns true for `s.split(...)`, `s.rsplit(...)`, `s.splitn(k, ...)` / `s.rsplitn(k, ...)`
/// where `k >= 1`, whose Rust stdlib iterator is guaranteed to yield at least one item.
fn expr_is_nonempty_split_iter(expr: &Expr) -> bool {
    let Expr::MethodCall(emc) = peel_parens_refs(expr) else {
        return false;
    };
    let m = emc.method.to_string();
    match m.as_str() {
        "split" | "rsplit" | "split_inclusive" => !emc.args.is_empty(),
        "splitn" | "rsplitn" => emc
            .args
            .first()
            .and_then(expr_int_value)
            .is_some_and(|n| n >= 1),
        _ => false,
    }
}

/// Recognizes infallible `.next().unwrap()` on a `str::split` / `splitn(k >= 1)` iterator.
fn expr_is_infallible_split_next(expr: &Expr, split_vars: &HashSet<String>) -> bool {
    let Expr::MethodCall(emc) = peel_parens_refs(expr) else {
        return false;
    };
    if emc.method != "next" || !emc.args.is_empty() {
        return false;
    }
    if expr_is_nonempty_split_iter(&emc.receiver) {
        return true;
    }
    expr_single_ident(&emc.receiver).is_some_and(|id| split_vars.contains(&id))
}

/// Returns true when an expression constructs `None` or `Some(...)` directly (infallible internal state slot).
fn expr_is_option_some_or_none_constructor(expr: &Expr) -> bool {
    match peel_parens_refs(expr) {
        Expr::Path(ep) => ep
            .path
            .segments
            .last()
            .is_some_and(|s| s.ident == "None"),
        Expr::Call(ec) => expr_path_string(&ec.func)
            .rsplit("::")
            .next()
            .is_some_and(|s| s == "Some"),
        _ => false,
    }
}

/// Returns true if `.unwrap()`/`.expect()` receiver is `v` or `v.as_ref()` / `v.as_deref()` / `v.as_mut()`
/// where `v` is in `set`.
fn expr_unwrap_base_in_set(expr: &Expr, set: &HashSet<String>) -> bool {
    let mut cur = peel_parens_refs(expr);
    loop {
        match cur {
            Expr::Path(ep) if ep.path.segments.len() == 1 => {
                return set.contains(&ep.path.segments[0].ident.to_string());
            }
            Expr::MethodCall(emc)
                if matches!(
                    emc.method.to_string().as_str(),
                    "as_ref" | "as_mut" | "as_deref" | "as_deref_mut" | "clone" | "copied"
                ) =>
            {
                cur = peel_parens_refs(&emc.receiver);
            }
            _ => return false,
        }
    }
}

/// For 2-tuple `for (pat_a, pat_b) in expr` where `expr` pairs a receiver with a single iterator
/// argument (e.g. `left.zip(right)`, `body.into_bytes_iter(remotes)` — optionally wrapped in
/// `.map_err(...)?`), separates element-0 bindings from element-1 bindings so receiver taint never
/// cross-contaminates the paired argument's tuple slot.
#[allow(clippy::type_complexity)]
fn extract_paired_for_loop_sources(
    pat: &Pat,
    iter_expr: &Expr,
) -> Option<(Vec<String>, Vec<String>, Vec<String>, Vec<String>)> {
    let Pat::Tuple(pt) = pat else {
        return None;
    };
    if pt.elems.len() != 2 {
        return None;
    }
    let mut cur = iter_expr;
    loop {
        match cur {
            Expr::Try(et) => cur = &et.expr,
            Expr::Await(ea) => cur = &ea.base,
            Expr::Paren(ep) => cur = &ep.expr,
            Expr::Reference(er) => cur = &er.expr,
            Expr::MethodCall(emc)
                if matches!(
                    emc.method.to_string().as_str(),
                    "map_err" | "context" | "with_context" | "ok_or" | "ok_or_else" | "unwrap" | "expect"
                ) =>
            {
                cur = &emc.receiver;
            }
            _ => break,
        }
    }
    let Expr::MethodCall(emc) = cur else {
        return None;
    };
    if emc.args.len() != 1 {
        return None;
    }
    let m = emc.method.to_string();
    if !matches!(m.as_str(), "zip" | "into_bytes_iter") {
        return None;
    }
    let lhs_a = collect_pat_idents(&pt.elems[0]);
    let lhs_b = collect_pat_idents(&pt.elems[1]);
    let rhs_a = collect_expr_idents(&emc.receiver);
    let rhs_b = collect_expr_idents(&emc.args[0]);
    Some((lhs_a, rhs_a, lhs_b, rhs_b))
}

/// Inspects the complete AST of a `minijinja` `set_auto_escape_callback(...)` argument without
/// snippet truncation: returns true ONLY when the callback references `AutoEscape::None` AND never
/// delegates to `AutoEscape::Html`, `AutoEscape::Json` or `default_auto_escape_callback`.
fn expr_autoescape_callback_disables_all_escaping(expr: &Expr) -> bool {
    use syn::visit::Visit;
    struct AutoEscapeVisitor {
        saw_none: bool,
        saw_safe: bool,
    }
    impl<'ast> Visit<'ast> for AutoEscapeVisitor {
        fn visit_path(&mut self, path: &'ast syn::Path) {
            let p = path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect::<Vec<_>>()
                .join("::")
                .to_ascii_lowercase();
            if p.ends_with("autoescape::none") {
                self.saw_none = true;
            } else if p.ends_with("autoescape::html")
                || p.ends_with("autoescape::json")
                || p.ends_with("default_auto_escape_callback")
            {
                self.saw_safe = true;
            }
            syn::visit::visit_path(self, path);
        }
    }
    let mut v = AutoEscapeVisitor {
        saw_none: false,
        saw_safe: false,
    };
    v.visit_expr(expr);
    v.saw_none && !v.saw_safe
}

/// Zero-allocation first-token span extractor avoiding `syn::spanned::Spanned::span()`'s
/// full-subtree `ToTokens::to_tokens()` serialization on `Expr`, `ExprMethodCall`, `ExprCall`,
/// `Local`, `Macro`, `Pat`, etc. Preserves exact `.start()` line & column identically!
trait FastStartSpan {
    fn fast_start_span(&self) -> proc_macro2::Span;
}

#[inline]
fn path_start_span(p: &syn::Path) -> proc_macro2::Span {
    if let Some(lc) = p.leading_colon {
        return lc.spans[0];
    }
    if let Some(seg) = p.segments.first() {
        return seg.ident.span();
    }
    p.span()
}

#[inline]
fn attr_first_span(attrs: &[Attribute]) -> Option<proc_macro2::Span> {
    attrs.first().map(|a| a.pound_token.span)
}

impl FastStartSpan for Attribute {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        self.pound_token.span
    }
}

impl FastStartSpan for syn::Ident {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        self.span()
    }
}

impl FastStartSpan for syn::LitStr {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        self.span()
    }
}

impl FastStartSpan for syn::Macro {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        path_start_span(&self.path)
    }
}

impl FastStartSpan for syn::Local {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or(self.let_token.span)
    }
}

impl FastStartSpan for ExprMethodCall {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or_else(|| self.receiver.fast_start_span())
    }
}

impl FastStartSpan for ExprCall {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or_else(|| self.func.fast_start_span())
    }
}

impl FastStartSpan for ExprIf {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or(self.if_token.span)
    }
}

impl FastStartSpan for ExprMatch {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or(self.match_token.span)
    }
}

impl FastStartSpan for syn::ExprAssign {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or_else(|| self.left.fast_start_span())
    }
}

impl FastStartSpan for syn::ExprAwait {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or_else(|| self.base.fast_start_span())
    }
}

impl FastStartSpan for syn::ExprUnsafe {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or(self.unsafe_token.span)
    }
}

impl FastStartSpan for syn::ExprReturn {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or(self.return_token.span)
    }
}

impl FastStartSpan for syn::ExprBinary {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or_else(|| self.left.fast_start_span())
    }
}

impl FastStartSpan for syn::ExprIndex {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or_else(|| self.expr.fast_start_span())
    }
}

impl FastStartSpan for syn::ExprTry {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or_else(|| self.expr.fast_start_span())
    }
}

impl FastStartSpan for syn::ExprStruct {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs)
            .or_else(|| self.qself.as_ref().map(|q| q.lt_token.span))
            .unwrap_or_else(|| path_start_span(&self.path))
    }
}

impl FastStartSpan for syn::ExprLoop {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs)
            .or_else(|| self.label.as_ref().map(|l| l.name.apostrophe))
            .unwrap_or(self.loop_token.span)
    }
}

impl FastStartSpan for syn::ExprWhile {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs)
            .or_else(|| self.label.as_ref().map(|l| l.name.apostrophe))
            .unwrap_or(self.while_token.span)
    }
}

impl FastStartSpan for syn::ExprForLoop {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs)
            .or_else(|| self.label.as_ref().map(|l| l.name.apostrophe))
            .unwrap_or(self.for_token.span)
    }
}

impl FastStartSpan for syn::ExprCast {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or_else(|| self.expr.fast_start_span())
    }
}

impl FastStartSpan for syn::ExprUnary {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or_else(|| match &self.op {
            syn::UnOp::Deref(t) => t.span,
            syn::UnOp::Not(t) => t.span,
            syn::UnOp::Neg(t) => t.span,
            _ => self.span(),
        })
    }
}

impl FastStartSpan for syn::ExprReference {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or(self.and_token.span)
    }
}

impl FastStartSpan for syn::ExprField {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or_else(|| self.base.fast_start_span())
    }
}

impl FastStartSpan for syn::ExprBlock {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs)
            .or_else(|| self.label.as_ref().map(|l| l.name.apostrophe))
            .unwrap_or_else(|| self.block.brace_token.span.open())
    }
}

impl FastStartSpan for syn::ExprArray {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or_else(|| self.bracket_token.span.open())
    }
}

impl FastStartSpan for syn::ExprMacro {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or_else(|| self.mac.fast_start_span())
    }
}

impl FastStartSpan for syn::ExprLet {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or(self.let_token.span)
    }
}

impl FastStartSpan for Expr {
    fn fast_start_span(&self) -> proc_macro2::Span {
        match self {
            Expr::Array(e) => e.fast_start_span(),
            Expr::Assign(e) => e.fast_start_span(),
            Expr::Async(e) => attr_first_span(&e.attrs).unwrap_or(e.async_token.span),
            Expr::Await(e) => e.fast_start_span(),
            Expr::Binary(e) => e.fast_start_span(),
            Expr::Block(e) => e.fast_start_span(),
            Expr::Break(e) => attr_first_span(&e.attrs).unwrap_or(e.break_token.span),
            Expr::Call(e) => e.fast_start_span(),
            Expr::Cast(e) => e.fast_start_span(),
            Expr::Closure(e) => attr_first_span(&e.attrs)
                .or_else(|| e.lifetimes.as_ref().map(|l| l.for_token.span))
                .or_else(|| e.constness.as_ref().map(|c| c.span))
                .or_else(|| e.movability.as_ref().map(|m| m.span))
                .or_else(|| e.asyncness.as_ref().map(|a| a.span))
                .or_else(|| e.capture.as_ref().map(|c| c.span))
                .unwrap_or(e.or1_token.span),
            Expr::Const(e) => attr_first_span(&e.attrs).unwrap_or(e.const_token.span),
            Expr::Continue(e) => attr_first_span(&e.attrs).unwrap_or(e.continue_token.span),
            Expr::Field(e) => e.fast_start_span(),
            Expr::ForLoop(e) => e.fast_start_span(),
            Expr::If(e) => e.fast_start_span(),
            Expr::Index(e) => e.fast_start_span(),
            Expr::Infer(e) => attr_first_span(&e.attrs).unwrap_or(e.underscore_token.span),
            Expr::Let(e) => attr_first_span(&e.attrs).unwrap_or(e.let_token.span),
            Expr::Lit(e) => attr_first_span(&e.attrs).unwrap_or_else(|| e.lit.span()),
            Expr::Loop(e) => e.fast_start_span(),
            Expr::Macro(e) => e.fast_start_span(),
            Expr::Match(e) => e.fast_start_span(),
            Expr::MethodCall(e) => e.fast_start_span(),
            Expr::Paren(e) => {
                attr_first_span(&e.attrs).unwrap_or_else(|| e.paren_token.span.open())
            }
            Expr::Path(e) => attr_first_span(&e.attrs)
                .or_else(|| e.qself.as_ref().map(|q| q.lt_token.span))
                .unwrap_or_else(|| path_start_span(&e.path)),
            Expr::Range(e) => attr_first_span(&e.attrs)
                .or_else(|| e.start.as_ref().map(|s| s.fast_start_span()))
                .unwrap_or_else(|| match &e.limits {
                    syn::RangeLimits::HalfOpen(d) => d.spans[0],
                    syn::RangeLimits::Closed(d) => d.spans[0],
                }),
            Expr::RawAddr(e) => attr_first_span(&e.attrs).unwrap_or(e.and_token.span),
            Expr::Reference(e) => e.fast_start_span(),
            Expr::Repeat(e) => {
                attr_first_span(&e.attrs).unwrap_or_else(|| e.bracket_token.span.open())
            }
            Expr::Return(e) => e.fast_start_span(),
            Expr::Struct(e) => e.fast_start_span(),
            Expr::Try(e) => e.fast_start_span(),
            Expr::TryBlock(e) => attr_first_span(&e.attrs).unwrap_or(e.try_token.span),
            Expr::Tuple(e) => {
                attr_first_span(&e.attrs).unwrap_or_else(|| e.paren_token.span.open())
            }
            Expr::Unary(e) => e.fast_start_span(),
            Expr::Unsafe(e) => e.fast_start_span(),
            Expr::While(e) => e.fast_start_span(),
            Expr::Yield(e) => attr_first_span(&e.attrs).unwrap_or(e.yield_token.span),
            _ => self.span(),
        }
    }
}

impl FastStartSpan for Pat {
    fn fast_start_span(&self) -> proc_macro2::Span {
        match self {
            Pat::Ident(p) => attr_first_span(&p.attrs)
                .or_else(|| p.by_ref.as_ref().map(|r| r.span))
                .or_else(|| p.mutability.as_ref().map(|m| m.span))
                .unwrap_or_else(|| p.ident.span()),
            Pat::Wild(p) => attr_first_span(&p.attrs).unwrap_or(p.underscore_token.span),
            Pat::Tuple(p) => attr_first_span(&p.attrs).unwrap_or_else(|| p.paren_token.span.open()),
            Pat::TupleStruct(p) => attr_first_span(&p.attrs)
                .or_else(|| p.qself.as_ref().map(|q| q.lt_token.span))
                .unwrap_or_else(|| path_start_span(&p.path)),
            Pat::Struct(p) => attr_first_span(&p.attrs)
                .or_else(|| p.qself.as_ref().map(|q| q.lt_token.span))
                .unwrap_or_else(|| path_start_span(&p.path)),
            Pat::Reference(p) => attr_first_span(&p.attrs).unwrap_or(p.and_token.span),
            Pat::Path(p) => attr_first_span(&p.attrs)
                .or_else(|| p.qself.as_ref().map(|q| q.lt_token.span))
                .unwrap_or_else(|| path_start_span(&p.path)),
            _ => self.span(),
        }
    }
}

impl FastStartSpan for syn::PatType {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or_else(|| self.pat.fast_start_span())
    }
}

impl FastStartSpan for Type {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        match self {
            Type::Path(tp) => tp
                .qself
                .as_ref()
                .map(|q| q.lt_token.span)
                .unwrap_or_else(|| path_start_span(&tp.path)),
            Type::Reference(tr) => tr.and_token.span,
            _ => self.span(),
        }
    }
}

impl FastStartSpan for syn::Field {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or_else(|| match &self.vis {
            syn::Visibility::Public(p) => p.span,
            syn::Visibility::Restricted(r) => r.pub_token.span,
            syn::Visibility::Inherited => self
                .ident
                .as_ref()
                .map(|i| i.span())
                .unwrap_or_else(|| self.ty.fast_start_span()),
        })
    }
}

impl FastStartSpan for ItemFn {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or_else(|| match &self.vis {
            syn::Visibility::Public(p) => p.span,
            syn::Visibility::Restricted(r) => r.pub_token.span,
            syn::Visibility::Inherited => self
                .sig
                .constness
                .as_ref()
                .map(|t| t.span)
                .or_else(|| self.sig.asyncness.as_ref().map(|t| t.span))
                .or_else(|| self.sig.unsafety.as_ref().map(|t| t.span))
                .or_else(|| self.sig.abi.as_ref().map(|a| a.extern_token.span))
                .unwrap_or(self.sig.fn_token.span),
        })
    }
}

impl FastStartSpan for syn::ItemStruct {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or(match &self.vis {
            syn::Visibility::Public(p) => p.span,
            syn::Visibility::Restricted(r) => r.pub_token.span,
            syn::Visibility::Inherited => self.struct_token.span,
        })
    }
}

impl FastStartSpan for Box<Type> {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        (**self).fast_start_span()
    }
}

impl FastStartSpan for Box<Expr> {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        (**self).fast_start_span()
    }
}

impl FastStartSpan for Box<Pat> {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        (**self).fast_start_span()
    }
}

impl FastStartSpan for syn::ExprLit {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or_else(|| self.lit.span())
    }
}

impl FastStartSpan for syn::ExprPath {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs)
            .or_else(|| self.qself.as_ref().map(|q| q.lt_token.span))
            .unwrap_or_else(|| path_start_span(&self.path))
    }
}

impl FastStartSpan for syn::ExprRange {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs)
            .or_else(|| self.start.as_ref().map(|s| s.fast_start_span()))
            .unwrap_or_else(|| match &self.limits {
                syn::RangeLimits::HalfOpen(d) => d.spans[0],
                syn::RangeLimits::Closed(d) => d.spans[0],
            })
    }
}

impl FastStartSpan for syn::ExprTuple {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or_else(|| self.paren_token.span.open())
    }
}

impl FastStartSpan for syn::ExprClosure {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs)
            .or_else(|| self.lifetimes.as_ref().map(|l| l.for_token.span))
            .or_else(|| self.constness.as_ref().map(|c| c.span))
            .or_else(|| self.movability.as_ref().map(|m| m.span))
            .or_else(|| self.asyncness.as_ref().map(|a| a.span))
            .or_else(|| self.capture.as_ref().map(|c| c.span))
            .unwrap_or(self.or1_token.span)
    }
}

impl FastStartSpan for syn::FieldValue {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        attr_first_span(&self.attrs).unwrap_or_else(|| match &self.member {
            syn::Member::Named(id) => id.span(),
            syn::Member::Unnamed(idx) => idx.span,
        })
    }
}

impl FastStartSpan for Block {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        self.brace_token.span.open()
    }
}

impl FastStartSpan for syn::Stmt {
    #[inline]
    fn fast_start_span(&self) -> proc_macro2::Span {
        match self {
            Stmt::Local(l) => l.fast_start_span(),
            Stmt::Expr(e, _) => e.fast_start_span(),
            Stmt::Macro(m) => attr_first_span(&m.attrs).unwrap_or_else(|| m.mac.fast_start_span()),
            Stmt::Item(_) => self.span(),
        }
    }
}

// ===========================================================================
// Phase 7 (WARD-242..WARD-281) Precision Structural Helpers
// ===========================================================================

fn impl_drop_calls_zeroize(items: &[syn::ImplItem]) -> bool {
    use syn::visit::Visit;
    struct ZeroizeVisitor {
        found: bool,
    }
    impl<'ast> Visit<'ast> for ZeroizeVisitor {
        fn visit_ident(&mut self, id: &'ast syn::Ident) {
            let s = id.to_string().to_ascii_lowercase();
            if s.contains("zeroize") || s == "write_volatile" || s == "write_bytes" {
                self.found = true;
            }
        }
    }
    let mut v = ZeroizeVisitor { found: false };
    for ii in items {
        v.visit_impl_item(ii);
    }
    v.found
}

fn collect_zeroize_impl_structs(items: &[Item]) -> HashSet<String> {
    let mut out = HashSet::new();
    for item in items {
        if let Item::Impl(ii) = item {
            let ty_name = type_short_name(&ii.self_ty);
            if let Some((_, ref path, _)) = ii.trait_ {
                let tr = path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                if matches!(tr.as_str(), "Zeroize" | "ZeroizeOnDrop")
                    || (tr == "Drop" && impl_drop_calls_zeroize(&ii.items))
                {
                    out.insert(ty_name);
                }
            }
        }
    }
    out
}

fn is_explicit_secret_key_struct_name(name: &str) -> bool {
    let l = name.to_ascii_lowercase();
    if l.contains("public")
        || l.contains("pubkey")
        || l.contains("verifying")
        || l.ends_with("id")
        || l.ends_with("info")
        || l.ends_with("meta")
        || l.ends_with("config")
        || l.ends_with("store")
        || l.ends_with("manager")
        || l.ends_with("loader")
        || l.ends_with("error")
        || l.ends_with("ref")
        || l.ends_with("builder")
        || l.ends_with("handle")
        || l.ends_with("spec")
        || l.ends_with("type")
        || l.ends_with("format")
        || l.ends_with("usage")
        || l.ends_with("version")
        || l.ends_with("alg")
        || l.ends_with("algorithm")
    {
        return false;
    }
    matches!(
        l.as_str(),
        "privatekey"
            | "secretkey"
            | "signingkey"
            | "masterkey"
            | "walletseed"
            | "seedphrase"
            | "mnemonic"
            | "keypair"
            | "sessionkey"
            | "encryptionkey"
            | "hmackey"
            | "keymaterial"
            | "hsmkey"
            | "validatorkey"
            | "rootkey"
    ) || l.ends_with("privatekey")
        || l.ends_with("secretkey")
        || l.ends_with("signingkey")
        || l.ends_with("masterkey")
        || l.ends_with("walletseed")
        || l.ends_with("seedphrase")
        || l.ends_with("mnemonic")
        || l.ends_with("keymaterial")
        || l.ends_with("encryptionkey")
        || l.ends_with("sessionkey")
        || l.ends_with("hmackey")
}

fn is_non_financial_float_context(file_lower: &str, item_name: &str) -> bool {
    let n = item_name.to_ascii_lowercase();
    for s in [file_lower, n.as_str()] {
        if s.contains("bench")
            || s.contains("graphics")
            || s.contains("shader")
            || s.contains("render")
            || s.contains("tensor")
            || s.contains("matrix")
            || s.contains("plot")
            || s.contains("chart")
            || s.contains("histogram")
            || s.contains("metric")
            || s.contains("prometheus")
            || s.contains("telemetry")
            || s.contains("audio")
            || s.contains("physics")
            || s.contains("geometry")
            || s.contains("canvas")
            || s.contains("pixel")
            || s.contains("color")
            || s.contains("font")
            || s.contains("neural")
            || s.contains("embedding")
            || s.contains("kmeans")
            || s.contains("softmax")
            || s.contains("format_display")
        {
            return true;
        }
    }
    false
}

fn is_float_type_str(ty: &str) -> bool {
    matches!(
        ty.trim(),
        "f32" | "f64" | "Option<f32>" | "Option<f64>" | "&f32" | "&f64" | "&mut f32" | "&mut f64"
    )
}

fn is_integer_type_str(ty: &str) -> bool {
    matches!(
        ty.trim(),
        "u8" | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
            | "U256"
            | "U128"
            | "&mut u64"
            | "&mut u128"
            | "&mut i64"
    )
}

fn is_unambiguous_money_ident(name: &str) -> bool {
    let l = name.to_ascii_lowercase();
    matches!(
        l.as_str(),
        "amount_usd"
            | "price_usd"
            | "price_cents"
            | "amount_cents"
            | "balance_usd"
            | "account_balance"
            | "wallet_balance"
            | "ledger_balance"
            | "escrow_balance"
            | "fee_amount"
            | "fee_usd"
            | "total_price"
            | "unit_price"
            | "subtotal_usd"
            | "tax_amount"
            | "payment_amount"
            | "transfer_amount"
            | "settlement_amount"
            | "invoice_total"
            | "payout_amount"
            | "principal_usd"
            | "deposit_amount"
            | "withdrawal_amount"
    )
}

fn is_contextual_money_ident(name: &str) -> bool {
    let l = name.to_ascii_lowercase();
    if l.contains("balance_factor")
        || l.contains("load_balance")
        || l.contains("white_balance")
        || l.contains("color_balance")
        || l.contains("tree_balance")
    {
        return false;
    }
    matches!(
        l.as_str(),
        "balance"
            | "price"
            | "fee"
            | "amount"
            | "subtotal"
            | "total"
            | "tax"
            | "payout"
            | "principal"
            | "interest"
            | "commission"
    ) || is_unambiguous_money_ident(&l)
}

fn is_financial_fn_name(fn_lower: &str) -> bool {
    fn_lower.contains("pay")
        || fn_lower.contains("transfer")
        || fn_lower.contains("withdraw")
        || fn_lower.contains("deposit")
        || fn_lower.contains("charge")
        || fn_lower.contains("invoice")
        || fn_lower.contains("billing")
        || fn_lower.contains("checkout")
        || fn_lower.contains("ledger")
        || fn_lower.contains("wallet")
        || fn_lower.contains("escrow")
        || fn_lower.contains("settle")
        || fn_lower.contains("mint")
        || fn_lower.contains("burn")
        || fn_lower.contains("stake")
        || fn_lower.contains("swap")
        || fn_lower.contains("fee")
        || fn_lower.contains("price")
        || fn_lower.contains("balance")
        || fn_lower.contains("credit")
        || fn_lower.contains("debit")
        || fn_lower.contains("liquidat")
        || fn_lower.contains("money")
        || fn_lower.contains("currency")
        || fn_lower.contains("usd")
        || fn_lower.contains("cents")
        || fn_lower.contains("wei")
        || fn_lower.contains("lamport")
}

fn is_financial_arith_ident(name: &str) -> bool {
    let l = name.to_ascii_lowercase();
    if l.contains("balance_factor") || l.contains("load_balance") || l.contains("hash") {
        return false;
    }
    matches!(
        l.as_str(),
        "balance"
            | "account_balance"
            | "wallet_balance"
            | "vault_balance"
            | "ledger_balance"
            | "escrow_balance"
            | "amount"
            | "amount_usd"
            | "amount_cents"
            | "transfer_amount"
            | "deposit_amount"
            | "withdraw_amount"
            | "mint_amount"
            | "burn_amount"
            | "payout_amount"
            | "price"
            | "unit_price"
            | "total_price"
            | "shares"
            | "supply"
            | "total_supply"
            | "stake"
            | "staked_amount"
            | "reward"
            | "collateral"
            | "liquidity"
            | "fee"
            | "fee_amount"
            | "lamports"
            | "wei"
            | "satoshis"
            | "cents"
            | "allowance"
            | "principal"
    )
}

fn expr_is_float_expr(expr: &Expr, known_float_vars: &HashSet<String>) -> bool {
    match expr {
        Expr::Lit(ExprLit {
            lit: Lit::Float(_), ..
        }) => true,
        Expr::Cast(ec) => is_float_type_str(&type_to_compact_string(&ec.ty)),
        Expr::Paren(ep) => expr_is_float_expr(&ep.expr, known_float_vars),
        Expr::Binary(eb) => {
            expr_is_float_expr(&eb.left, known_float_vars)
                || expr_is_float_expr(&eb.right, known_float_vars)
        }
        Expr::Path(_) => expr_single_ident(expr)
            .map(|id| known_float_vars.contains(&id))
            .unwrap_or(false),
        _ => false,
    }
}

fn is_non_crypto_rng_init(expr: &Expr) -> bool {
    let s = compact_expr_snippet(expr).to_ascii_lowercase();
    is_non_crypto_rng_init_lower(&s)
}

fn is_non_crypto_rng_init_lower(s: &str) -> bool {
    s.contains("thread_rng(")
        || s.contains("rand::rng(")
        || s.contains("smallrng::")
        || s.contains("seed_from_u64(")
        || s.contains("fastrand::")
        || s.contains("pcg32::")
        || s.contains("pcg64::")
        || s.contains("xorshiftrng::")
        || s.contains("oorandom::")
}

fn is_non_crypto_rng_arg(expr: &Expr, rng_vars: &HashSet<String>) -> bool {
    if is_non_crypto_rng_init(expr) {
        return true;
    }
    collect_expr_idents(expr)
        .iter()
        .any(|v| rng_vars.contains(v))
}

fn is_keygen_secret_ident(name: &str) -> bool {
    let l = name.to_ascii_lowercase();
    l == "key"
        || l == "nonce"
        || l == "salt"
        || l == "iv"
        || l == "secret"
        || l == "token"
        || l.contains("aes_key")
        || l.contains("hmac_key")
        || l.contains("secret_key")
        || l.contains("private_key")
        || l.contains("signing_key")
        || l.contains("master_key")
        || l.contains("session_key")
        || l.contains("encryption_key")
        || l.contains("session_token")
        || l.contains("csrf_token")
        || l.contains("api_key")
        || l.contains("auth_token")
        || l.contains("aead_nonce")
        || l.contains("kdf_salt")
}

fn extract_nonzero_or_int_value(expr: &Expr) -> Option<u64> {
    if let Some(v) = expr_int_value(expr) {
        return Some(v);
    }
    match expr {
        Expr::Call(ec) => ec.args.first().and_then(extract_nonzero_or_int_value),
        Expr::MethodCall(emc) => extract_nonzero_or_int_value(&emc.receiver),
        Expr::Reference(er) => extract_nonzero_or_int_value(&er.expr),
        Expr::Paren(ep) => extract_nonzero_or_int_value(&ep.expr),
        _ => None,
    }
}

fn is_private_key_file_or_content(path_lower: &str, data_lower: &str) -> bool {
    for s in [path_lower, data_lower] {
        if s.contains("public_key")
            || s.contains("pubkey")
            || s.contains(".pub\"")
            || s.contains("cert.pem")
            || s.contains("ca.pem")
            || s.contains("fullchain")
            || s.contains("encrypted_pem")
            || s.contains("to_pkcs8_encrypted")
            || s.contains("encrypt(")
            || s.contains("seal(")
        {
            return false;
        }
    }
    let path_hit = path_lower.contains("private_key")
        || path_lower.contains("priv_key")
        || path_lower.contains("secret_key")
        || path_lower.contains("signing_key")
        || path_lower.contains("seed_phrase")
        || path_lower.contains("mnemonic")
        || path_lower.contains("wallet_seed")
        || path_lower.contains("id_rsa")
        || path_lower.contains("id_ed25519")
        || path_lower.contains("privkey")
        || path_lower.contains("private.pem")
        || path_lower.contains("key.pem")
        || path_lower.contains(".key\"");
    let data_hit = data_lower.contains("private_key")
        || data_lower.contains("priv_key")
        || data_lower.contains("secret_key")
        || data_lower.contains("signing_key")
        || data_lower.contains("seed_phrase")
        || data_lower.contains("mnemonic")
        || data_lower.contains("wallet_seed")
        || data_lower.contains("to_pkcs8_pem")
        || data_lower.contains("to_pkcs1_pem")
        || data_lower.contains("private_key_pem")
        || data_lower.contains("export_private_key");
    path_hit || data_hit
}

fn is_dangerous_wasi_host_path_expr(expr: &Expr) -> bool {
    if let Expr::Lit(ExprLit {
        lit: Lit::Str(ls), ..
    }) = peel_parens_refs(expr)
    {
        let p = ls.value();
        return matches!(
            p.as_str(),
            "/" | ".."
                | "."
                | "/etc"
                | "/root"
                | "/var"
                | "/home"
                | "/proc"
                | "/sys"
                | "/dev"
                | "/tmp"
                | "C:\\"
                | "C:/"
        ) || p.starts_with("../");
    }
    let s = compact_expr_snippet(expr).to_ascii_lowercase();
    s.contains("current_dir()") || s.contains("env::var(\"home\")") || s.contains("home_dir()")
}

fn is_interrupt_handler_fn(attrs: &[Attribute], sig: &syn::Signature) -> bool {
    if let Some(ref abi) = sig.abi {
        if let Some(ref name) = abi.name {
            if name.value().to_ascii_lowercase().contains("interrupt") {
                return true;
            }
        }
    }
    for attr in attrs {
        let seg = attr
            .path()
            .segments
            .last()
            .map(|s| s.ident.to_string().to_ascii_lowercase())
            .unwrap_or_default();
        if matches!(
            seg.as_str(),
            "interrupt" | "exception" | "irq" | "nmi" | "hard_fault" | "core_interrupt" | "external_interrupt"
        ) {
            return true;
        }
        if seg == "task" {
            if let Ok(list) = attr.meta.require_list() {
                if list.tokens.to_string().contains("binds") {
                    return true;
                }
            }
        }
    }
    false
}

fn has_debug_assertions_cfg_attr(attrs: &[Attribute]) -> bool {
    for attr in attrs {
        if attr.path().is_ident("cfg") {
            if let Ok(list) = attr.meta.require_list() {
                let s = list.tokens.to_string().replace(' ', "");
                if s == "debug_assertions" || (s.contains("debug_assertions") && !s.contains("not(debug_assertions)")) {
                    return true;
                }
            }
        }
    }
    false
}

fn extract_inline_asm_runtime_vars(tokens: &proc_macro2::TokenStream) -> Vec<String> {
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    let mut stack = vec![tokens.clone()];
    while let Some(stream) = stack.pop() {
        for tt in stream {
            match tt {
                proc_macro2::TokenTree::Group(g) => {
                    stack.push(g.stream());
                }
                proc_macro2::TokenTree::Ident(id) => {
                    let s = id.to_string();
                    let l = s.to_ascii_lowercase();
                    if matches!(
                        l.as_str(),
                        "in" | "out"
                            | "inout"
                            | "inlateout"
                            | "lateout"
                            | "const"
                            | "sym"
                            | "label"
                            | "options"
                            | "pure"
                            | "nomem"
                            | "readonly"
                            | "preserves_flags"
                            | "noreturn"
                            | "nostack"
                            | "att_syntax"
                            | "raw"
                            | "may_unwind"
                            | "reg"
                            | "reg_abcd"
                            | "reg_byte"
                            | "xmm_reg"
                            | "ymm_reg"
                            | "zmm_reg"
                            | "vreg"
                            | "vreg_low16"
                            | "kreg"
                            | "freg"
                            | "sreg"
                            | "dreg"
                            | "qreg"
                            | "preg"
                            | "tmm_reg"
                            | "eax"
                            | "ebx"
                            | "ecx"
                            | "edx"
                            | "rax"
                            | "rbx"
                            | "rcx"
                            | "rdx"
                            | "rdi"
                            | "rsi"
                            | "rsp"
                            | "rbp"
                            | "r8"
                            | "r9"
                            | "r10"
                            | "r11"
                            | "x0"
                            | "x1"
                            | "x2"
                            | "_"
                    ) {
                        continue;
                    }
                    if seen.insert(s.clone()) {
                        out.push(s);
                    }
                }
                _ => {}
            }
        }
    }
    out
}

fn is_ebpf_map_lookup_expr(expr: &Expr) -> bool {
    let s = compact_expr_snippet(expr).to_ascii_lowercase();
    is_ebpf_map_lookup_lower(&s)
}

fn is_ebpf_map_lookup_lower(s: &str) -> bool {
    s.contains(".get_ptr(")
        || s.contains(".get_ptr_mut(")
        || s.contains("bpf_map_lookup_elem(")
        || s.contains("ringbuf::reserve(")
}

fn extract_tonic_unbounded_service_name(expr: &Expr) -> Option<String> {
    let sl = compact_expr_snippet(expr).to_ascii_lowercase();
    extract_tonic_unbounded_service_name_lower(expr, &sl)
}

fn extract_tonic_unbounded_service_name_lower(expr: &Expr, sl: &str) -> Option<String> {
    if sl.contains("max_decoding_message_size(") {
        return None;
    }
    // Look for `*Server::new(...)` or `*Server::with_interceptor(...)` (Tonic generated gRPC services)
    let call_target = match peel_parens_refs(expr) {
        Expr::Call(ec) => Some(expr_path_string(&ec.func)),
        Expr::MethodCall(emc) => {
            if let Expr::Call(ec) = peel_parens_refs(&emc.receiver) {
                Some(expr_path_string(&ec.func))
            } else {
                None
            }
        }
        _ => None,
    }?;
    let parts: Vec<&str> = call_target.split("::").collect();
    if parts.len() >= 2 {
        let method = parts[parts.len() - 1];
        let ty = parts[parts.len() - 2];
        if matches!(method, "new" | "with_interceptor" | "from_arc")
            && ty.ends_with("Server")
            && ty.len() > "Server".len()
            && !ty.contains("Http")
            && !ty.contains("File")
        {
            return Some(ty.to_string());
        }
    }
    None
}

fn eval_const_u64_expr(expr: &Expr) -> Option<u64> {
    if let Some(v) = expr_int_value(expr) {
        return Some(v);
    }
    match peel_parens_refs(expr) {
        Expr::Binary(eb) => {
            let l = eval_const_u64_expr(&eb.left)?;
            let r = eval_const_u64_expr(&eb.right)?;
            match eb.op {
                BinOp::Mul(_) => l.checked_mul(r),
                BinOp::Add(_) => l.checked_add(r),
                BinOp::Sub(_) => l.checked_sub(r),
                BinOp::Div(_) if r != 0 => Some(l / r),
                _ => None,
            }
        }
        _ => None,
    }
}

fn expr_duration_secs(expr: &Expr) -> Option<u64> {
    let s = compact_expr_snippet(expr);
    if s.contains("Duration::MAX") {
        return Some(u64::MAX);
    }
    if let Expr::Call(ec) = peel_parens_refs(expr) {
        let p = expr_path_string(&ec.func);
        let short = p.rsplit("::").next().unwrap_or(&p);
        let val = ec.args.first().and_then(eval_const_u64_expr)?;
        return match short {
            "from_secs" => Some(val),
            "from_mins" => val.checked_mul(60),
            "from_hours" => val.checked_mul(3600),
            "from_days" => val.checked_mul(86_400),
            "from_weeks" => val.checked_mul(604_800),
            "from_millis" => Some(val / 1000),
            _ => None,
        };
    }
    None
}

fn is_atomic_lock_sync_context(method: &str, recv_lower: &str, fn_name: &str) -> bool {
    // Inspect the leaf atomic field/variable (e.g. `allocations` in `mutex[idx].allocations[g]`)
    // so an outer MutexGuard named `mutex` does not falsely turn telemetry counters into spinlocks.
    let leaf = recv_lower
        .rsplit('.')
        .next()
        .unwrap_or(recv_lower)
        .split('[')
        .next()
        .unwrap_or(recv_lower)
        .trim();
    // Strictly exclude harmless stats/metrics/counters/sequence IDs for zero FP on tokio/hyper/ripgrep/vector!
    if leaf.contains("counter")
        || leaf.contains("metric")
        || leaf.contains("stats")
        || leaf.contains("total")
        || leaf.contains("bytes")
        || leaf.contains("alloc")
        || leaf.contains("seq")
        || leaf.contains("next_id")
        || leaf.contains("hits")
        || leaf.contains("misses")
        || leaf.contains("epoch")
        || leaf.contains("gen")
    {
        return false;
    }
    let fn_l = fn_name.to_ascii_lowercase();
    if method == "fetch_sub" {
        return leaf.contains("ref_count")
            || leaf.contains("refcount")
            || leaf.contains("strong_count")
            || leaf.contains("rc_count");
    }
    let recv_is_explicit_lock = leaf.contains("spin")
        || leaf.contains("mutex")
        || leaf.contains("locked")
        || leaf.contains("lock_state")
        || leaf.contains("latch")
        || leaf.contains("is_locked")
        || leaf == "lock";
    if recv_is_explicit_lock {
        return true;
    }
    let fn_is_lock_op = fn_l == "lock"
        || fn_l == "unlock"
        || fn_l == "try_lock"
        || fn_l == "acquire"
        || fn_l == "release"
        || fn_l.contains("spin_lock")
        || fn_l.contains("spinlock")
        || fn_l.contains("mutex_lock")
        || fn_l.contains("mutex_unlock")
        || fn_l.contains("acquire_lock")
        || fn_l.contains("release_lock");
    let recv_is_state_or_flag = recv_lower.contains("state")
        || recv_lower.contains("flag")
        || recv_lower.contains("ready")
        || recv_lower.contains("held")
        || recv_lower.contains("acquired")
        || recv_lower.contains("owner")
        || recv_lower.contains("lock");
    fn_is_lock_op && recv_is_state_or_flag
}

fn extract_ref_or_ident(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Reference(er) => extract_ref_or_ident(&er.expr),
        Expr::Paren(ep) => extract_ref_or_ident(&ep.expr),
        Expr::Path(ep) if ep.path.segments.len() == 1 => {
            Some(ep.path.segments[0].ident.to_string())
        }
        _ => None,
    }
}

fn expr_is_ref_cast_to_raw_ptr(expr: &Expr) -> bool {
    match expr {
        Expr::Cast(ec) => {
            let ty_s = type_to_compact_string(&ec.ty);
            if ty_s.contains("*mut") || ty_s.contains("*const") {
                return matches!(peel_parens_refs(&ec.expr), Expr::Reference(_))
                    || matches!(&*ec.expr, Expr::Reference(_))
                    || expr_is_ref_cast_to_raw_ptr(&ec.expr);
            }
            false
        }
        Expr::Paren(ep) => expr_is_ref_cast_to_raw_ptr(&ep.expr),
        _ => false,
    }
}

fn extract_ptr_buffer_origin(expr: &Expr, origins: &HashMap<String, String>) -> Option<String> {
    match expr {
        Expr::Paren(ep) => extract_ptr_buffer_origin(&ep.expr, origins),
        Expr::Cast(ec) => extract_ptr_buffer_origin(&ec.expr, origins),
        Expr::Reference(er) => extract_ptr_buffer_origin(&er.expr, origins),
        Expr::Unsafe(eu) => {
            if let Some(Stmt::Expr(inner, None)) = eu.block.stmts.last() {
                extract_ptr_buffer_origin(inner, origins)
            } else {
                None
            }
        }
        Expr::Block(eb) => {
            if let Some(Stmt::Expr(inner, None)) = eb.block.stmts.last() {
                extract_ptr_buffer_origin(inner, origins)
            } else {
                None
            }
        }
        Expr::Path(ep) if ep.path.segments.len() == 1 => {
            let id = ep.path.segments[0].ident.to_string();
            Some(origins.get(&id).cloned().unwrap_or(id))
        }
        Expr::MethodCall(emc) => {
            let m = emc.method.to_string();
            if matches!(
                m.as_str(),
                "as_ptr"
                    | "as_mut_ptr"
                    | "add"
                    | "sub"
                    | "offset"
                    | "byte_add"
                    | "byte_sub"
                    | "byte_offset"
                    | "wrapping_add"
                    | "wrapping_sub"
                    | "wrapping_offset"
                    | "cast"
                    | "cast_mut"
                    | "cast_const"
            ) {
                extract_ptr_buffer_origin(&emc.receiver, origins)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn extract_const_ptr_offset(expr: &Expr) -> Option<u64> {
    match expr {
        Expr::Paren(ep) => extract_const_ptr_offset(&ep.expr),
        Expr::Cast(ec) => extract_const_ptr_offset(&ec.expr),
        Expr::MethodCall(emc) => {
            let m = emc.method.to_string();
            if matches!(m.as_str(), "add" | "offset" | "byte_add" | "wrapping_add") {
                let cur_off = emc.args.first().and_then(eval_const_u64_expr)?;
                let base_off = extract_const_ptr_offset(&emc.receiver).unwrap_or(0);
                base_off.checked_add(cur_off)
            } else if matches!(m.as_str(), "as_ptr" | "as_mut_ptr" | "cast" | "cast_mut" | "cast_const") {
                Some(0)
            } else {
                None
            }
        }
        Expr::Path(_) => Some(0),
        _ => None,
    }
}

fn copy_nonoverlapping_proven_disjoint(src: &Expr, dst: &Expr, count: &Expr) -> bool {
    if let (Some(so), Some(doff), Some(cnt)) = (
        extract_const_ptr_offset(src),
        extract_const_ptr_offset(dst),
        eval_const_u64_expr(count),
    ) {
        let diff = so.abs_diff(doff);
        return diff >= cnt;
    }
    false
}

fn expr_returns_any_lock_guard(expr: &Expr) -> bool {
    let s = compact_expr_snippet(expr).to_ascii_lowercase();
    expr_returns_any_lock_guard_lower(&s)
}

fn expr_returns_any_lock_guard_lower(s: &str) -> bool {
    s.contains(".lock()")
        || s.contains(".try_lock()")
        || s.contains(".lock_owned()")
        || s.contains(".write()")
        || s.contains(".try_write()")
        || s.contains(".read()")
        || s.contains(".try_read()")
}

fn expr_returns_refcell_guard(expr: &Expr) -> bool {
    // Only bind a live `Ref`/`RefMut` guard when the outermost expression (peeling only
    // transparent parens, `?`, `.unwrap()` / `.expect(...)` / `.map_err(...)`) is a direct
    // 0-argument, non-turbofish `.borrow_mut()` / `.try_borrow_mut()` / `.borrow()` / `.try_borrow()`
    // call. Scoped inner blocks (`let x = { let g = cell.borrow(); ... };`) and chained projections
    // (`let v = cell.borrow().clone();`) drop the temporary `Ref`/`RefMut` before `.await`.
    let mut cur = expr;
    loop {
        match cur {
            Expr::Paren(ep) => cur = &ep.expr,
            Expr::Reference(er) => cur = &er.expr,
            Expr::Try(et) => cur = &et.expr,
            Expr::MethodCall(emc) => {
                let m = emc.method.to_string();
                if matches!(m.as_str(), "unwrap" | "expect" | "map_err") {
                    cur = &emc.receiver;
                    continue;
                }
                if !emc.args.is_empty() || emc.turbofish.is_some() {
                    return false;
                }
                if matches!(m.as_str(), "borrow_mut" | "try_borrow_mut") {
                    return true;
                }
                if matches!(m.as_str(), "borrow" | "try_borrow") {
                    let recv_l = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
                    return recv_l.contains("cell")
                        || recv_l.contains("refcell")
                        || recv_l.contains("tls")
                        || recv_l.contains("local")
                        || recv_l.contains("state");
                }
                return false;
            }
            _ => return false,
        }
    }
}

fn extract_nonzero_guarded_vars(cond: &Expr) -> (Vec<String>, Vec<String>) {
    let mut then_vars = Vec::new();
    let mut cont_vars = Vec::new();
    if let Expr::Binary(eb) = peel_parens_refs(cond) {
        if expr_int_value(&eb.right) == Some(0) {
            let lhs_ids = collect_expr_idents(&eb.left);
            match eb.op {
                BinOp::Ne(_) | BinOp::Gt(_) => then_vars.extend(lhs_ids),
                BinOp::Eq(_) | BinOp::Le(_) => cont_vars.extend(lhs_ids),
                _ => {}
            }
        }
    }
    (then_vars, cont_vars)
}

fn extract_full_str_or_snippet(expr: &Expr) -> String {
    if let Expr::Lit(ExprLit {
        lit: Lit::Str(ls), ..
    }) = peel_parens_refs(expr)
    {
        return ls.value();
    }
    compact_expr_snippet(expr)
}

fn expr_contains_wildcard_str_lit(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(ExprLit {
            lit: Lit::Str(ls), ..
        }) => ls.value() == "*",
        Expr::Reference(er) => expr_contains_wildcard_str_lit(&er.expr),
        Expr::Paren(ep) => expr_contains_wildcard_str_lit(&ep.expr),
        Expr::Array(ea) => ea.elems.iter().any(expr_contains_wildcard_str_lit),
        Expr::Tuple(et) => et.elems.iter().any(expr_contains_wildcard_str_lit),
        Expr::Call(ec) => ec.args.iter().any(expr_contains_wildcard_str_lit),
        Expr::MethodCall(emc) => {
            expr_contains_wildcard_str_lit(&emc.receiver)
                || emc.args.iter().any(expr_contains_wildcard_str_lit)
        }
        Expr::Macro(em) => em.mac.tokens.to_string().contains("\"*\""),
        _ => false,
    }
}

fn is_model_weight_url_or_filename(s_lower: &str) -> bool {
    s_lower.contains(".gguf")
        || s_lower.contains(".safetensors")
        || s_lower.contains(".onnx")
        || s_lower.contains(".ckpt")
        || s_lower.contains(".pth")
        || s_lower.contains(".mlmodel")
        || s_lower.contains(".tflite")
        || (s_lower.contains("huggingface.co") && s_lower.contains("/resolve/"))
}

fn is_unscoped_agent_memory_type(ty_str: &str, init_str: &str) -> bool {
    let tl = ty_str.to_ascii_lowercase();
    let il = init_str.to_ascii_lowercase();
    // Map-keyed memory stores (HashMap<TenantId, SimpleMemory> / DashMap<SessionId, ...>) are properly scoped!
    if tl.contains("hashmap<")
        || tl.contains("btreemap<")
        || tl.contains("dashmap<")
        || il.contains("hashmap::new")
        || il.contains("btreemap::new")
        || il.contains("dashmap::new")
    {
        return false;
    }
    for s in [tl.as_str(), il.as_str()] {
        if s.contains("simplememory")
            || s.contains("windowbuffermemory")
            || s.contains("conversationbuffermemory")
            || s.contains("conversationmemory")
            || s.contains("conversationsummarymemory")
            || s.contains("agentmemory")
            || s.contains("chathistory")
            || s.contains("chatmemory")
            || s.contains("messagehistory")
        {
            return true;
        }
    }
    false
}

/// Peels transparent parens and single-tail `{ ...; tail }` blocks to reveal a destructured tuple value.
fn peel_block_tail_expr(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Paren(ep) => peel_block_tail_expr(&ep.expr),
        Expr::Block(eb) => match eb.block.stmts.last() {
            Some(Stmt::Expr(tail, None)) => peel_block_tail_expr(tail),
            _ => None,
        },
        other => Some(other),
    }
}

/// Extracts `cap_var` from `Vec::with_capacity(cap_var)` / `Vec::<T>::with_capacity(cap_var)`.
fn extract_vec_with_capacity_var(expr: &Expr) -> Option<String> {
    let Expr::Call(ec) = peel_parens_refs(expr) else {
        return None;
    };
    let callee = expr_path_string(&ec.func);
    if matches!(callee.as_str(), "Vec::with_capacity" | "std::vec::Vec::with_capacity")
        && ec.args.len() == 1
    {
        return expr_single_ident(&ec.args[0]);
    }
    None
}

/// Collects variable bindings extracted from explicitly named non-secret struct fields
/// (`let Res { credentials: _, trusted_publishing_error } = ...`) so sibling metadata/error fields
/// are isolated from unrelated secret fields in the same struct, while keeping renamed secret
/// fields (`let Res { password: err, .. }`) tainted.
fn collect_non_secret_struct_field_bindings(pat: &Pat) -> HashSet<String> {
    let mut out = HashSet::new();
    let inner = match pat {
        Pat::Type(pt) => pt.pat.as_ref(),
        Pat::Reference(pr) => pr.pat.as_ref(),
        other => other,
    };
    if let Pat::Struct(ps) = inner {
        for fp in &ps.fields {
            let fname = member_to_string(&fp.member);
            if is_non_secret_binding_name(&fname) && !is_secret_var_name(&fname) {
                for v in collect_pat_idents(&fp.pat) {
                    if !is_secret_var_name(&v) {
                        out.insert(v);
                    }
                }
            }
        }
    }
    out
}

/// Returns true for binding names that represent non-secret metadata, identifiers or errors
/// (used during multi-field struct/tuple destructuring so sibling fields do not inherit `secret: true`).
fn is_non_secret_binding_name(name: &str) -> bool {
    let l = name.to_ascii_lowercase();
    l == "id"
        || l == "err"
        || l == "error"
        || l == "email"
        || l == "role"
        || l == "status"
        || l == "kind"
        || l == "url"
        || l == "path"
        || l.ends_with("_id")
        || l.ends_with("_email")
        || l.ends_with("_error")
        || l.ends_with("_err")
        || l.ends_with("_url")
        || l.ends_with("_path")
        || l.ends_with("_count")
        || l.ends_with("_len")
        || l.ends_with("_idx")
}

/// Returns true when a local `signature`/`signatures` binding is initialized from a compiler/CLI/parser
/// AST signature expression (e.g. `CallableSignature`, `parse_signature`, `Signature::build`), not crypto bytes.
fn expr_is_non_crypto_signature_expr(expr: &Expr) -> bool {
    let s = compact_expr_snippet(expr).to_ascii_lowercase();
    s.contains("parse_signature")
        || s.contains("signature::build")
        || s.contains("signature::new")
        || s.contains("callable")
        || s.contains("overloads")
        || s.contains("syntaxshape")
        || s.contains("positionalarg")
        || s.contains("type_mapping")
}

/// For `http::Request::Builder` mutations `builder.header(k, v)` or `builder.body(b)` where the receiver
/// is a local `builder`, returns ONLY the receiver identifiers so attaching headers/body does not invent
/// SSRF taint on a request whose `.uri(...)` was already fixed to a trusted endpoint.
fn extract_http_builder_header_or_body_receiver(expr: &Expr) -> Option<Vec<String>> {
    let inner = match expr {
        Expr::Try(et) => &*et.expr,
        Expr::MethodCall(emc) if matches!(emc.method.to_string().as_str(), "unwrap" | "expect") => {
            &*emc.receiver
        }
        other => other,
    };
    let Expr::MethodCall(emc) = peel_parens_refs(inner) else {
        return None;
    };
    let m = emc.method.to_string();
    if !matches!(m.as_str(), "header" | "headers" | "body") {
        return None;
    }
    let recv_l = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
    if recv_l == "builder"
        || recv_l.ends_with("_builder")
        || recv_l.contains("request::builder")
        || recv_l.contains("response::builder")
    {
        return Some(collect_expr_idents(&emc.receiver));
    }
    None
}

/// Extracts float variable names checked by `x.is_nan()` (e.g. `if lhs.is_nan() { return ...; }`).
fn extract_is_nan_vars(cond: &Expr) -> Vec<String> {
    let mut out = Vec::new();
    fn walk(e: &Expr, out: &mut Vec<String>) {
        match e {
            Expr::Paren(ep) => walk(&ep.expr, out),
            Expr::Binary(eb) if matches!(eb.op, BinOp::Or(_)) => {
                walk(&eb.left, out);
                walk(&eb.right, out);
            }
            Expr::MethodCall(emc) if emc.method == "is_nan" && emc.args.is_empty() => {
                if let Some(id) = expr_single_ident(&emc.receiver) {
                    out.push(id);
                }
            }
            _ => {}
        }
    }
    walk(cond, &mut out);
    out
}

/// Returns true for mathematically infallible fixed-length slice-to-array conversions
/// (`(&mut buf[off..off + 2]).try_into()` or `(&buf[off..off + 3]).try_into()`).
fn expr_is_infallible_fixed_slice_try_into(expr: &Expr) -> bool {
    let Expr::MethodCall(mc) = peel_parens_refs(expr) else {
        return false;
    };
    if mc.method != "try_into" || !mc.args.is_empty() {
        return false;
    }
    let Expr::Index(ei) = peel_parens_refs(&mc.receiver) else {
        return false;
    };
    let Expr::Range(er) = peel_parens_refs(&ei.index) else {
        return false;
    };
    let (Some(start), Some(end)) = (er.start.as_deref(), er.end.as_deref()) else {
        return false;
    };
    // Match `base..base + K` or `0..K` where `K` is an integer literal
    if let Expr::Binary(eb) = peel_parens_refs(end) {
        if matches!(eb.op, BinOp::Add(_))
            && expr_int_value(&eb.right).is_some()
            && compact_expr_snippet(start) == compact_expr_snippet(&eb.left)
        {
            return true;
        }
    }
    expr_int_value(start).is_some() && expr_int_value(end).is_some()
}

/// Returns true for `lhs.partial_cmp(&(rhs as f64))` inside `extern "C"` when `lhs` is dominated by
/// `if lhs.is_nan() { return ...; }` and `rhs` is cast from a non-NaN numeric expression (`as f64`/`as f32`).
fn expr_is_nan_guarded_partial_cmp(expr: &Expr, nan_guarded: &HashSet<String>) -> bool {
    let Expr::MethodCall(mc) = peel_parens_refs(expr) else {
        return false;
    };
    if mc.method != "partial_cmp" || mc.args.len() != 1 {
        return false;
    }
    let lhs_safe = expr_single_ident(&mc.receiver).is_some_and(|id| nan_guarded.contains(&id));
    if !lhs_safe {
        return false;
    }
    let rhs = peel_parens_refs(&mc.args[0]);
    let rhs_safe = matches!(rhs, Expr::Cast(ec) if matches!(type_to_compact_string(&ec.ty).as_str(), "f64" | "f32"))
        || expr_single_ident(rhs).is_some_and(|id| nan_guarded.contains(&id));
    rhs_safe
}

/// Distinguishes genuine HTTP client receivers (`client`, `self.client`, `http_client`, `self.client()`,
/// `self.pool.load().client`, `reqwest::Client`) from data-structure fields whose name merely starts
/// with `client_` (e.g. `self.client_session_token_hash.get(client_id)`).
fn recv_looks_like_http_client(expr: &Expr) -> bool {
    let mut cur = peel_parens_refs(expr);
    loop {
        match cur {
            Expr::Field(ef) => {
                let fname = member_to_string(&ef.member).to_ascii_lowercase();
                return fname == "client"
                    || fname.ends_with("_client")
                    || fname == "http"
                    || fname == "reqwest"
                    || fname == "agent";
            }
            Expr::MethodCall(emc) => {
                let m = emc.method.to_string().to_ascii_lowercase();
                if m == "client"
                    || m.ends_with("_client")
                    || m == "http"
                    || m == "http_client"
                {
                    return true;
                }
                if matches!(m.as_str(), "clone" | "load" | "as_ref" | "borrow" | "deref") {
                    cur = peel_parens_refs(&emc.receiver);
                    continue;
                }
                return false;
            }
            Expr::Path(ep) => {
                let seg = ep
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string().to_ascii_lowercase())
                    .unwrap_or_default();
                return seg == "client"
                    || seg.ends_with("_client")
                    || seg == "httpclient"
                    || seg == "http"
                    || seg == "reqwest"
                    || seg == "ureq"
                    || seg == "awc"
                    || seg == "agent";
            }
            Expr::Call(ec) => {
                let p = expr_path_string(&ec.func).to_ascii_lowercase();
                return p.contains("reqwest::client")
                    || p.contains("ureq::agent")
                    || p.contains("awc::client")
                    || p.contains("hyper::client");
            }
            _ => return false,
        }
    }
}

/// Returns true for empty container constructors (`Vec::with_capacity(...)`, `String::with_capacity(...)`,
/// `Vec::new()`, `String::new()`, `BytesMut::with_capacity(...)`).
fn expr_is_empty_container_constructor(expr: &Expr) -> bool {
    let Expr::Call(ec) = peel_parens_refs(expr) else {
        return false;
    };
    let p = expr_path_string(&ec.func);
    matches!(
        p.as_str(),
        "Vec::with_capacity"
            | "std::vec::Vec::with_capacity"
            | "Vec::new"
            | "std::vec::Vec::new"
            | "String::with_capacity"
            | "std::string::String::with_capacity"
            | "String::new"
            | "std::string::String::new"
            | "BytesMut::with_capacity"
            | "bytes::BytesMut::with_capacity"
            | "VecDeque::with_capacity"
    )
}

/// Returns true for iterator length-sum expressions over existing in-memory slices
/// (e.g. `headers.iter().map(|h| h.name.len() + h.value.len()).sum()`).
fn expr_is_len_sum_iter(expr: &Expr) -> bool {
    let Expr::MethodCall(sum_mc) = peel_parens_refs(expr) else {
        return false;
    };
    if sum_mc.method != "sum" || !sum_mc.args.is_empty() {
        return false;
    }
    let Expr::MethodCall(map_mc) = peel_parens_refs(&sum_mc.receiver) else {
        return false;
    };
    if map_mc.method != "map" || map_mc.args.len() != 1 {
        return false;
    }
    if let Expr::Closure(cl) = peel_parens_refs(&map_mc.args[0]) {
        return expr_is_existing_collection_len(&cl.body);
    }
    false
}

/// Extracts variables proved to hold strictly ASCII bytes (`< 0x80`, guaranteed valid UTF-8)
/// via `(0x20..=0x7E).contains(&v)`, `(b'A'..=b'Z').contains(&v)`, `v < 0x80`, `v <= 0x7f` or `v.is_ascii()`.
fn extract_ascii_range_guard_vars(cond: &Expr) -> Vec<String> {
    let mut out = Vec::new();
    match peel_parens_refs(cond) {
        Expr::MethodCall(emc)
            if emc.args.is_empty()
                && matches!(
                    emc.method.to_string().as_str(),
                    "is_ascii"
                        | "is_ascii_alphabetic"
                        | "is_ascii_uppercase"
                        | "is_ascii_lowercase"
                        | "is_ascii_alphanumeric"
                        | "is_ascii_digit"
                        | "is_ascii_hexdigit"
                        | "is_ascii_octdigit"
                        | "is_ascii_punctuation"
                        | "is_ascii_graphic"
                        | "is_ascii_whitespace"
                        | "is_ascii_control"
                ) =>
        {
            if let Some(id) = expr_single_ident(&emc.receiver) {
                out.push(id);
            }
        }
        Expr::MethodCall(emc) if emc.method == "contains" && emc.args.len() == 1 => {
            if let Expr::Range(er) = peel_parens_refs(&emc.receiver) {
                let end_val = er.end.as_deref().and_then(expr_int_value);
                let is_ascii = match (er.limits, end_val) {
                    (syn::RangeLimits::Closed(_), Some(hi)) => hi <= 0x7F,
                    (syn::RangeLimits::HalfOpen(_), Some(hi)) => hi <= 0x80,
                    _ => false,
                };
                if is_ascii {
                    if let Some(id) = expr_single_ident(&emc.args[0]) {
                        out.push(id);
                    }
                }
            }
        }
        Expr::Binary(eb) if matches!(eb.op, BinOp::And(_)) => {
            out.extend(extract_ascii_range_guard_vars(&eb.left));
            out.extend(extract_ascii_range_guard_vars(&eb.right));
        }
        Expr::Binary(eb) => {
            if let Some(id) = expr_single_ident(&eb.left) {
                if let Some(rhs_val) = expr_int_value(&eb.right) {
                    if (matches!(eb.op, BinOp::Lt(_)) && rhs_val <= 0x80)
                        || (matches!(eb.op, BinOp::Le(_)) && rhs_val <= 0x7F)
                    {
                        out.push(id);
                    }
                }
            }
        }
        _ => {}
    }
    out
}

/// Extracts positional argument identifier slots (`[receiver?, arg0, arg1, ...]`) for the
/// primary function or method call producing an expression's value, matching `resolve_primary_callee`.
fn extract_primary_callee_arg_slots(expr: &Expr) -> Option<Vec<Vec<String>>> {
    let mut cur = expr;
    loop {
        match cur {
            Expr::Try(et) => cur = &et.expr,
            Expr::Await(ea) => cur = &ea.base,
            Expr::Reference(er) => cur = &er.expr,
            Expr::Paren(ep) => cur = &ep.expr,
            Expr::Call(ec) => {
                let p = expr_path_string(&ec.func);
                if matches!(
                    p.as_str(),
                    "Ok" | "Some" | "Box::new" | "Arc::new" | "Mutex::new" | "RwLock::new"
                ) && ec.args.len() == 1
                {
                    if let Some(inner) = extract_primary_callee_arg_slots(&ec.args[0]) {
                        return Some(inner);
                    }
                }
                if p.is_empty() {
                    return None;
                }
                return Some(ec.args.iter().map(collect_expr_idents).collect());
            }
            Expr::MethodCall(emc) => {
                let m = emc.method.to_string();
                if is_transparent_combinator(&m, &emc.args) {
                    if let Some(inner) = extract_primary_callee_arg_slots(&emc.receiver) {
                        return Some(inner);
                    }
                }
                let mut slots = Vec::with_capacity(1 + emc.args.len());
                slots.push(collect_expr_idents(&emc.receiver));
                slots.extend(emc.args.iter().map(collect_expr_idents));
                return Some(slots);
            }
            _ => return None,
        }
    }
}

/// Fast two-tier delimiter nesting guard preventing `syn::parse_file` / `proc_macro2` recursive
/// stack overflow on adversarial 1,000+ deep nested Rust source files while adding <0.1% overhead
/// to normal files.
fn exceeds_max_delimiter_depth(src: &str, max_depth: usize) -> Option<usize> {
    let bytes = src.as_bytes();
    if bytes.len() <= max_depth {
        return None;
    }
    // Tier 1: branch-light raw byte pre-check (returns `None` immediately for 99.99% of Rust files).
    let mut raw_depth = 0usize;
    let mut raw_max = 0usize;
    for &b in bytes {
        match b {
            b'(' | b'{' | b'[' => {
                raw_depth += 1;
                if raw_depth > raw_max {
                    raw_max = raw_depth;
                }
            }
            b')' | b'}' | b']' => {
                raw_depth = raw_depth.saturating_sub(1);
            }
            _ => {}
        }
    }
    if raw_max <= max_depth {
        return None;
    }

    // Tier 2: Rust-aware lexical scan skipping line/nested-block comments, raw strings,
    // regular strings and char literals so unmatched delimiters inside string literals never
    // trigger false skips.
    let mut depth = 0usize;
    let mut max_seen = 0usize;
    let mut i = 0usize;
    let n = bytes.len();
    while i < n {
        let b = bytes[i];
        // Line comment `// ...`
        if b == b'/' && i + 1 < n && bytes[i + 1] == b'/' {
            i += 2;
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Nested block comment `/* ... */`
        if b == b'/' && i + 1 < n && bytes[i + 1] == b'*' {
            i += 2;
            let mut comment_depth = 1usize;
            while i + 1 < n && comment_depth > 0 {
                if bytes[i] == b'/' && bytes[i + 1] == b'*' {
                    comment_depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    comment_depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // Raw string literal: `r"..."`, `r#"..."#`, `br#"..."#`, `cr#"..."#`
        if b == b'r'
            && (i == 0
                || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_')
                || (matches!(bytes[i - 1], b'b' | b'c')
                    && (i == 1
                        || !(bytes[i - 2].is_ascii_alphanumeric() || bytes[i - 2] == b'_'))))
        {
            let mut j = i + 1;
            let mut hashes = 0usize;
            while j < n && bytes[j] == b'#' {
                hashes += 1;
                j += 1;
            }
            if j < n && bytes[j] == b'"' {
                j += 1;
                while j < n {
                    if bytes[j] == b'"' {
                        let mut k = j + 1;
                        let mut matched = 0usize;
                        while matched < hashes && k < n && bytes[k] == b'#' {
                            matched += 1;
                            k += 1;
                        }
                        if matched == hashes {
                            j = k;
                            break;
                        }
                    }
                    j += 1;
                }
                i = j;
                continue;
            }
        }
        // Regular string literal `"..."`
        if b == b'"' {
            i += 1;
            while i < n {
                if bytes[i] == b'\\' {
                    i = (i + 2).min(n);
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // Character literal `'x'` or `'\x'` (distinguishing lifetimes like `'a`)
        if b == b'\'' {
            if i + 2 < n && bytes[i + 1] == b'\\' {
                if let Some(rel_end) = bytes[i + 2..n.min(i + 12)].iter().position(|&c| c == b'\'') {
                    i = i + 2 + rel_end + 1;
                    continue;
                }
            } else if i + 2 < n && bytes[i + 2] == b'\'' {
                i += 3;
                continue;
            }
        }
        match b {
            b'(' | b'{' | b'[' => {
                depth += 1;
                if depth > max_seen {
                    max_seen = depth;
                    if max_seen > max_depth {
                        return Some(max_seen);
                    }
                }
            }
            b')' | b'}' | b']' => {
                depth = depth.saturating_sub(1);
            }
            _ => {}
        }
        i += 1;
    }
    if max_seen > max_depth {
        Some(max_seen)
    } else {
        None
    }
}

// === Phase 8 (WARD-282..WARD-320) Precision Structural Helpers ===

fn safe_ascii_prefix(s: &str, max_chars: usize) -> String {
    s.chars().take(max_chars).collect()
}

fn is_credential_capable_method(method: &str) -> bool {
    matches!(
        method,
        "env"
            | "bearer_auth"
            | "basic_auth"
            | "header"
            | "append_header"
            | "insert_header"
            | "api_key"
            | "with_api_key"
            | "token"
            | "auth_token"
            | "secret"
            | "set_api_key"
    )
}

fn is_credential_capable_callee(callee: &str) -> bool {
    callee.contains("api_key")
        || callee.contains("from_static")
        || callee.contains("HeaderValue")
        || callee.contains("set_var")
        || callee.contains("Client::new")
        || callee.contains("from_secret")
        || callee.contains("Token")
}

fn detect_agent_platform_key_literal(val: &str) -> Option<&'static str> {
    let trimmed = val.trim();
    let tb = trimmed.as_bytes();
    if tb.len() < 20
        || !matches!(tb[0], b's' | b'x' | b'v' | b'g' | b'f' | b'k')
        || tb.iter().any(u8::is_ascii_whitespace)
    {
        return None;
    }
    let lower = trimmed.to_ascii_lowercase();
    if lower.contains("example")
        || lower.contains("dummy")
        || lower.contains("test")
        || lower.contains("fake")
        || lower.contains("mock")
        || lower.contains("placeholder")
        || lower.contains("changeme")
        || lower.contains("your_")
        || lower.contains("replace_me")
        || lower.contains("redacted")
        || lower.contains("not_a_real")
    {
        return None;
    }
    const AGENT_PREFIXES: &[(&str, &str)] = &[
        ("sk-ant-", "Anthropic Claude API Key"),
        ("sk-proj-", "OpenAI Project API Key"),
        ("sk-svcacct-", "OpenAI Service Account Key"),
        ("sk-or-v1-", "OpenRouter LLM Gateway Key"),
        ("sk-or-prov-", "OpenRouter Provisioning Key"),
        ("xai-", "xAI Grok API Key"),
        ("vck_", "Vercel AI Cloud Key"),
        ("gsk_", "Groq LPU Inference Key"),
        ("fw_", "Fireworks AI API Key"),
        ("klr_pht_", "Klarion Phantom Broker Token"),
        ("klr_agt_", "Klarion Agent Runtime Key"),
        ("klr_live_", "Klarion Production API Key"),
        ("klr_sk_", "Klarion Secret Key"),
        ("klr_", "Klarion Platform Key"),
    ];
    for &(prefix, label) in AGENT_PREFIXES {
        if let Some(suffix) = trimmed.strip_prefix(prefix) {
            if suffix.len() < 12 {
                continue;
            }
            let is_snake_or_kebab_ident = (suffix.contains('_') || suffix.contains('-'))
                && suffix.bytes().all(|b| {
                    b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_' || b == b'-'
                });
            if is_snake_or_kebab_ident {
                continue;
            }
            if crate::registry::shannon_entropy(suffix) < 3.0 {
                continue;
            }
            return Some(label);
        }
    }
    None
}

fn detect_mcp_attr_unicode_smuggling(
    attr: &Attribute,
    file: &Path,
) -> Option<(crate::mcp_config::UnicodeSmugglingHit, SourceSpan)> {
    let last_seg = attr.path().segments.last()?.ident.to_string();
    if !matches!(
        last_seg.as_str(),
        "tool" | "mcp_tool" | "prompt" | "mcp_prompt" | "resource" | "mcp_resource"
    ) {
        return None;
    }
    let syn::Meta::List(ml) = &attr.meta else {
        return None;
    };
    let s = ml.tokens.to_string();
    let hit = crate::mcp_config::detect_unicode_smuggling_in_text(&s, false)?;
    let start = attr.span().start();
    Some((
        hit,
        SourceSpan {
            file: file.to_path_buf(),
            line: start.line,
            col: start.column + 1,
        },
    ))
}

fn is_mcp_jsonrpc_param_type(ty_str: &str) -> bool {
    ty_str.contains("CallToolRequestParam")
        || ty_str.contains("CallToolRequest")
        || ty_str.contains("CallToolParams")
        || ty_str.contains("ToolCallParams")
        || ty_str.contains("ToolCallRequest")
        || ty_str.contains("McpToolCall")
        || ty_str.contains("McpCallRequest")
        || ty_str.contains("JsonRpcToolCall")
}

fn is_mcp_sampling_param_type(ty_str: &str) -> bool {
    ty_str.contains("CreateMessageRequestParam")
        || ty_str.contains("CreateMessageParams")
        || ty_str.contains("SamplingCreateMessage")
        || ty_str.contains("SamplingRequest")
}

fn is_network_or_body_stream_type(ty_str: &str) -> bool {
    ty_str.contains("TcpStream")
        || ty_str.contains("UnixStream")
        || ty_str.contains("TlsStream")
        || ty_str.contains("hyper::body::Incoming")
        || ty_str == "Incoming"
        || ty_str.contains("axum::body::Body")
}

fn extract_str_lit_from_expr(expr: &Expr) -> Option<String> {
    match peel_parens_refs(expr) {
        Expr::Lit(ExprLit {
            lit: Lit::Str(ls), ..
        }) => Some(ls.value()),
        Expr::Call(ec) => ec.args.first().and_then(extract_str_lit_from_expr),
        Expr::MethodCall(emc)
            if matches!(
                emc.method.to_string().as_str(),
                "to_string" | "to_owned" | "into"
            ) =>
        {
            extract_str_lit_from_expr(&emc.receiver)
        }
        _ => None,
    }
}

fn detect_kube_cli_secret_arg(expr: &Expr) -> Option<String> {
    for needle in [
        "--password=",
        "--api-key=",
        "--api_key=",
        "--apikey=",
        "--client-secret=",
        "--secret-key=",
        "--db-password=",
        "--auth-token=",
        "--token=sk-",
        "$(secret_",
    ] {
        if expr_contains_substr_deep(expr, needle) {
            return Some(needle.to_string());
        }
    }
    None
}

fn expr_contains_substr_deep(expr: &Expr, needle_lower: &str) -> bool {
    match peel_parens_refs(expr) {
        Expr::Lit(ExprLit {
            lit: Lit::Str(ls), ..
        }) => ls.value().to_ascii_lowercase().contains(needle_lower),
        Expr::Macro(em) => em
            .mac
            .tokens
            .to_string()
            .to_ascii_lowercase()
            .contains(needle_lower),
        Expr::Call(ec) => ec
            .args
            .iter()
            .any(|a| expr_contains_substr_deep(a, needle_lower)),
        Expr::MethodCall(emc) => {
            expr_contains_substr_deep(&emc.receiver, needle_lower)
                || emc
                    .args
                    .iter()
                    .any(|a| expr_contains_substr_deep(a, needle_lower))
        }
        Expr::Array(ea) => ea
            .elems
            .iter()
            .any(|a| expr_contains_substr_deep(a, needle_lower)),
        _ => false,
    }
}

fn expr_is_audit_channel_send(expr: &Expr) -> bool {
    let mut cur = peel_parens_refs(expr);
    if let Expr::Await(ea) = cur {
        cur = peel_parens_refs(&ea.base);
    }
    let Expr::MethodCall(emc) = cur else {
        return false;
    };
    if !matches!(emc.method.to_string().as_str(), "try_send" | "send") {
        return false;
    }
    let recv_l = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
    recv_l.contains("audit_tx")
        || recv_l.contains("audit_log")
        || recv_l.contains("audit_chan")
        || recv_l.contains("audit_sender")
        || recv_l.contains("siem_tx")
        || recv_l.contains("forensic_tx")
        || recv_l.contains("security_event_tx")
}

fn peel_casts_and_parens(mut expr: &Expr) -> &Expr {
    loop {
        match expr {
            Expr::Paren(ep) => expr = &ep.expr,
            Expr::Cast(ec) => expr = &ec.expr,
            Expr::Reference(er) => expr = &er.expr,
            Expr::Unsafe(eu) if eu.block.stmts.len() == 1 => {
                if let Stmt::Expr(inner, None) = &eu.block.stmts[0] {
                    expr = inner;
                } else {
                    return expr;
                }
            }
            Expr::Block(eb) if eb.block.stmts.len() == 1 => {
                if let Stmt::Expr(inner, None) = &eb.block.stmts[0] {
                    expr = inner;
                } else {
                    return expr;
                }
            }
            _ => return expr,
        }
    }
}

fn extract_const_hkdf_info_label(expr: &Expr) -> Option<String> {
    match peel_parens_refs(expr) {
        Expr::Lit(ExprLit {
            lit: Lit::ByteStr(lbs),
            ..
        }) => Some(format!("b\"{}\"", String::from_utf8_lossy(&lbs.value()))),
        Expr::Lit(ExprLit {
            lit: Lit::Str(ls), ..
        }) => Some(format!("\"{}\"", ls.value())),
        Expr::Array(ea) if ea.elems.is_empty() => Some("&[]".into()),
        Expr::MethodCall(emc) if emc.method == "as_bytes" && emc.args.is_empty() => {
            extract_const_hkdf_info_label(&emc.receiver)
        }
        _ => None,
    }
}

fn expr_is_c_allocator_call(expr: &Expr) -> bool {
    let inner = peel_casts_and_parens(expr);
    let Expr::Call(ec) = inner else {
        return false;
    };
    let p = expr_path_string(&ec.func);
    matches!(
        p.as_str(),
        "libc::malloc"
            | "libc::calloc"
            | "libc::realloc"
            | "libc::strdup"
            | "libc::strndup"
            | "libc::aligned_alloc"
            | "malloc"
            | "calloc"
            | "strdup"
    )
}

/// Extract pointer identifiers guaranteed non-null when `expr` evaluates to `true`
/// (e.g. `(!input.is_null())`, `(!a.is_null() && !b.is_null())`, `(input != std::ptr::null())`).
/// Used for lazy `bool::then(|| ...)` combinators; intentionally does NOT match un-negated
/// `input.is_null()` or eager `bool::then_some(...)`.
fn extract_then_nonnull_ptrs(expr: &Expr) -> Vec<String> {
    let mut out = Vec::new();
    collect_then_nonnull_ptrs(expr, &mut out);
    out
}

fn collect_then_nonnull_ptrs(expr: &Expr, out: &mut Vec<String>) {
    match peel_parens_refs(expr) {
        Expr::Binary(eb) if matches!(eb.op, BinOp::And(_)) => {
            collect_then_nonnull_ptrs(&eb.left, out);
            collect_then_nonnull_ptrs(&eb.right, out);
        }
        Expr::Unary(eu) if matches!(eu.op, syn::UnOp::Not(_)) => {
            if let Expr::MethodCall(mc) = peel_parens_refs(&eu.expr) {
                if mc.method == "is_null" && mc.args.is_empty() {
                    if let Some(id) = expr_single_ident(peel_casts_and_parens(&mc.receiver)) {
                        if !out.contains(&id) {
                            out.push(id);
                        }
                    }
                }
            }
        }
        Expr::Binary(eb) if matches!(eb.op, BinOp::Ne(_)) => {
            let lhs_l = compact_expr_snippet(&eb.left).to_ascii_lowercase();
            let rhs_l = compact_expr_snippet(&eb.right).to_ascii_lowercase();
            let is_null_side = |s: &str| {
                s.contains("ptr::null(") || s.contains("ptr::null_mut(") || s.starts_with("0 as *")
            };
            if is_null_side(&rhs_l) {
                if let Some(id) = expr_single_ident(peel_casts_and_parens(&eb.left)) {
                    if !out.contains(&id) {
                        out.push(id);
                    }
                }
            } else if is_null_side(&lhs_l) {
                if let Some(id) = expr_single_ident(peel_casts_and_parens(&eb.right)) {
                    if !out.contains(&id) {
                        out.push(id);
                    }
                }
            }
        }
        _ => {}
    }
}

fn expr_is_nullable_c_str_call(expr: &Expr) -> bool {
    let inner = peel_casts_and_parens(expr);
    let Expr::Call(ec) = inner else {
        return false;
    };
    let p = expr_path_string(&ec.func);
    matches!(
        p.as_str(),
        "libc::getenv"
            | "libc::dlerror"
            | "libc::strerror"
            | "libc::realpath"
            | "getenv"
            | "dlerror"
    )
}

fn extract_u64_narrowing_cast_source(
    expr: &Expr,
    u64_vars: &HashSet<String>,
) -> Option<String> {
    let Expr::Cast(ec) = peel_parens_refs(expr) else {
        return None;
    };
    let dst_ty = type_to_compact_string(&ec.ty);
    if !matches!(dst_ty.as_str(), "usize" | "u32" | "u16" | "i32") {
        return None;
    }
    let inner = peel_parens_refs(&ec.expr);
    if let Some(id) = expr_single_ident(inner) {
        if u64_vars.contains(&id) {
            return Some(id);
        }
    }
    let inner_s = compact_expr_snippet(inner).to_ascii_lowercase();
    if inner_s.contains(".content_length()")
        || inner_s.contains("u64::from_be_bytes(")
        || inner_s.contains("u64::from_le_bytes(")
        || inner_s.contains("read_u64(")
    {
        return collect_expr_idents(inner).into_iter().next();
    }
    None
}

fn is_explicit_password_expr(arg_l: &str) -> bool {
    (arg_l.contains("password") || arg_l.contains("passphrase") || arg_l.contains("raw_passwd"))
        && !arg_l.contains("hash")
        && !arg_l.contains("salt")
        && !arg_l.contains("pbkdf")
        && !arg_l.contains("argon")
        && !arg_l.contains("scrypt")
        && !arg_l.contains("bcrypt")
}

fn is_cleartext_remote_grpc_endpoint(url: &str) -> bool {
    let lower = url.trim().to_ascii_lowercase();
    let Some(rest) = lower.strip_prefix("http://") else {
        return false;
    };
    let host_port = rest.split(['/', '?', '#']).next().unwrap_or(rest);
    let host = if let Some(b) = host_port.strip_prefix('[') {
        b.split(']').next().unwrap_or(b)
    } else {
        host_port.split(':').next().unwrap_or(host_port)
    };
    !host.is_empty()
        && host != "localhost"
        && !host.ends_with(".localhost")
        && host != "127.0.0.1"
        && !host.starts_with("127.")
        && host != "::1"
        && host != "::"
        && host != "0.0.0.0"
}

fn extract_chained_role_arn_idents(mut expr: &Expr) -> Option<Vec<String>> {
    loop {
        match peel_parens_refs(expr) {
            Expr::MethodCall(emc) => {
                if emc.method == "role_arn" && !emc.args.is_empty() {
                    if expr_is_string_literal(&emc.args[0]) {
                        return None;
                    }
                    return Some(collect_expr_idents(&emc.args[0]));
                }
                expr = &emc.receiver;
            }
            _ => return None,
        }
    }
}
