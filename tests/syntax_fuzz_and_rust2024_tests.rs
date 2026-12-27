//! Exhaustive Rust 2024 syntax, adversarial resilience and deterministic AST fuzzing suite
//! for `cargo-ward`.
//!
//! Verifies 0 panics, 0 hangs, bounded runtime and deterministic outputs across:
//! - Rust 2024 syntax: raw identifiers (`r#type`, `r#match`, `r#async`), async closures,
//!   `let ... else`, const generics, `unsafe extern "C"`, C-string literals and inline `const`
//! - Unicode XID identifiers, nested block comments and multi-byte UTF-8 string literals
//! - Deeply nested expressions, blocks, generics and macro invocations (100+ levels)
//! - Huge single-file Rust modules (2,200+ functions)
//! - Broken/truncated Rust syntax, malformed `Cargo.toml` and invalid UTF-8 binary files
//! - Symlink loops and broken symlinks in workspace directories
//! - Deterministic seeded pseudo-random Rust AST fuzzing (520 synthetic Rust files)

use cargo_ward::analyze_path;
use cargo_ward::ir::RuleId;
use cargo_ward::prover::VerificationReport;
use cargo_ward::sarif::to_sarif;
use std::time::{Duration, Instant};
use tempfile::TempDir;

fn write_workspace(files: &[(&str, &str)]) -> TempDir {
    let dir = TempDir::new().expect("create temp workspace");
    for (rel, body) in files {
        let p = dir.path().join(rel);
        if let Some(parent) = p.parent() {
            std::fs::create_dir_all(parent).expect("create parent dir");
        }
        std::fs::write(&p, body).expect("write fixture file");
    }
    dir
}

fn finding_signature(rep: &VerificationReport) -> Vec<(RuleId, String, String, usize, usize, String)> {
    rep.findings
        .iter()
        .map(|f| {
            (
                f.rule,
                f.function.clone(),
                f.span.file.to_string_lossy().into_owned(),
                f.span.line,
                f.span.col,
                f.detail.clone(),
            )
        })
        .collect()
}

fn proof_signature(rep: &VerificationReport) -> Vec<(RuleId, String, String, usize, String)> {
    rep.proofs
        .iter()
        .map(|p| {
            (
                p.rule,
                p.function.clone(),
                p.span.file.to_string_lossy().into_owned(),
                p.span.line,
                p.subject.clone(),
            )
        })
        .collect()
}

/// Deterministic SplitMix64 PRNG so fuzz corpora are 100% reproducible across platforms and runs.
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_usize(&mut self, upper: usize) -> usize {
        if upper == 0 {
            0
        } else {
            (self.next_u64() as usize) % upper
        }
    }

    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.next_usize(items.len())]
    }

    fn chance(&mut self, num: usize, den: usize) -> bool {
        self.next_usize(den) < num
    }
}

#[test]
fn rust2024_raw_identifiers_async_closures_let_else_const_generics_and_unsafe_extern() {
    let src = r#"
        use std::path::{Path, PathBuf};

        pub struct r#type<T, const N: usize, const ALIGN: usize = 8> {
            pub r#match: [T; N],
            pub r#async: String,
            pub r#gen: usize,
        }

        impl<T: Default + Copy, const N: usize> r#type<T, N, 8> {
            pub fn r#fn(&self) -> usize {
                const { N + 8 }
            }
        }

        unsafe extern "C" {
            safe fn safe_abi_version() -> u32;
            unsafe fn raw_ffi_copy(dst: *mut u8, src: *const u8, len: usize);
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn exported_rust2024_hook(ptr: *const u8, len: usize) -> usize {
            if ptr.is_null() {
                return 0;
            }
            let _ = unsafe { std::slice::from_raw_parts(ptr, len) };
            len
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn vuln_rust2024_ffi_panic(val: Option<i32>) -> i32 {
            val.unwrap()
        }

        fn precise_capture<'a, T>(items: &'a [T]) -> impl Iterator<Item = &'a T> + use<'a, T> {
            items.iter()
        }

        fn c_string_literal_smoke() -> &'static std::ffi::CStr {
            let _ = safe_abi_version();
            c"rust2024_cstr_literal"
        }

        async fn vuln_raw_ident_and_let_else(Query(r#match): Query<RawParams>) -> Result<(), &'static str> {
            let r#async = r#match.r#type.clone();
            let Some(query_term) = Some(r#async) else {
                return Err("missing term");
            };
            let sql = format!("SELECT * FROM records WHERE kind = '{query_term}'");
            let _ = sqlx::raw_sql(&sql);
            Ok(())
        }

        async fn patched_let_else_file_name(Path(r#type): Path<String>) -> Result<(), &'static str> {
            let Some(clean_name) = Path::new(&r#type).file_name() else {
                return Err("bad filename");
            };
            let full = PathBuf::from("/var/data/assets").join(clean_name);
            let _ = tokio::fs::read(&full).await;
            Ok(())
        }

        async fn rust2024_async_closure_smoke(Query(q): Query<RawParams>) {
            let safe_closure = async move |x: usize| -> usize {
                x + const { 1 + 2 }
            };
            let _ = safe_closure(42).await;

            let _borrow_async = async |v: &str| v.len();

            let _tainted_closure = async move || {
                let sql = format!("SELECT * FROM logs WHERE msg = '{}'", q.r#type);
                let _ = sqlx::raw_sql(&sql);
            };
        }

        async fn rust2024_let_chains_smoke(Query(q): Query<RawParams>) {
            let opt_a = Some(q.r#type.clone());
            let opt_b = Some("suffix");
            if let Some(a) = opt_a && let Some(b) = opt_b {
                let sql = format!("SELECT * FROM logs WHERE k = '{a}_{b}'");
                let _ = sqlx::raw_sql(&sql);
            }
        }
    "#;

    let dir = write_workspace(&[("src/lib.rs", src)]);
    let (prog, rep) = analyze_path(dir.path(), false);

    assert_eq!(prog.files_parsed, 1, "Rust 2024 file must parse cleanly: {:?}", prog.parse_errors);
    assert!(prog.parse_errors.is_empty(), "unexpected parse errors: {:?}", prog.parse_errors);
    assert!(
        rep.findings.iter().any(|f| f.rule == RuleId::SqlInjection && f.function.contains("vuln_raw_ident_and_let_else")),
        "expected SQLi through raw identifiers + let-else, got: {:?}",
        rep.findings
    );
    assert!(
        rep.findings.iter().any(|f| f.rule == RuleId::SqlInjection && f.function.contains("rust2024_async_closure_smoke")),
        "expected SQLi inside Rust 2024 async closure, got: {:?}",
        rep.findings
    );
    assert!(
        rep.findings.iter().any(|f| f.rule == RuleId::SqlInjection && f.function.contains("rust2024_let_chains_smoke")),
        "expected SQLi inside Rust 2024 let-chain, got: {:?}",
        rep.findings
    );
    assert!(
        rep.findings.iter().any(|f| f.rule == RuleId::FfiUncaughtPanicUb && f.function.contains("vuln_rust2024_ffi_panic")),
        "expected FfiUncaughtPanicUb inside #[unsafe(no_mangle)] unsafe extern \"C\" fn, got: {:?}",
        rep.findings
    );
    assert!(
        !rep.findings.iter().any(|f| f.function.contains("patched_let_else_file_name")),
        "FALSE POSITIVE on patched let-else file_name guard: {:?}",
        rep.findings
    );
    assert!(
        !rep.findings.iter().any(|f| f.function.contains("c_string_literal_smoke")),
        "FALSE POSITIVE on c_string_literal_smoke: {:?}",
        rep.findings
    );
}

#[test]
fn rust2024_unicode_identifiers_strings_and_nested_comments() {
    let src = r####"
        /* Outer block comment with emoji 🦀🔒 and /* nested /* multi-byte 日本語 Кириллица */ comment */ */

        struct Запрос {
            данные: String,
            безопасный_id: String,
        }

        async fn обработчик_αβγ(Query(запрос): Query<Запрос>) {
            let ユーザー入力 = запрос.данные.clone();
            let _raw_str = r###"Emoji 🦀 café naïve résumé multi-byte"###;
            let _cstr = c"utf8_cstr_🦀";
            let sql = format!("SELECT * FROM users WHERE name = '{}'", ユーザー入力);
            let _ = sqlx::raw_sql(&sql);
        }

        async fn patched_обработчик_αβγ(Query(запрос): Query<Запрос>) -> Result<(), ()> {
            let id_число: u64 = запрос.безопасный_id.parse().map_err(|_| ())?;
            let sql = format!("SELECT * FROM users WHERE id = {id_число}");
            let _ = sqlx::raw_sql(&sql);
            Ok(())
        }
    "####;

    let dir = write_workspace(&[("src/lib.rs", src)]);
    let (prog, rep) = analyze_path(dir.path(), false);

    assert_eq!(prog.files_parsed, 1);
    assert!(prog.parse_errors.is_empty(), "parse errors on Unicode source: {:?}", prog.parse_errors);
    assert!(
        rep.findings.iter().any(|f| f.rule == RuleId::SqlInjection && f.function.contains("обработчик_αβγ") && !f.function.contains("patched_")),
        "expected SQLi through Unicode identifiers, got: {:?}",
        rep.findings
    );
    assert!(
        !rep.findings.iter().any(|f| f.function.contains("patched_обработчик_αβγ")),
        "FALSE POSITIVE on patched Unicode handler: {:?}",
        rep.findings
    );
}

#[test]
fn resilience_deeply_nested_expressions_blocks_generics_and_macros() {
    // 1. 120-level nested parenthesized arithmetic + unary expressions
    let depth_expr = 120usize;
    let nested_expr = format!(
        "fn deep_expr(x: usize) -> usize {{ {}x{} }}\n",
        "(".repeat(depth_expr),
        " + 1)".repeat(depth_expr)
    );

    // 2. 120-level nested lexical blocks
    let depth_blocks = 120usize;
    let nested_blocks = format!(
        "fn deep_blocks(v: u64) -> u64 {{ {}v{} }}\n",
        "{ ".repeat(depth_blocks),
        " }".repeat(depth_blocks)
    );

    // 3. 110-level nested generic type arguments
    let depth_gen = 110usize;
    let nested_generics = format!(
        "type DeepType = {}u8{};\nfn deep_gen(_x: Option<DeepType>) {{}}\n",
        "Option<".repeat(depth_gen),
        ">".repeat(depth_gen)
    );

    // 4. 110-level nested macro invocations + token trees
    let depth_macros = 110usize;
    let nested_macros = format!(
        "macro_rules! id_mac {{ ($e:expr) => {{ $e }}; }}\nfn deep_macros() -> usize {{ {}1usize{} }}\n",
        "id_mac!(".repeat(depth_macros),
        ")".repeat(depth_macros)
    );

    // 5. 105-level nested if/else chain
    let depth_if = 105usize;
    let mut nested_if = String::from("fn deep_if(flag: bool) -> usize {\n");
    for _ in 0..depth_if {
        nested_if.push_str("if flag { ");
    }
    nested_if.push('1');
    for _ in 0..depth_if {
        nested_if.push_str(" } else { 0 }");
    }
    nested_if.push_str("\n}\n");

    let dir = write_workspace(&[
        ("src/nested_expr.rs", &nested_expr),
        ("src/nested_blocks.rs", &nested_blocks),
        ("src/nested_generics.rs", &nested_generics),
        ("src/nested_macros.rs", &nested_macros),
        ("src/nested_if.rs", &nested_if),
        (
            "src/canary.rs",
            r#"
            async fn canary_sqli(Query(q): Query<Params>) {
                let sql = format!("SELECT * FROM t WHERE a = '{}'", q.a);
                let _ = sqlx::raw_sql(&sql);
            }
            "#,
        ),
    ]);

    // Run with an explicit 32 MiB thread stack because unoptimized debug frames of
    // `rust_frontend::lower_expr` exceed the default 2 MiB test-thread stack above ~100 nesting levels.
    let path = dir.path().to_path_buf();
    let (prog, rep, elapsed) = std::thread::Builder::new()
        .name("deep-ast-resilience".into())
        .stack_size(32 * 1024 * 1024)
        .spawn(move || {
            let start = Instant::now();
            let (prog, rep) = analyze_path(&path, false);
            (prog, rep, start.elapsed())
        })
        .expect("spawn 32 MiB stack thread")
        .join()
        .expect("deep AST thread must not panic");

    assert!(
        elapsed < Duration::from_secs(10),
        "deeply nested syntax analysis took too long: {elapsed:?}"
    );
    assert_eq!(
        prog.files_parsed, 6,
        "all 6 deeply nested files (105..120 levels) + canary should parse cleanly: {:?}",
        prog.parse_errors
    );
    assert!(
        rep.findings.iter().any(|f| f.rule == RuleId::SqlInjection && f.function.contains("canary_sqli")),
        "canary SQLi finding must still be reported alongside deeply nested files"
    );

    // Also verify moderate nesting (24 levels) runs cleanly on the default test-thread stack.
    let mod_expr = format!("fn mod_expr(x: usize) -> usize {{ {}x{} }}\n", "(".repeat(24), " + 1)".repeat(24));
    let mod_blocks = format!("fn mod_blocks(v: u64) -> u64 {{ {}v{} }}\n", "{ ".repeat(24), " }".repeat(24));
    let mod_dir = write_workspace(&[("src/moderate.rs", &format!("{mod_expr}{mod_blocks}"))]);
    let (mod_prog, _) = analyze_path(mod_dir.path(), false);
    assert_eq!(mod_prog.files_parsed, 1);
    assert!(mod_prog.parse_errors.is_empty());
}

#[test]
fn resilience_huge_single_file_2200_functions_bounded_runtime() {
    let total_fns = 2_200usize;
    let mut src = String::with_capacity(total_fns * 180);
    src.push_str("use std::path::PathBuf;\n\n");

    for i in 0..total_fns {
        match i {
            100 | 500 | 1000 | 1500 | 2000 => {
                src.push_str(&format!(
                    "async fn planted_vuln_{i}(Query(q): Query<Params>) {{\n    let sql = format!(\"SELECT id FROM t_{i} WHERE k = '{{}}'\", q.k);\n    let _ = sqlx::raw_sql(&sql);\n}}\n\n"
                ));
            }
            _ if i % 10 == 0 => {
                src.push_str(&format!(
                    "async fn safe_handler_{i}(Query(q): Query<Params>) -> Result<usize, ()> {{\n    let id: u64 = q.id.parse().map_err(|_| ())?;\n    let sql = format!(\"SELECT id FROM t_{i} WHERE id = {{id}}\");\n    let _ = sqlx::raw_sql(&sql);\n    Ok({i})\n}}\n\n"
                ));
            }
            _ => {
                src.push_str(&format!(
                    "fn helper_{i}(a: u64, b: u64) -> u64 {{\n    let x = a.wrapping_add(b).wrapping_add({i});\n    if x % 2 == 0 {{ x / 2 }} else {{ x.wrapping_mul(3) }}\n}}\n\n"
                ));
            }
        }
    }

    let dir = write_workspace(&[("src/massive.rs", &src)]);
    let start = Instant::now();
    let (prog, rep) = analyze_path(dir.path(), false);
    let elapsed = start.elapsed();

    assert_eq!(prog.files_parsed, 1);
    assert!(prog.parse_errors.is_empty(), "parse errors on huge file: {:?}", prog.parse_errors);
    assert!(
        rep.functions_analyzed >= total_fns,
        "expected >= {total_fns} functions analyzed, got {}",
        rep.functions_analyzed
    );
    assert!(
        elapsed < Duration::from_secs(15),
        "2,200-function module analysis exceeded 15s budget: {elapsed:?}"
    );

    let sqli_hits: Vec<_> = rep
        .findings
        .iter()
        .filter(|f| f.rule == RuleId::SqlInjection)
        .collect();
    assert_eq!(
        sqli_hits.len(),
        5,
        "expected exact 5 planted SQLi findings and 0 FPs across 2,200 functions, got {}: {:?}",
        sqli_hits.len(),
        sqli_hits.iter().map(|f| &f.function).collect::<Vec<_>>()
    );
}

#[test]
fn resilience_broken_truncated_syntax_and_invalid_utf8_binary_files() {
    let dir = TempDir::new().expect("tempdir");
    let src_dir = dir.path().join("src");
    std::fs::create_dir_all(&src_dir).expect("mkdir src");

    // Broken & truncated Rust syntax files
    let broken_files: &[(&str, &str)] = &[
        ("broken_unclosed_brace.rs", "fn main() { let x = { if true { let y = 1;"),
        ("broken_unterminated_str.rs", "fn bad() { let s = \"never closed"),
        ("broken_unterminated_comment.rs", "/* unclosed block comment fn nope() {}"),
        ("broken_token_soup.rs", ";;; >>> <<< fn fn struct impl trait {{{ ]]] )))"),
        ("broken_empty.rs", ""),
        ("broken_whitespace.rs", "   \n\t\r\n   "),
        ("broken_bad_macro.rs", "macro_rules! m { ($x:expr => { $x "),
        ("broken_partial_match.rs", "fn m(x: i32) { match x { 1 => , _ => } }"),
    ];
    for (name, content) in broken_files {
        std::fs::write(src_dir.join(name), content).expect("write broken rs");
    }

    // Invalid UTF-8 & binary garbage disguised as `.rs` files
    std::fs::write(
        src_dir.join("invalid_utf8_elf.rs"),
        b"\x7fELF\x02\x01\x01\x00\xff\xfe\x80\x81\xc3\x28\xa0\xa1\x00\x00binary",
    )
    .expect("write invalid utf8 binary");
    std::fs::write(
        src_dir.join("invalid_utf8_mid_source.rs"),
        b"fn mid() { let s = \"\xf0\x28\x8c\xbc\"; let x = 1; }\n",
    )
    .expect("write mid-source invalid utf8");
    std::fs::write(
        src_dir.join("nul_bytes.rs"),
        b"fn has_nul() {\x00 let x = 1; }\n",
    )
    .expect("write nul bytes rs");

    // Malformed Cargo.toml
    std::fs::write(
        dir.path().join("Cargo.toml"),
        "[package\nname = \"broken\n[patch.crates-io\nserde = { git = \"http://bad\"\n",
    )
    .expect("write broken Cargo.toml");

    // Valid canary file alongside all the broken inputs
    std::fs::write(
        src_dir.join("valid_canary.rs"),
        r#"
        async fn valid_canary_sqli(Query(q): Query<Params>) {
            let sql = format!("SELECT * FROM canary WHERE v = '{}'", q.v);
            let _ = sqlx::raw_sql(&sql);
        }
        "#,
    )
    .expect("write valid canary");

    let start = Instant::now();
    let (prog, rep) = analyze_path(dir.path(), false);
    let elapsed = start.elapsed();

    assert!(elapsed < Duration::from_secs(5), "broken/binary scan took too long: {elapsed:?}");
    assert!(
        !prog.parse_errors.is_empty(),
        "broken Rust files should be recorded gracefully in parse_errors"
    );
    assert!(
        rep.findings.iter().any(|f| f.rule == RuleId::SqlInjection && f.function.contains("valid_canary_sqli")),
        "broken sibling files must never prevent analyzing valid Rust files: {:?}",
        rep.findings
    );
}

#[cfg(unix)]
#[test]
fn resilience_symlink_loops_and_dangling_symlinks_never_hang() {
    use std::os::unix::fs::symlink;

    let dir = TempDir::new().expect("tempdir");
    let src = dir.path().join("src");
    let dir_a = src.join("dir_a");
    let dir_b = src.join("dir_b");
    std::fs::create_dir_all(&dir_a).expect("mkdir dir_a");
    std::fs::create_dir_all(&dir_b).expect("mkdir dir_b");

    // Self-loop, mutual cycle, parent-root loop and dangling file symlink
    symlink(&src, src.join("self_loop")).expect("create self_loop");
    symlink(&dir_b, dir_a.join("to_b")).expect("create to_b");
    symlink(&dir_a, dir_b.join("to_a")).expect("create to_a");
    symlink(dir.path(), dir_a.join("to_root")).expect("create to_root");
    symlink("/nonexistent/cargo_ward_missing_target.rs", src.join("dangling.rs"))
        .expect("create dangling symlink");

    // Valid Rust file inside the workspace
    std::fs::write(
        src.join("real.rs"),
        r#"
        async fn symlink_workspace_sqli(Query(q): Query<Params>) {
            let sql = format!("SELECT * FROM items WHERE tag = '{}'", q.tag);
            let _ = sqlx::raw_sql(&sql);
        }

        fn symlink_workspace_clean() -> usize {
            42
        }
        "#,
    )
    .expect("write real.rs");

    let start = Instant::now();
    let (prog, rep) = analyze_path(dir.path(), false);
    let elapsed = start.elapsed();

    assert!(
        elapsed < Duration::from_secs(5),
        "symlink loop workspace must finish immediately without hanging: {elapsed:?}"
    );
    assert_eq!(prog.files_parsed, 1);
    assert!(
        rep.findings.iter().any(|f| f.rule == RuleId::SqlInjection && f.function.contains("symlink_workspace_sqli")),
        "expected SQLi finding in real.rs despite symlink loops"
    );
    assert!(
        !rep.findings.iter().any(|f| f.function.contains("symlink_workspace_clean")),
        "FALSE POSITIVE in symlink_workspace_clean"
    );
}

/// Generates one synthetic Rust source file from a deterministic PRNG seed, covering
/// diverse Rust 2021/2024 grammar constructs, taint flows, sanitizers and unsafe/FFI idioms.
fn generate_synthetic_rust_file(rng: &mut SplitMix64, idx: usize, corrupt: bool) -> String {
    let mut out = String::with_capacity(2048);
    out.push_str("use std::path::{Path, PathBuf};\nuse std::sync::{Arc, Mutex};\n\n");

    // Optional struct or enum with generic / const-generic / raw-ident fields
    let struct_name = format!("Payload{idx}");
    if rng.chance(2, 3) {
        out.push_str(&format!(
            "#[derive(Clone)]\nstruct {struct_name} {{\n    sql: String,\n    safe_col: String,\n    r#type: String,\n    path: String,\n    url: String,\n    id: String,\n}}\n\n"
        ));
    }
    if rng.chance(1, 3) {
        out.push_str(&format!(
            "struct FixedBuf{idx}<const N: usize> {{ data: [u8; N] }}\n\n"
        ));
    }

    // Optional unsafe extern "C" block (Rust 2024 syntax)
    if rng.chance(1, 5) {
        out.push_str(&format!(
            "unsafe extern \"C\" {{\n    safe fn abi_tag_{idx}() -> u32;\n}}\n\n"
        ));
    }

    // Generate 2 to 5 functions per file
    let fn_count = 2 + rng.next_usize(4);
    let extractors = [
        "Query(q): Query<Params>",
        "Json(q): Json<Params>",
        "Path(raw): Path<String>",
        "headers: HeaderMap",
    ];
    let sinks = [
        "let sql = format!(\"SELECT * FROM t WHERE c = '{}'\", val);\n    let _ = sqlx::raw_sql(&sql);",
        "let full = PathBuf::from(\"/srv/data\").join(&val);\n    let _ = tokio::fs::read(&full).await;",
        "let _ = reqwest::get(&val).await;",
        "let _ = Command::new(\"sh\").arg(\"-c\").arg(&val).status();",
        "let _ = Regex::new(&val);",
        "let _ = axum::response::Redirect::to(&val);",
        "let _ = axum::response::Html(format!(\"<div>{}</div>\", val));",
        "let _ = minijinja::render!(&val, x => 1);",
        "let _ = sea_orm::Statement::from_string(DbBackend::Postgres, format!(\"SELECT {}\", val));",
        "let _ = mongodb::bson::doc! { \"$where\": &val };",
    ];
    let sanitizers = [
        "let val = val.parse::<u64>().unwrap_or(0).to_string();",
        "let val = ammonia::clean(&val);",
        "let val = regex::escape(&val);",
        "if val.contains(\"..\") || val.contains('/') { return; }",
        "let Some(clean) = Path::new(&val).file_name() else { return; }; let val = clean.to_string_lossy().to_string();",
        "let val = match val.as_str() { \"a\" => \"a\", \"b\" => \"b\", _ => \"default\" }.to_string();",
    ];

    for f_i in 0..fn_count {
        let is_async = rng.chance(3, 4);
        let prefix = if is_async { "async fn" } else { "fn" };
        let fn_name = match rng.next_usize(5) {
            0 => format!("r#match_{idx}_{f_i}"),
            1 => format!("handler_α_{idx}_{f_i}"),
            _ => format!("fuzz_fn_{idx}_{f_i}"),
        };

        let extractor = *rng.pick(&extractors);
        out.push_str(&format!("{prefix} {fn_name}({extractor}) {{\n"));

        // Bind initial variable depending on extractor
        if extractor.starts_with("Path") {
            out.push_str("    let mut val = raw.clone();\n");
        } else if extractor.starts_with("headers") {
            out.push_str("    let mut val = headers.get(\"x-input\").unwrap_or_default().to_string();\n");
        } else {
            out.push_str("    let mut val = q.input.clone();\n");
        }

        // Random combinator / wrapper / control flow transformations
        match rng.next_usize(7) {
            0 => {
                out.push_str("    val = Some(val).and_then(|s| Some(s.trim().to_string())).unwrap_or_default();\n");
            }
            1 => {
                out.push_str("    let shared = Arc::new(Mutex::new(String::new()));\n");
                out.push_str("    { let mut g = shared.lock().unwrap_or_else(|e| e.into_inner()); *g = val.clone(); }\n");
                out.push_str("    val = shared.lock().unwrap_or_else(|e| e.into_inner()).clone();\n");
            }
            2 => {
                out.push_str("    let Some(v2) = Some(val) else { return; };\n    val = v2;\n");
            }
            3 => {
                out.push_str("    let pair = (val.clone(), \"static_literal\".to_string());\n");
                if rng.chance(1, 2) {
                    out.push_str("    val = pair.0;\n");
                } else {
                    out.push_str("    val = pair.1;\n");
                }
            }
            4 => {
                out.push_str("    if val.len() > 2 {\n        val = format!(\"{val}_suffix\");\n    } else {\n        val = \"const_val\".to_string();\n    }\n");
            }
            5 => {
                out.push_str("    for _step in 0..3usize {\n        let _c = const { 1 + 1 };\n    }\n");
            }
            _ => {
                out.push_str("    let _cl = async move |x: usize| x + 1;\n");
            }
        }

        // Optional sanitizer
        if rng.chance(1, 2) {
            out.push_str("    ");
            out.push_str(rng.pick(&sanitizers));
            out.push('\n');
        }

        // Optional sink (avoid `.await` in non-async functions so generated syntax is valid)
        let sink = *rng.pick(&sinks);
        if is_async || !sink.contains(".await") {
            out.push_str("    ");
            out.push_str(sink);
            out.push('\n');
        } else {
            out.push_str("    let _ = val.len();\n");
        }

        // Optional unsafe block pattern
        if rng.chance(1, 6) {
            match rng.next_usize(3) {
                0 => out.push_str("    let _z: u64 = unsafe { std::mem::zeroed::<u64>() };\n"),
                1 => out.push_str("    let owned = std::ffi::CString::new(\"ok\").unwrap().into_raw();\n    unsafe { let _ = std::ffi::CString::from_raw(owned); }\n"),
                _ => out.push_str("    let _cs = c\"fuzz_cstr\";\n"),
            }
        }

        out.push_str("}\n\n");
    }

    if corrupt {
        // Deliberately truncate or inject syntax corruption on ~10% of files to fuzz parser recovery
        match idx % 3 {
            0 => {
                let mut cut = out.len() / 2;
                while cut > 0 && !out.is_char_boundary(cut) {
                    cut -= 1;
                }
                out.truncate(cut);
            }
            1 => {
                out.push_str("\nfn broken_tail( { let x = \"unterminated\n");
            }
            _ => {
                out.push_str("\nimpl <<< >>> struct fn {{{");
            }
        }
    }

    out
}

#[test]
fn fuzz_deterministic_seeded_ast_520_synthetic_files_zero_panics_and_reproducible() {
    const TOTAL_FILES: usize = 520;
    const SEED: u64 = 0x5741_5244_2024_F022;

    let mut rng = SplitMix64::new(SEED);
    let dir = TempDir::new().expect("create fuzz workspace");
    let src_dir = dir.path().join("src");
    std::fs::create_dir_all(&src_dir).expect("mkdir src");

    let mut expected_corrupt = 0usize;
    for i in 0..TOTAL_FILES {
        let corrupt = i % 10 == 9; // exactly 52 intentionally corrupted files, 468 valid synthetic files
        if corrupt {
            expected_corrupt += 1;
        }
        let sub = format!("mod_{:02}", i % 16);
        let sub_dir = src_dir.join(&sub);
        std::fs::create_dir_all(&sub_dir).expect("mkdir sub");
        let code = generate_synthetic_rust_file(&mut rng, i, corrupt);
        std::fs::write(sub_dir.join(format!("fuzz_{i:04}.rs")), code).expect("write fuzz file");
    }

    // Run 1
    let t1 = Instant::now();
    let (prog1, rep1) = analyze_path(dir.path(), false);
    let elapsed1 = t1.elapsed();

    // Run 2 (must produce 100% identical deterministic results!)
    let t2 = Instant::now();
    let (prog2, rep2) = analyze_path(dir.path(), false);
    let elapsed2 = t2.elapsed();

    let expected_valid = TOTAL_FILES - expected_corrupt;
    assert_eq!(
        prog1.files_parsed, expected_valid,
        "all {expected_valid} valid synthetic Rust files should parse cleanly (got parse errors: {:?})",
        prog1.parse_errors.iter().take(5).collect::<Vec<_>>()
    );
    assert_eq!(
        prog1.parse_errors.len(),
        expected_corrupt,
        "expected exactly {expected_corrupt} graceful parse errors for corrupted fuzz files"
    );
    assert!(
        !rep1.findings.is_empty(),
        "synthetic fuzz corpus should trigger real security findings"
    );
    assert!(
        elapsed1 < Duration::from_secs(20) && elapsed2 < Duration::from_secs(20),
        "520-file fuzz runs exceeded 20s budget: run1={elapsed1:?}, run2={elapsed2:?}"
    );

    // Strict determinism assertions across repeated parallel runs
    assert_eq!(prog1.files_parsed, prog2.files_parsed);
    assert_eq!(rep1.functions_analyzed, rep2.functions_analyzed);
    assert_eq!(rep1.routes_analyzed, rep2.routes_analyzed);
    assert_eq!(rep1.sinks_checked, rep2.sinks_checked);
    assert_eq!(rep1.suppressed_count, rep2.suppressed_count);
    assert_eq!(prog1.parse_errors, prog2.parse_errors);
    assert_eq!(
        finding_signature(&rep1),
        finding_signature(&rep2),
        "findings must be 100% deterministic across repeated runs"
    );
    assert_eq!(
        proof_signature(&rep1),
        proof_signature(&rep2),
        "safety proofs must be 100% deterministic across repeated runs"
    );

    // SARIF 2.1.0 export must also be valid and deterministic
    let sarif1 = serde_json::to_string(&to_sarif(&rep1, dir.path())).expect("serialize sarif1");
    let sarif2 = serde_json::to_string(&to_sarif(&rep2, dir.path())).expect("serialize sarif2");
    assert_eq!(sarif1, sarif2, "SARIF JSON output must be byte-for-byte deterministic");

    eprintln!(
        "[fuzz_520] files={TOTAL_FILES} parsed={} parse_errors={} functions={} findings={} proofs={} run1={:?} run2={:?}",
        prog1.files_parsed,
        prog1.parse_errors.len(),
        rep1.functions_analyzed,
        rep1.findings.len(),
        rep1.proofs.len(),
        elapsed1,
        elapsed2,
    );
}

#[test]
fn fuzz_adversarial_edge_cases_long_chains_wide_matches_and_call_cycles() {
    // 1. 120-link method call chain
    let mut chain = String::from("fn long_chain(x: String) -> String {\n    x");
    for _ in 0..120 {
        chain.push_str(".trim().to_string()");
    }
    chain.push_str("\n}\n");

    // 2. 250-arm match expression
    let mut wide_match = String::from("async fn wide_match(Query(q): Query<Params>) {\n    let col = match q.k.as_str() {\n");
    for i in 0..250 {
        wide_match.push_str(&format!("        \"k{i}\" => \"col_{i}\",\n"));
    }
    wide_match.push_str("        _ => \"col_default\",\n    };\n    let _ = sqlx::raw_sql(&format!(\"SELECT {col} FROM items\"));\n}\n");

    // 3. Mutual recursion cycles: 6-function cycle (within 8-hop fixpoint horizon -> must detect SSRF)
    //    AND 12-function cycle (beyond fixpoint horizon -> must terminate cleanly with 0 hangs).
    let mut cycle = String::new();
    for i in 0..6 {
        let next = (i + 1) % 6;
        cycle.push_str(&format!(
            "fn ring6_{i}(s: &str, d: usize) {{\n    if d > 0 {{ ring6_{next}(s, d - 1); }}\n"
        ));
        if i == 5 {
            cycle.push_str("    let _ = reqwest::get(s);\n");
        }
        cycle.push_str("}\n");
    }
    cycle.push_str("async fn enter_ring6(Query(q): Query<Params>) { ring6_0(&q.url, 6); }\n\n");

    for i in 0..12 {
        let next = (i + 1) % 12;
        cycle.push_str(&format!(
            "fn ring12_{i}(s: &str, d: usize) {{\n    if d > 0 {{ ring12_{next}(s, d - 1); }}\n"
        ));
        if i == 11 {
            cycle.push_str("    let _ = reqwest::get(s);\n");
        }
        cycle.push_str("}\n");
    }
    cycle.push_str("async fn enter_ring12(Query(q): Query<Params>) { ring12_0(&q.url, 12); }\n");

    // 4. Empty items, weird attributes, deeply nested modules
    let misc = r#"
        mod a { mod b { mod c { mod d {
            pub trait EmptyTrait {}
            pub enum EmptyEnum {}
            pub struct UnitStruct;
            impl EmptyTrait for UnitStruct {}
            pub const ARRAY_CONST: [u8; 32] = [0u8; 32];
            pub fn weird_macros() {
                let _ = concat!("a", "b", "c");
                let _ = stringify!(fn not_real { {{{}}} });
                let _ = option_env!("NONEXISTENT_VAR");
            }
        } } } }
    "#;

    let dir = write_workspace(&[
        ("src/chain.rs", &chain),
        ("src/wide_match.rs", &wide_match),
        ("src/cycle.rs", &cycle),
        ("src/misc.rs", misc),
    ]);

    let path = dir.path().to_path_buf();
    let (prog, rep, elapsed) = std::thread::Builder::new()
        .name("edge-cases-fuzz".into())
        .stack_size(32 * 1024 * 1024)
        .spawn(move || {
            let start = Instant::now();
            let (prog, rep) = analyze_path(&path, false);
            (prog, rep, start.elapsed())
        })
        .expect("spawn 32 MiB stack thread")
        .join()
        .expect("edge-cases thread must not panic");

    assert_eq!(prog.files_parsed, 4);
    assert!(prog.parse_errors.is_empty(), "parse errors: {:?}", prog.parse_errors);
    assert!(elapsed < Duration::from_secs(10), "edge-case analysis took {elapsed:?}");
    assert!(
        rep.findings.iter().any(|f| f.rule == RuleId::Ssrf && f.function.contains("enter_ring6")),
        "6-function mutual recursion cycle must terminate AND detect SSRF: {:?}",
        rep.findings
    );
    assert!(
        !rep.findings.iter().any(|f| f.function.contains("wide_match")),
        "exhaustive 250-arm literal match must have 0 FPs: {:?}",
        rep.findings
    );

    // Ensure SARIF export succeeds cleanly on adversarial workspace
    let sarif = to_sarif(&rep, dir.path());
    assert_eq!(sarif["version"], "2.1.0");
}

#[test]
fn resilience_oversized_source_file_and_adversarial_cargo_tomls() {
    let dir = TempDir::new().expect("tempdir");
    let src_dir = dir.path().join("src");
    std::fs::create_dir_all(&src_dir).expect("mkdir src");

    // 1. Oversized >8.5 MiB `.rs` file (must be skipped cleanly by MAX_SOURCE_FILE_BYTES guard)
    let mut huge = String::with_capacity(9 * 1024 * 1024);
    huge.push_str("// ");
    for _ in 0..(9 * 1024 * 1024 / 64) {
        huge.push_str("0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcde\n");
    }
    std::fs::write(src_dir.join("oversized_9mb.rs"), huge).expect("write oversized file");

    // 2. Adversarial Cargo.toml files: empty, invalid UTF-8 and large 100-entry pinned [patch]
    let sub_empty = dir.path().join("crates/empty_pkg");
    let sub_bin = dir.path().join("crates/bin_pkg");
    let sub_pinned = dir.path().join("crates/pinned_pkg");
    std::fs::create_dir_all(&sub_empty).unwrap();
    std::fs::create_dir_all(&sub_bin).unwrap();
    std::fs::create_dir_all(&sub_pinned).unwrap();
    std::fs::write(sub_empty.join("Cargo.toml"), "").unwrap();
    std::fs::write(sub_bin.join("Cargo.toml"), b"\xff\xfe\x00[package]\x80").unwrap();

    let mut big_patch = String::from(
        "[package]\nname = \"pinned_pkg\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[patch.crates-io]\n",
    );
    for i in 0..100 {
        big_patch.push_str(&format!(
            "crate_{i:03} = {{ git = \"https://github.com/org/crate_{i:03}\", rev = \"0123456789abcdef0123456789abcdef01234567\" }}\n"
        ));
    }
    std::fs::write(sub_pinned.join("Cargo.toml"), big_patch).unwrap();

    // 3. Normal canary `.rs` file alongside the oversized & malformed files
    std::fs::write(
        src_dir.join("canary.rs"),
        r#"
        async fn oversized_ws_canary(Query(q): Query<Params>) {
            let sql = format!("SELECT * FROM t WHERE k = '{}'", q.k);
            let _ = sqlx::raw_sql(&sql);
        }
        "#,
    )
    .unwrap();

    let start = Instant::now();
    let (prog, rep) = analyze_path(dir.path(), false);
    let elapsed = start.elapsed();

    assert!(elapsed < Duration::from_secs(5), "oversized file workspace took {elapsed:?}");
    assert_eq!(prog.files_parsed, 1, "only the normal canary .rs file should be parsed");
    assert_eq!(
        rep.findings.len(),
        1,
        "expected exactly 1 canary SQLi finding and 0 FPs on 100 pinned Cargo patches: {:?}",
        rep.findings
    );
    assert_eq!(rep.findings[0].rule, RuleId::SqlInjection);
}

#[test]
fn rust2024_unicode_inline_format_capture_detects_sqli_and_proves_safe_variant() {
    let src = r#"
        struct ユーザークエリ {
            名前: String,
            数値id: String,
        }

        async fn vuln_unicode_inline_format(Query(q): Query<ユーザークエリ>) {
            let ユーザー入力 = q.名前.clone();
            let sql = format!("SELECT * FROM users WHERE name = '{ユーザー入力}'");
            let _ = sqlx::raw_sql(&sql);
        }

        async fn safe_unicode_inline_format_escaped_and_parsed(Query(q): Query<ユーザークエリ>) -> Result<(), ()> {
            let ユーザー入力 = q.名前.clone();
            let 検証済みid: u64 = q.数値id.parse().map_err(|_| ())?;
            let _literal_only = format!("SELECT * FROM users WHERE tag = '{{ユーザー入力}}' AND id = {検証済みid}");
            let _ = sqlx::raw_sql(&_literal_only);
            Ok(())
        }
    "#;

    let dir = write_workspace(&[("src/lib.rs", src)]);
    let (prog, rep) = analyze_path(dir.path(), false);

    assert_eq!(prog.files_parsed, 1);
    assert!(prog.parse_errors.is_empty(), "parse errors: {:?}", prog.parse_errors);
    assert!(
        rep.findings
            .iter()
            .any(|f| f.rule == RuleId::SqlInjection && f.function.contains("vuln_unicode_inline_format")),
        "expected CWE-89 SQLi via inline Unicode format capture `{{ユーザー入力}}`, got: {:?}",
        rep.findings
    );
    assert!(
        !rep.findings
            .iter()
            .any(|f| f.function.contains("safe_unicode_inline_format_escaped_and_parsed")),
        "FALSE POSITIVE on escaped `{{{{ユーザー入力}}}}` + parsed u64 inline capture: {:?}",
        rep.findings
    );
}

#[test]
fn resilience_1500_deep_nested_ast_never_stack_overflows() {
    let depth = 1500usize;
    let deep_parens = format!(
        "fn deep_parens_1500(x: usize) -> usize {{ {}x{} }}\n",
        "(".repeat(depth),
        ")".repeat(depth)
    );
    let deep_blocks = format!(
        "fn deep_blocks_1500(v: u64) -> u64 {{ {}v{} }}\n",
        "{ ".repeat(depth),
        " }".repeat(depth)
    );
    let mut deep_if = String::from("fn deep_if_1500(flag: bool) -> usize {\n");
    for _ in 0..400 {
        deep_if.push_str("if flag { ");
    }
    deep_if.push('1');
    for _ in 0..400 {
        deep_if.push_str(" } else { 0 }");
    }
    deep_if.push_str("\n}\n");

    let canary = r#"
        async fn deep_ws_canary(Query(q): Query<Params>) {
            let sql = format!("SELECT * FROM t WHERE k = '{}'", q.k);
            let _ = sqlx::raw_sql(&sql);
        }
    "#;

    // 0. 300-deep nested AST (parses cleanly through syn on 8 MiB stack, capped cleanly by MAX_AST_DEPTH = 256)
    let deep_300 = format!(
        "fn deep_300(x: usize) -> usize {{ {}x{} }}\n",
        "{ ".repeat(300),
        " }".repeat(300)
    );
    // String literal with 500 unmatched `{` chars must NOT trigger false delimiter-depth rejection
    let braces_in_str = format!(
        "async fn braces_in_string(Query(q): Query<Params>) {{ let _s = \"{}\"; let sql = format!(\"SELECT * FROM t WHERE x = '{{}}'\", q.k); let _ = sqlx::raw_sql(&sql); }}\n",
        "{".repeat(500)
    );
    let dir_300 = write_workspace(&[("src/deep_300.rs", &deep_300), ("src/str_braces.rs", &braces_in_str)]);
    let (p0, r0) = analyze_path(dir_300.path(), false);
    assert_eq!(p0.files_parsed, 2, "300-deep AST and 500-brace string literal must both parse: {:?}", p0.parse_errors);
    assert!(
        r0.findings.iter().any(|f| f.rule == RuleId::SqlInjection && f.function.contains("braces_in_string")),
        "500-brace string literal file must still detect SQLi: {:?}",
        r0.findings
    );

    // 1. Single-file path (`loaded_files.len() < 8`) with 1,500-deep adversarial file
    let dir_single = write_workspace(&[("src/deep_parens.rs", &deep_parens)]);
    let (p1, _r1) = analyze_path(dir_single.path(), false);
    assert!(
        !p1.parse_errors.is_empty(),
        "1,500-deep adversarial file should record a structured depth-limit diagnostic rather than crashing"
    );

    // 2. Parallel worker-thread path (`loaded_files.len() >= 8`) with 8 MiB worker stacks + MAX_AST_DEPTH
    let dir_parallel = write_workspace(&[
        ("src/f0.rs", &deep_parens),
        ("src/f1.rs", &deep_blocks),
        ("src/f2.rs", &deep_if),
        ("src/f3.rs", "fn a() -> usize { 1 }"),
        ("src/f4.rs", "fn b() -> usize { 2 }"),
        ("src/f5.rs", "fn c() -> usize { 3 }"),
        ("src/f6.rs", "fn d() -> usize { 4 }"),
        ("src/f7.rs", canary),
    ]);
    let (_p2, rep2) = analyze_path(dir_parallel.path(), false);
    assert!(
        rep2.findings
            .iter()
            .any(|f| f.rule == RuleId::SqlInjection && f.function.contains("deep_ws_canary")),
        "canary finding should still be detected alongside 1,500-deep adversarial files: {:?}",
        rep2.findings
    );
}
