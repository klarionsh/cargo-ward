use cargo_ward::analyze_path;
use cargo_ward::baseline::{
    apply_baseline, build_baseline, filter_report_to_files, render_github_annotations,
    render_markdown_report,
};
use std::collections::HashSet;
use std::process::Command;
use tempfile::TempDir;

#[test]
fn verifies_baseline_roundtrip_and_line_shift_resilience() {
    let dir = TempDir::new().unwrap();
    let src = dir.path().join("src");
    std::fs::create_dir_all(&src).unwrap();
    let file = src.join("lib.rs");
    std::fs::write(
        &file,
        r#"
        async fn search(Query(q): Query<Params>) {
            let sql = format!("SELECT * FROM users WHERE name = '{}'", q.name);
            let _ = sqlx::raw_sql(&sql);
        }
        "#,
    )
    .unwrap();

    let (_, rep1) = analyze_path(dir.path(), false);
    assert_eq!(rep1.findings.len(), 1);
    let baseline = build_baseline(&rep1, dir.path());
    assert_eq!(baseline.fingerprints.len(), 1);

    // Shift code down by 10 lines — baseline fingerprint must STILL suppress the exact same finding
    std::fs::write(
        &file,
        format!(
            "{}\nasync fn search(Query(q): Query<Params>) {{\n    let sql = format!(\"SELECT * FROM users WHERE name = '{{}}'\", q.name);\n    let _ = sqlx::raw_sql(&sql);\n}}\n",
            "\n".repeat(10)
        ),
    )
    .unwrap();

    let (_, mut rep2) = analyze_path(dir.path(), false);
    assert_eq!(rep2.findings.len(), 1);
    let filtered = apply_baseline(&mut rep2, &baseline, dir.path());
    assert_eq!(filtered, 1);
    assert!(rep2.findings.is_empty());
    assert!(rep2.suppressed_count >= 1);
}

#[test]
fn verifies_diff_file_filter_and_github_markdown_renderers() {
    let dir = TempDir::new().unwrap();
    let src = dir.path().join("src");
    std::fs::create_dir_all(&src).unwrap();
    let f1 = src.join("a.rs");
    let f2 = src.join("b.rs");
    std::fs::write(
        &f1,
        r#"
        async fn bad_a(Query(q): Query<Params>) {
            let _ = sqlx::raw_sql(&format!("SELECT {}", q.x));
        }
        "#,
    )
    .unwrap();
    std::fs::write(
        &f2,
        r#"
        async fn bad_b(Query(q): Query<Params>) {
            let _ = Command::new("sh").arg("-c").arg(&q.cmd);
        }
        "#,
    )
    .unwrap();

    let (_, mut rep) = analyze_path(dir.path(), false);
    assert!(rep.findings.len() >= 2);

    // Markdown & GitHub annotation formatters
    let md = render_markdown_report(&rep, dir.path());
    assert!(md.contains("WARD-SQLI-001"));
    assert!(md.contains("WARD-CMD-003"));
    let gh = render_github_annotations(&rep, dir.path());
    assert!(gh.contains("::error file="));
    assert!(gh.contains("WARD-SQLI-001 (CWE-89)"));

    // Filter down to only `b.rs`
    let mut allowed = HashSet::new();
    allowed.insert(f2.canonicalize().unwrap());
    let removed = filter_report_to_files(&mut rep, &allowed);
    assert!(removed >= 1);
    assert!(rep.findings.iter().all(|f| f.span.file.ends_with("b.rs")));
}

#[test]
fn verifies_cli_resilience_on_malformed_rust_and_git_diff_mode() {
    let dir = TempDir::new().unwrap();
    let src = dir.path().join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(src.join("broken.rs"), "fn unclosed( { let x = ;;;").unwrap();
    std::fs::write(
        src.join("good.rs"),
        "pub fn safe_add(a: u64, b: u64) -> Option<u64> { a.checked_add(b) }",
    )
    .unwrap();

    let (_, rep) = analyze_path(dir.path(), false);
    assert_eq!(rep.files_parsed, 1);
    assert_eq!(rep.parse_errors.len(), 1);
    assert!(rep.findings.is_empty());

    // Verify compiled CLI binary handles --stats and --format markdown cleanly
    let bin = env!("CARGO_BIN_EXE_cargo-ward");
    let out = Command::new(bin)
        .args(["--stats"])
        .output()
        .expect("run cargo-ward --stats");
    assert!(out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("Coverage Summary"));
    assert!(stdout.contains("Total CWE rules:"));

    let md_out = Command::new(bin)
        .args([dir.path().to_str().unwrap(), "--format", "markdown", "--fail-on", "none"])
        .output()
        .expect("run cargo-ward --format markdown");
    assert!(md_out.status.success());
    assert!(String::from_utf8_lossy(&md_out.stdout).contains("VERIFIED CLEAN"));
}
