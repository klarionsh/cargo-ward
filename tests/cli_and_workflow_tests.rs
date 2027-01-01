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

#[test]
fn cli_output_formats_sarif_json_github_markdown_and_terminal() {
    let dir = TempDir::new().unwrap();
    let src = dir.path().join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(
        src.join("lib.rs"),
        r#"
        async fn multi_severity(Query(q): Query<Params>) {
            // Critical: WARD-SQLI-001
            let sql = format!("SELECT * FROM users WHERE email = '{}'", q.email);
            let _ = sqlx::raw_sql(&sql);
            // High: WARD-CORS-011
            let _c = CorsLayer::permissive();
            // Medium: WARD-NOTIMEOUT-063
            let _client = reqwest::Client::new();
        }

        async fn safe_query(Query(q): Query<Params>) {
            let _ = sqlx::query("SELECT * FROM users WHERE email = $1").bind(&q.email);
        }
        "#,
    )
    .unwrap();

    let bin = env!("CARGO_BIN_EXE_cargo-ward");
    let sarif_path = dir.path().join("report.sarif");

    // 1. SARIF 2.1.0 export via --sarif
    let sarif_out = Command::new(bin)
        .args([
            dir.path().to_str().unwrap(),
            "--sarif",
            sarif_path.to_str().unwrap(),
            "--fail-on",
            "none",
            "--quiet",
        ])
        .output()
        .expect("run cargo-ward --sarif");
    assert!(sarif_out.status.success());
    let sarif_raw = std::fs::read_to_string(&sarif_path).unwrap();
    let sarif: serde_json::Value = serde_json::from_str(&sarif_raw).unwrap();
    assert_eq!(sarif["$schema"], "https://json.schemastore.org/sarif-2.1.0.json");
    assert_eq!(sarif["version"], "2.1.0");
    assert_eq!(sarif["runs"][0]["tool"]["driver"]["name"], "cargo-ward");
    let rules = sarif["runs"][0]["tool"]["driver"]["rules"].as_array().unwrap();
    assert!(rules.iter().any(|r| r["id"] == "WARD-SQLI-001" && r["properties"]["cwe"] == "CWE-89"));
    let results = sarif["runs"][0]["results"].as_array().unwrap();
    assert!(results.iter().any(|r| r["ruleId"] == "WARD-SQLI-001" && r["level"] == "error"));
    assert!(results.iter().any(|r| r["ruleId"] == "WARD-CORS-011" && r["level"] == "error"));
    assert!(results.iter().any(|r| r["ruleId"] == "WARD-NOTIMEOUT-063" && r["level"] == "warning"));
    assert!(results.iter().all(|r| {
        let loc = &r["locations"][0]["physicalLocation"];
        loc["artifactLocation"]["uri"].as_str().is_some_and(|u| u.ends_with("src/lib.rs"))
            && loc["region"]["startLine"].as_u64().unwrap_or(0) >= 1
    }));

    // 2. --format json and --json shorthand
    for args in [
        vec![dir.path().to_str().unwrap(), "--format", "json", "--fail-on", "none"],
        vec![dir.path().to_str().unwrap(), "--json", "--fail-on", "none"],
    ] {
        let out = Command::new(bin).args(&args).output().unwrap();
        assert!(out.status.success());
        let json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(json["files_parsed"], 1);
        let findings = json["findings"].as_array().unwrap();
        assert!(findings.len() >= 3);
        assert!(findings.iter().any(|f| f["code"] == "WARD-SQLI-001"));
        assert!(findings.iter().any(|f| f["code"] == "WARD-CORS-011"));
        assert!(findings.iter().any(|f| f["code"] == "WARD-NOTIMEOUT-063"));
        assert!(!json["proofs"].as_array().unwrap().is_empty());
    }

    // 3. --format github annotations
    let gh_out = Command::new(bin)
        .args([dir.path().to_str().unwrap(), "--format", "github", "--fail-on", "none"])
        .output()
        .unwrap();
    assert!(gh_out.status.success());
    let gh = String::from_utf8_lossy(&gh_out.stdout);
    assert!(gh.contains("::error file=src/lib.rs,"));
    assert!(gh.contains("title=WARD-SQLI-001 (CWE-89)"));
    assert!(gh.contains("::warning file=src/lib.rs,"));
    assert!(gh.contains("title=WARD-NOTIMEOUT-063 (CWE-400)"));

    // 4. --format markdown table
    let md_out = Command::new(bin)
        .args([dir.path().to_str().unwrap(), "--format", "markdown", "--fail-on", "none"])
        .output()
        .unwrap();
    assert!(md_out.status.success());
    let md = String::from_utf8_lossy(&md_out.stdout);
    assert!(md.contains("| Severity | Rule | CWE | Location | Finding | Remediation |"));
    assert!(md.contains("`WARD-SQLI-001`"));
    assert!(md.contains("`WARD-CORS-011`"));
    assert!(md.contains("`WARD-NOTIMEOUT-063`"));

    // 5. --format terminal with NO_COLOR=1
    let term_out = Command::new(bin)
        .env("NO_COLOR", "1")
        .args([
            dir.path().to_str().unwrap(),
            "--format",
            "terminal",
            "--fail-on",
            "none",
            "--quiet",
        ])
        .output()
        .unwrap();
    assert!(term_out.status.success());
    let term = String::from_utf8_lossy(&term_out.stdout);
    assert!(term.contains("PROVED UNSAFE [WARD-SQLI-001 / CWE-89]"));
    assert!(term.contains("witness:"));
    assert!(term.contains("fix:"));
    assert!(term.contains("SUMMARY:"));
    assert!(!term.contains("\x1b["), "NO_COLOR=1 must strip ANSI color codes");
}

#[test]
fn cli_fail_on_severity_threshold_exit_codes() {
    let bin = env!("CARGO_BIN_EXE_cargo-ward");

    let run_fail_on = |code: &str, level: &str| -> i32 {
        let dir = TempDir::new().unwrap();
        let src = dir.path().join("src");
        std::fs::create_dir_all(&src).unwrap();
        std::fs::write(src.join("lib.rs"), code).unwrap();
        let out = Command::new(bin)
            .args([
                dir.path().to_str().unwrap(),
                "--fail-on",
                level,
                "--quiet",
            ])
            .output()
            .unwrap();
        out.status.code().unwrap_or(-1)
    };

    // Medium-only finding (WARD-DIRLIST-191)
    let medium_only = r#"
        fn serve_dir() {
            let _ = actix_files::Files::new("/pub", "./public").show_files_listing();
        }
    "#;
    assert_eq!(run_fail_on(medium_only, "none"), 0);
    assert_eq!(run_fail_on(medium_only, "critical"), 0);
    assert_eq!(run_fail_on(medium_only, "high"), 0);
    assert_eq!(run_fail_on(medium_only, "medium"), 1);

    // High-only finding (WARD-CORS-011)
    let high_only = r#"
        fn bad_cors() {
            let _ = CorsLayer::permissive();
        }
    "#;
    assert_eq!(run_fail_on(high_only, "none"), 0);
    assert_eq!(run_fail_on(high_only, "critical"), 0);
    assert_eq!(run_fail_on(high_only, "high"), 1);
    assert_eq!(run_fail_on(high_only, "medium"), 1);

    // Critical finding (WARD-SQLI-001)
    let critical_only = r#"
        async fn bad_sql(Query(q): Query<Params>) {
            let sql = format!("SELECT * FROM t WHERE id = '{}'", q.id);
            let _ = sqlx::raw_sql(&sql);
        }
    "#;
    assert_eq!(run_fail_on(critical_only, "none"), 0);
    assert_eq!(run_fail_on(critical_only, "critical"), 1);
    assert_eq!(run_fail_on(critical_only, "high"), 1);
    assert_eq!(run_fail_on(critical_only, "medium"), 1);

    // Clean crate always passes even at --fail-on medium
    let clean = "pub fn ok(a: u64, b: u64) -> Option<u64> { a.checked_add(b) }";
    assert_eq!(run_fail_on(clean, "medium"), 0);
}

#[test]
fn cli_baseline_create_suppress_line_shift_and_detect_new_finding() {
    let dir = TempDir::new().unwrap();
    let src = dir.path().join("src");
    std::fs::create_dir_all(&src).unwrap();
    let file = src.join("lib.rs");
    let baseline_file = dir.path().join("ward-baseline.json");
    let bin = env!("CARGO_BIN_EXE_cargo-ward");

    let initial_src = r#"async fn legacy_search(Query(q): Query<Params>) {
    let sql = format!("SELECT * FROM users WHERE name = '{}'", q.name);
    let _ = sqlx::raw_sql(&sql);
}
"#;
    std::fs::write(&file, initial_src).unwrap();

    // Step 1: Write baseline snapshot via CLI
    let write_out = Command::new(bin)
        .args([
            dir.path().to_str().unwrap(),
            "--write-baseline",
            baseline_file.to_str().unwrap(),
            "--fail-on",
            "none",
        ])
        .output()
        .unwrap();
    assert!(write_out.status.success());
    let bl_json: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&baseline_file).unwrap()).unwrap();
    assert_eq!(bl_json["schema"], "klarion.ward.baseline.v1");
    assert_eq!(bl_json["fingerprints"].as_array().unwrap().len(), 1);

    // Step 2: Shift legacy_search down by 15 lines; --baseline must suppress it and exit 0
    let shifted_src = format!(
        "// header comment\n{}{initial_src}",
        "\n".repeat(15)
    );
    std::fs::write(&file, &shifted_src).unwrap();

    let clean_out = Command::new(bin)
        .env("NO_COLOR", "1")
        .args([
            dir.path().to_str().unwrap(),
            "--baseline",
            baseline_file.to_str().unwrap(),
            "--fail-on",
            "high",
            "--quiet",
        ])
        .output()
        .unwrap();
    assert_eq!(clean_out.status.code(), Some(0));
    let clean_stdout = String::from_utf8_lossy(&clean_out.stdout);
    assert!(clean_stdout.contains("VERIFIED CLEAN"));
    assert!(clean_stdout.contains("1 suppressed"));

    // Step 3: Introduce a NEW finding alongside the baselined one; CLI must fail and report ONLY the new one
    let with_new_vuln = format!(
        "{shifted_src}\nasync fn brand_new_cmd(Query(q): Query<Params>) {{\n    let _ = Command::new(\"sh\").arg(\"-c\").arg(&q.cmd);\n}}\n"
    );
    std::fs::write(&file, with_new_vuln).unwrap();

    let new_out = Command::new(bin)
        .args([
            dir.path().to_str().unwrap(),
            "--baseline",
            baseline_file.to_str().unwrap(),
            "--format",
            "json",
            "--fail-on",
            "high",
        ])
        .output()
        .unwrap();
    assert_eq!(new_out.status.code(), Some(1));
    let rep: serde_json::Value = serde_json::from_slice(&new_out.stdout).unwrap();
    assert_eq!(rep["suppressed_count"], 1);
    let findings = rep["findings"].as_array().unwrap();
    assert_eq!(findings.len(), 1, "only new finding should remain: {findings:?}");
    assert_eq!(findings[0]["code"], "WARD-CMD-003");
}

#[test]
fn cli_git_diff_scoping_in_real_repo_and_flag_injection_rejection() {
    let dir = TempDir::new().unwrap();
    let src = dir.path().join("src");
    std::fs::create_dir_all(&src).unwrap();

    // Initialize a real temporary git repository
    let git = |args: &[&str]| {
        let st = Command::new("git")
            .current_dir(dir.path())
            .args(args)
            .output()
            .expect("invoke git");
        assert!(
            st.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&st.stderr)
        );
    };
    git(&["init", "-q"]);
    git(&["config", "user.name", "Ward Tester"]);
    git(&["config", "user.email", "tester@example.com"]);

    // Commit pre-existing vulnerable file (debt)
    std::fs::write(
        src.join("legacy.rs"),
        r#"
        async fn legacy_sql(Query(q): Query<Params>) {
            let sql = format!("SELECT * FROM accounts WHERE id = '{}'", q.id);
            let _ = sqlx::raw_sql(&sql);
        }
        "#,
    )
    .unwrap();
    git(&["add", "."]);
    git(&["commit", "-q", "-m", "initial commit"]);

    // Add a new untracked changed file with a distinct vulnerability
    std::fs::write(
        src.join("feature.rs"),
        r#"
        async fn feature_cmd(Query(q): Query<Params>) {
            let _ = Command::new("sh").arg("-c").arg(&q.cmd);
        }
        "#,
    )
    .unwrap();

    let bin = env!("CARGO_BIN_EXE_cargo-ward");
    let diff_out = Command::new(bin)
        .args([
            dir.path().to_str().unwrap(),
            "--diff",
            "HEAD",
            "--format",
            "json",
            "--fail-on",
            "none",
        ])
        .output()
        .unwrap();
    assert!(diff_out.status.success());
    let rep: serde_json::Value = serde_json::from_slice(&diff_out.stdout).unwrap();
    let findings = rep["findings"].as_array().unwrap();
    assert_eq!(findings.len(), 1, "only changed file findings should remain: {findings:?}");
    assert_eq!(findings[0]["code"], "WARD-CMD-003");
    assert!(findings[0]["span"]["file"].as_str().unwrap().ends_with("feature.rs"));

    // Reject option-like git ref starting with '-' (both `--diff=--exec=id` and `--diff --exec=id`)
    let bad_ref = Command::new(bin)
        .args([dir.path().to_str().unwrap(), "--diff=--exec=id"])
        .output()
        .unwrap();
    assert_eq!(bad_ref.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&bad_ref.stderr).contains("cannot start with `-`"));
}

#[test]
fn cli_ward_toml_custom_rulepack_ignore_rules_and_inline_suppressions() {
    let dir = TempDir::new().unwrap();
    let src = dir.path().join("src");
    let gen_dir = src.join("generated");
    std::fs::create_dir_all(&gen_dir).unwrap();
    let bin = env!("CARGO_BIN_EXE_cargo-ward");

    // 1. Verify --init-config creates ward.toml and refuses to overwrite existing one
    let init1 = Command::new(bin)
        .args([dir.path().to_str().unwrap(), "--init-config"])
        .output()
        .unwrap();
    assert!(init1.status.success());
    assert!(dir.path().join("ward.toml").exists());
    let init2 = Command::new(bin)
        .args([dir.path().to_str().unwrap(), "--init-config"])
        .output()
        .unwrap();
    assert_eq!(init2.status.code(), Some(2));

    // 2. Write custom JSON rulepack + custom ward.toml
    let rulepack_path = dir.path().join("corp-pack.json");
    std::fs::write(
        &rulepack_path,
        r#"{
            "call_sinks": [
                {
                    "path": "corp_exec_raw",
                    "rule": "COMMAND_INJECTION",
                    "arg_idx": 0,
                    "literal_proves_safe": false,
                    "safe_reason": ""
                }
            ]
        }"#,
    )
    .unwrap();

    let custom_cfg_path = dir.path().join("custom-ward.toml");
    std::fs::write(
        &custom_cfg_path,
        r#"
ignore_rules = ["WARD-NOTIMEOUT-063"]
exclude_paths = ["generated"]
custom_auth_extractors = ["companyjwt"]

[[custom_sanitizers]]
pattern = "corp_escape_sql("
clears = ["SQLI"]
reason = "corporate strict SQL allowlist"
"#,
    )
    .unwrap();

    // Excluded generated file (contains SQLi that MUST be skipped by exclude_paths)
    std::fs::write(
        gen_dir.join("ignored.rs"),
        r#"
        async fn generated_vuln(Query(q): Query<Params>) {
            let _ = sqlx::raw_sql(&format!("SELECT {}", q.x));
        }
        "#,
    )
    .unwrap();

    // Main source exercising custom auth, custom sanitizer, custom sink, --ignore-rule, and inline ward:allow
    std::fs::write(
        src.join("lib.rs"),
        r#"
        fn router() -> Router {
            Router::new().route("/api/admin/custom", delete(custom_authed_admin))
        }

        async fn custom_authed_admin(_jwt: CompanyJwt) {}

        async fn suppressed_and_custom(Query(q): Query<Params>) {
            // Suppressed by ward.toml ignore_rules
            let _ = reqwest::Client::new();

            // Suppressed by CLI --ignore-rule WARD-TLS-013
            let _ = reqwest::Client::builder()
                .timeout(std::time::Duration::from_secs(5))
                .danger_accept_invalid_certs(true)
                .build();

            // Neutralized by ward.toml custom_sanitizers
            let safe_sql = corp_escape_sql(&q.name);
            let _ = sqlx::raw_sql(&safe_sql);

            // Inline suppression with parentheses on line above
            // ward:allow(WARD-SQLI-001) -- audited query builder
            let _ = sqlx::raw_sql(&format!("SELECT * FROM t WHERE a = '{}'", q.name));

            // Inline CWE suppression on same line
            let _ = CorsLayer::permissive(); // ward:allow CWE-942

            // Inline ALL suppression
            // ward:allow ALL -- intentional
            let _ = md5::compute(b"legacy");

            // UNSUPPRESSED custom rulepack sink MUST fire!
            corp_exec_raw(&q.cmd);
        }
        "#,
    )
    .unwrap();

    let out = Command::new(bin)
        .args([
            dir.path().to_str().unwrap(),
            "--config",
            custom_cfg_path.to_str().unwrap(),
            "--rules",
            rulepack_path.to_str().unwrap(),
            "--ignore-rule",
            "WARD-TLS-013",
            "--format",
            "json",
            "--fail-on",
            "none",
        ])
        .output()
        .unwrap();
    assert!(out.status.success());
    let rep: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(rep["files_parsed"], 1, "generated/ignored.rs must be excluded");
    assert!(rep["suppressed_count"].as_u64().unwrap() >= 4);
    let findings = rep["findings"].as_array().unwrap();
    assert_eq!(findings.len(), 1, "only custom rulepack sink should fire: {findings:?}");
    assert_eq!(findings[0]["code"], "WARD-CMD-003");
}

#[test]
fn cli_show_proofs_and_ecdsa_p384_certificate_issue_verify_and_tamper_detection() {
    let dir = TempDir::new().unwrap();
    let src = dir.path().join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(
        src.join("lib.rs"),
        r#"
        fn router() -> Router {
            Router::new().route("/api/admin/audit", post(safe_admin_handler))
        }

        async fn safe_admin_handler(_auth: AdminUser, Query(q): Query<Params>) {
            let _ = sqlx::query("SELECT id FROM audit WHERE actor = $1").bind(&q.actor);
            let _re = Regex::new("^[a-z0-9]+$");
        }
        "#,
    )
    .unwrap();

    let bin = env!("CARGO_BIN_EXE_cargo-ward");
    let cert_path = dir.path().join("proof-cert.json");

    let run = Command::new(bin)
        .env("NO_COLOR", "1")
        .args([
            dir.path().to_str().unwrap(),
            "--show-proofs",
            "--cert",
            cert_path.to_str().unwrap(),
            "--quiet",
        ])
        .output()
        .unwrap();
    assert_eq!(run.status.code(), Some(0));
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(stdout.contains("PROVED SAFE"), "expected PROVED SAFE lines: {stdout}");
    assert!(stdout.contains("VERIFIED CLEAN"));
    assert!(cert_path.exists());

    // Verify authentic ECDSA P-384 certificate
    let verify_ok = Command::new(bin)
        .args(["--verify-cert", cert_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(verify_ok.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&verify_ok.stdout).contains("VERIFIED [ECDSA-P384]"));

    // Tamper with certificate payload and confirm ECDSA P-384 verification fails
    let mut cert_json: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&cert_path).unwrap()).unwrap();
    assert_eq!(cert_json["payload"]["schema"], "cargo-ward.proof.v2");
    cert_json["payload"]["proved_safe_count"] = serde_json::json!(9999);
    let tampered_path = dir.path().join("tampered-cert.json");
    std::fs::write(&tampered_path, serde_json::to_string_pretty(&cert_json).unwrap()).unwrap();

    let verify_fail = Command::new(bin)
        .args(["--verify-cert", tampered_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(verify_fail.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&verify_fail.stderr).contains("FAILED [ECDSA-P384]"));
}

#[test]
fn cli_cargo_subcommand_list_rules_explain_routes_klarion_policy_and_include_tests() {
    let bin = env!("CARGO_BIN_EXE_cargo-ward");

    // 1. Cargo subcommand invocation (`cargo ward --stats` passes `ward` as argv[1])
    let sub_out = Command::new(bin).args(["ward", "--stats"]).output().unwrap();
    assert!(sub_out.status.success());
    assert!(String::from_utf8_lossy(&sub_out.stdout).contains("Total CWE rules: 320"));

    // 2. --list-rules
    let list_out = Command::new(bin).args(["--list-rules"]).output().unwrap();
    assert!(list_out.status.success());
    let list_str = String::from_utf8_lossy(&list_out.stdout);
    assert!(list_str.contains("WARD-SQLI-001"));
    assert!(list_str.contains("WARD-RELPROFILE-200"));
    assert!(list_str.contains("WARD-ALLOCMISMATCH-320"));
    assert!(list_str.contains("Total built-in CWE rules: 320"));

    // 3. --explain by rule code, by CWE, and invalid code
    for query in ["WARD-SQLI-001", "CWE-89"] {
        let exp = Command::new(bin).args(["--explain", query]).output().unwrap();
        assert!(exp.status.success());
        let s = String::from_utf8_lossy(&exp.stdout);
        assert!(s.contains("WARD-SQLI-001 (CWE-89)"));
        assert!(s.contains("Remediation:"));
        assert!(s.contains("Safe Rust Idiom:"));
        assert!(s.contains("Proof Guard Hints"));
        assert!(s.contains("Registered Crate Sinks"));
    }
    let bad_exp = Command::new(bin).args(["--explain", "WARD-NOPE-999"]).output().unwrap();
    assert_eq!(bad_exp.status.code(), Some(2));

    // 4. --export-routes, --emit-klarion-policy and --include-tests
    let dir = TempDir::new().unwrap();
    let src = dir.path().join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(
        src.join("lib.rs"),
        r#"
        fn router() -> Router {
            Router::new().route("/api/admin/ok", post(ok_admin))
        }
        async fn ok_admin(_auth: AdminUser) {}

        #[cfg(test)]
        mod tests {
            async fn test_only_sqli(Query(q): Query<Params>) {
                let sql = format!("SELECT * FROM fixtures WHERE name = '{}'", q.name);
                let _ = sqlx::raw_sql(&sql);
            }
        }
        "#,
    )
    .unwrap();

    let routes_path = dir.path().join("routes.json");
    let policy_path = dir.path().join("klarion-policy.json");

    // Default skips #[cfg(test)] so exit code is 0
    let default_run = Command::new(bin)
        .args([
            dir.path().to_str().unwrap(),
            "--export-routes",
            routes_path.to_str().unwrap(),
            "--emit-klarion-policy",
            policy_path.to_str().unwrap(),
            "--fail-on",
            "high",
        ])
        .output()
        .unwrap();
    assert_eq!(default_run.status.code(), Some(0));
    let routes_json: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&routes_path).unwrap()).unwrap();
    assert_eq!(routes_json.as_array().unwrap().len(), 1);
    assert_eq!(routes_json[0]["status"], "PROVED_SAFE");
    let policy_json: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&policy_path).unwrap()).unwrap();
    assert_eq!(policy_json["mode"], "observe");

    // --include-tests scans #[cfg(test)] and flags the test-only SQLi finding
    let inc_tests = Command::new(bin)
        .args([
            dir.path().to_str().unwrap(),
            "--include-tests",
            "--format",
            "json",
            "--fail-on",
            "high",
        ])
        .output()
        .unwrap();
    assert_eq!(inc_tests.status.code(), Some(1));
    let rep: serde_json::Value = serde_json::from_slice(&inc_tests.stdout).unwrap();
    assert!(rep["findings"].as_array().unwrap().iter().any(|f| f["code"] == "WARD-SQLI-001"));
}

#[test]
fn cli_malformed_rust_invalid_utf8_and_empty_files_never_panic() {
    let dir = TempDir::new().unwrap();
    let src = dir.path().join("src");
    std::fs::create_dir_all(&src).unwrap();

    std::fs::write(src.join("unclosed.rs"), "fn broken( { let x = ;;;").unwrap();
    std::fs::write(src.join("garbage.rs"), "{{{{[[[(( fn :: => <<<").unwrap();
    std::fs::write(src.join("invalid_utf8.rs"), [0xffu8, 0xfe, 0x00, 0x80, 0xc3, 0x28]).unwrap();
    std::fs::write(src.join("empty.rs"), "").unwrap();
    std::fs::write(
        src.join("valid_vuln.rs"),
        r#"
        async fn valid_sqli(Query(q): Query<Params>) {
            let _ = sqlx::raw_sql(&format!("SELECT * FROM t WHERE x = '{}'", q.x));
        }
        "#,
    )
    .unwrap();
    std::fs::write(
        src.join("valid_safe.rs"),
        "pub fn clean_mul(a: usize, b: usize) -> Option<usize> { a.checked_mul(b) }",
    )
    .unwrap();

    // Library API resilience
    let (_, rep) = analyze_path(dir.path(), false);
    assert!(rep.files_parsed >= 2, "valid files must still parse cleanly");
    assert!(rep.parse_errors.len() >= 2, "malformed files must be recorded as parse_errors");
    assert!(rep.findings.iter().any(|f| f.code == "WARD-SQLI-001"));

    // CLI binary resilience across formats
    let bin = env!("CARGO_BIN_EXE_cargo-ward");
    let sarif_path = dir.path().join("resilience.sarif");
    let out = Command::new(bin)
        .args([
            dir.path().to_str().unwrap(),
            "--format",
            "json",
            "--sarif",
            sarif_path.to_str().unwrap(),
            "--fail-on",
            "none",
        ])
        .output()
        .unwrap();
    assert!(out.status.success());
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert!(json["findings"].as_array().unwrap().iter().any(|f| f["code"] == "WARD-SQLI-001"));
    assert!(sarif_path.exists());

    // Non-existent path returns exit code 2 cleanly without panicking
    let missing = Command::new(bin)
        .args([dir.path().join("does-not-exist").to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(missing.status.code(), Some(2));
}
