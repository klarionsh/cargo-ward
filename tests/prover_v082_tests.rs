//! Comprehensive v0.8.2 verification suite for `cargo-ward`'s deepened prover,
//! interprocedural fixpoint engine, combinator/struct/tuple/receiver taint,
//! dominating-guard refinements, CFG post-dominators, rich SARIF 2.1.0 and `--explain`.

use cargo_ward::analyze_path;
use cargo_ward::cfg::FunctionCfg;
use cargo_ward::ir::{BasicBlock, EdgeKind, FunctionIr, RuleId, SourceSpan};
use cargo_ward::prover::VerificationReport;
use cargo_ward::sarif::to_sarif;
use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::TempDir;

fn analyze_snippet(code: &str) -> VerificationReport {
    let dir = TempDir::new().unwrap();
    let src = dir.path().join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(src.join("lib.rs"), code).unwrap();
    analyze_path(dir.path(), false).1
}

fn has_finding(rep: &VerificationReport, fn_name: &str, rule: RuleId) -> bool {
    rep.findings
        .iter()
        .any(|f| f.rule == rule && (f.function == fn_name || f.function.ends_with(&format!("::{fn_name}"))))
}

fn findings_in(rep: &VerificationReport, fn_name: &str) -> Vec<(&'static str, String)> {
    rep.findings
        .iter()
        .filter(|f| f.function == fn_name || f.function.ends_with(&format!("::{fn_name}")))
        .map(|f| (f.rule.code(), f.detail.clone()))
        .collect()
}

fn has_proof(rep: &VerificationReport, fn_name: &str, rule: RuleId) -> bool {
    rep.proofs
        .iter()
        .any(|p| p.rule == rule && (p.function == fn_name || p.function.ends_with(&format!("::{fn_name}"))))
}

#[test]
fn proves_combinator_try_lock_guard_and_tokio_spawn_taint_propagation() {
    let code = r#"
        use std::sync::{Arc, Mutex, RwLock};

        async fn vuln_option_map_closure(Query(q): Query<Params>) {
            let opt = Some(q.name.clone());
            opt.map(|s| {
                let sql = format!("SELECT * FROM users WHERE name = '{s}'");
                let _ = sqlx::raw_sql(&sql);
            });
        }

        async fn vuln_and_then_unwrap_or_default(Query(q): Query<Params>) {
            let sql = Some(q.name.clone())
                .and_then(|s| Some(format!("SELECT * FROM users WHERE name = '{s}'")))
                .unwrap_or_default();
            let _ = sqlx::raw_sql(&sql);
        }

        async fn vuln_unwrap_or_else_tainted_fallback(Query(q): Query<Params>) {
            let base: Option<String> = None;
            let val = base.unwrap_or_else(|| q.fallback.clone());
            let sql = format!("SELECT * FROM users WHERE name = '{val}'");
            let _ = sqlx::raw_sql(&sql);
        }

        async fn vuln_sanitized_receiver_tainted_fallback(Query(q): Query<Params>) {
            let val = q.id.parse::<u64>()
                .ok()
                .map(|n| n.to_string())
                .unwrap_or(q.fallback.clone());
            let sql = format!("SELECT * FROM users WHERE id = '{val}'");
            let _ = sqlx::raw_sql(&sql);
        }

        async fn vuln_ok_or_context_try(Query(q): Query<Params>) -> Result<(), String> {
            let opt = Some(q.name.clone());
            let v = opt.ok_or("missing").context("no name")?;
            let sql = format!("SELECT * FROM users WHERE name = '{v}'");
            let _ = sqlx::raw_sql(&sql);
            Ok(())
        }

        async fn vuln_if_let_and_match_some(Query(q): Query<Params>) {
            let opt = Some(q.name.clone());
            if let Some(val) = opt {
                let _ = sqlx::raw_sql(&format!("SELECT * FROM a WHERE x = '{val}'"));
            }
        }

        async fn vuln_arc_mutex_and_rwlock_guard(Query(q): Query<Params>) {
            let shared = Arc::new(Mutex::new(String::new()));
            let cloned = Arc::clone(&shared);
            {
                let mut g = cloned.lock().unwrap();
                *g = q.name.clone();
            }
            let read_back = shared.lock().unwrap().clone();
            let _ = sqlx::raw_sql(&format!("SELECT * FROM u WHERE x = '{read_back}'"));

            let rw = Arc::new(RwLock::new(String::new()));
            rw.write().unwrap().push_str(&q.extra);
            let rw_val = rw.read().unwrap().clone();
            let _ = sqlx::raw_sql(&format!("SELECT * FROM v WHERE y = '{rw_val}'"));
        }

        async fn vuln_tokio_spawn_and_return_isolation(Query(q): Query<Params>, flag: bool) {
            let captured = q.name.clone();
            tokio::spawn(async move {
                if flag {
                    return;
                }
                let _ = sqlx::raw_sql(&format!("SELECT * FROM bg WHERE n = '{captured}'"));
                return;
            });
            // Must remain reachable even though spawned async block ends with `return;`!
            let _ = sqlx::raw_sql(&format!("SELECT * FROM after WHERE n = '{}'", q.after));
        }

        async fn vuln_tokio_spawn_and_spawn_blocking_join_value(Query(q): Query<Params>) {
            let a = q.name.clone();
            let handle = tokio::spawn(async move { a });
            let out1 = handle.await.unwrap();
            let _ = sqlx::raw_sql(&format!("SELECT * FROM t1 WHERE c = '{out1}'"));

            let b = q.other.clone();
            let out2 = tokio::task::spawn_blocking(move || b).await.unwrap();
            let _ = sqlx::raw_sql(&format!("SELECT * FROM t2 WHERE c = '{out2}'"));
        }

        async fn safe_parsed_option_map(Query(q): Query<Params>) {
            q.id.parse::<u64>().ok().map(|id| {
                let sql = format!("SELECT * FROM users WHERE id = {id}");
                let _ = sqlx::raw_sql(&sql);
            });
        }

        async fn safe_parsed_unwrap_or_literal(Query(q): Query<Params>) {
            let id = q.id.parse::<u64>().unwrap_or(0);
            let sql = format!("SELECT * FROM users WHERE id = {id}");
            let _ = sqlx::raw_sql(&sql);
        }
    "#;

    let rep = analyze_snippet(code);
    for fn_name in [
        "vuln_option_map_closure",
        "vuln_and_then_unwrap_or_default",
        "vuln_unwrap_or_else_tainted_fallback",
        "vuln_sanitized_receiver_tainted_fallback",
        "vuln_ok_or_context_try",
        "vuln_if_let_and_match_some",
        "vuln_arc_mutex_and_rwlock_guard",
        "vuln_tokio_spawn_and_return_isolation",
        "vuln_tokio_spawn_and_spawn_blocking_join_value",
    ] {
        assert!(
            has_finding(&rep, fn_name, RuleId::SqlInjection),
            "expected SQLi in `{fn_name}`, got: {:?}",
            findings_in(&rep, fn_name)
        );
    }

    // Verify early-return inside `tokio::spawn` didn't drop the post-spawn finding (should have 2 SQLi findings!)
    let spawn_hits = rep
        .findings
        .iter()
        .filter(|f| f.function.ends_with("vuln_tokio_spawn_and_return_isolation") && f.rule == RuleId::SqlInjection)
        .count();
    assert_eq!(spawn_hits, 2, "expected BOTH inside-spawn and after-spawn SQLi findings");

    let join_hits = rep
        .findings
        .iter()
        .filter(|f| f.function.ends_with("vuln_tokio_spawn_and_spawn_blocking_join_value") && f.rule == RuleId::SqlInjection)
        .count();
    assert_eq!(join_hits, 2, "expected BOTH tokio::spawn and spawn_blocking return-value SQLi findings");

    // Verify safe combinator chains produce 0 FPs and emit proved-safe certificates!
    assert!(
        findings_in(&rep, "safe_parsed_option_map").is_empty(),
        "FP in safe_parsed_option_map: {:?}",
        findings_in(&rep, "safe_parsed_option_map")
    );
    assert!(has_proof(&rep, "safe_parsed_option_map", RuleId::SqlInjection));
    assert!(
        findings_in(&rep, "safe_parsed_unwrap_or_literal").is_empty(),
        "FP in safe_parsed_unwrap_or_literal: {:?}",
        findings_in(&rep, "safe_parsed_unwrap_or_literal")
    );
    assert!(has_proof(&rep, "safe_parsed_unwrap_or_literal", RuleId::SqlInjection));
}

#[test]
fn proves_struct_tuple_field_and_method_receiver_precision() {
    let code = r#"
        use std::sync::{Arc, Mutex};

        struct QueryReq {
            sql: String,
            safe_table: String,
        }

        impl QueryReq {
            fn run(&self) {
                let _ = sqlx::raw_sql(&self.sql);
            }

            fn run_safe_field(&self) {
                let _ = sqlx::raw_sql(&self.safe_table);
            }
        }

        fn exec_req_sql(r: &QueryReq) {
            let _ = sqlx::raw_sql(&r.sql);
        }

        async fn vuln_struct_field_read(Query(q): Query<Params>) {
            let req = QueryReq {
                sql: q.filter.clone(),
                safe_table: "users".to_string(),
            };
            let _ = sqlx::raw_sql(&req.sql);
        }

        async fn safe_struct_unrelated_field(Query(q): Query<Params>) {
            let req = QueryReq {
                sql: q.filter.clone(),
                safe_table: "users".to_string(),
            };
            let _ = sqlx::raw_sql(&req.safe_table);
        }

        async fn vuln_tuple_field_0(Query(q): Query<Params>) {
            let pair = (q.filter.clone(), "SELECT 1");
            let _ = sqlx::raw_sql(&pair.0);
        }

        async fn safe_tuple_field_1(Query(q): Query<Params>) {
            let pair = (q.filter.clone(), "SELECT 1");
            let _ = sqlx::raw_sql(pair.1);
        }

        async fn safe_struct_and_tuple_destructuring(Query(q): Query<Params>) {
            let req = QueryReq {
                sql: q.filter.clone(),
                safe_table: "users".to_string(),
            };
            let QueryReq { sql: _tainted, safe_table } = req;
            let _ = sqlx::raw_sql(&safe_table);

            let pair = (q.filter.clone(), "SELECT 1");
            let (_bad, good) = pair;
            let _ = sqlx::raw_sql(good);
        }

        async fn safe_field_strong_update(Query(q): Query<Params>) {
            let mut req = QueryReq {
                sql: q.filter.clone(),
                safe_table: "users".to_string(),
            };
            req.sql = "SELECT 1".to_string();
            let _ = sqlx::raw_sql(&req.sql);
        }

        async fn vuln_method_receiver_tainted_field(Query(q): Query<Params>) {
            let req = QueryReq {
                sql: q.filter.clone(),
                safe_table: "users".to_string(),
            };
            req.run();
        }

        async fn safe_method_receiver_clean_field(Query(q): Query<Params>) {
            let req = QueryReq {
                sql: q.filter.clone(),
                safe_table: "users".to_string(),
            };
            req.run_safe_field();
        }

        async fn vuln_interproc_struct_field(Query(q): Query<Params>) {
            let req = QueryReq {
                sql: q.filter.clone(),
                safe_table: "users".to_string(),
            };
            exec_req_sql(&req);
        }

        async fn safe_interproc_struct_unrelated_field(Query(q): Query<Params>) {
            let req = QueryReq {
                sql: "SELECT 1".to_string(),
                safe_table: q.filter.clone(),
            };
            exec_req_sql(&req);
        }

        async fn vuln_mutex_struct_field_write(Query(q): Query<Params>) {
            let shared = Arc::new(Mutex::new(QueryReq {
                sql: String::new(),
                safe_table: "users".to_string(),
            }));
            {
                let mut g = shared.lock().unwrap();
                g.sql = q.filter.clone();
            }
            let snap = shared.lock().unwrap();
            let _ = sqlx::raw_sql(&snap.sql);
        }

        async fn safe_mutex_struct_unrelated_field(Query(q): Query<Params>) {
            let shared = Arc::new(Mutex::new(QueryReq {
                sql: String::new(),
                safe_table: "users".to_string(),
            }));
            {
                let mut g = shared.lock().unwrap_or_else(|e| e.into_inner());
                g.sql = q.filter.clone();
            }
            let snap = shared.lock().unwrap_or_else(|e| e.into_inner());
            let _ = sqlx::raw_sql(&snap.safe_table);
        }

        async fn vuln_struct_update_keeps_tainted_field(Query(q): Query<Params>) {
            let req = QueryReq {
                sql: q.filter.clone(),
                safe_table: "users".to_string(),
            };
            let req2 = QueryReq {
                safe_table: "orders".to_string(),
                ..req
            };
            let _ = sqlx::raw_sql(&req2.sql);
        }

        async fn safe_struct_update_overwritten_field(Query(q): Query<Params>) {
            let req = QueryReq {
                sql: q.filter.clone(),
                safe_table: "users".to_string(),
            };
            let req2 = QueryReq {
                sql: "SELECT 1".to_string(),
                ..req
            };
            let _ = sqlx::raw_sql(&req2.sql);
            let _ = sqlx::raw_sql(&req2.safe_table);
        }
    "#;

    let rep = analyze_snippet(code);
    for vuln_fn in [
        "vuln_struct_field_read",
        "vuln_tuple_field_0",
        "vuln_method_receiver_tainted_field",
        "vuln_interproc_struct_field",
        "vuln_mutex_struct_field_write",
        "vuln_struct_update_keeps_tainted_field",
    ] {
        assert!(
            has_finding(&rep, vuln_fn, RuleId::SqlInjection),
            "expected SQLi in `{vuln_fn}`, got: {:?}",
            findings_in(&rep, vuln_fn)
        );
    }

    for safe_fn in [
        "safe_struct_unrelated_field",
        "safe_tuple_field_1",
        "safe_struct_and_tuple_destructuring",
        "safe_field_strong_update",
        "safe_method_receiver_clean_field",
        "safe_interproc_struct_unrelated_field",
        "safe_mutex_struct_unrelated_field",
        "safe_struct_update_overwritten_field",
    ] {
        assert!(
            findings_in(&rep, safe_fn).is_empty(),
            "FALSE POSITIVE in `{safe_fn}`: {:?}",
            findings_in(&rep, safe_fn)
        );
    }
}

#[test]
fn proves_stronger_dominating_guard_refinements_and_rejects_weak_guards() {
    let code = r#"
        use std::path::{Component, Path, PathBuf};
        use regex::Regex;
        use subtle::{Choice, ConstantTimeEq};

        static ANCHORED_IDENT_RE: LazyLock<Regex> =
            LazyLock::new(|| Regex::new(r"^[a-zA-Z0-9_-]{1,32}$").unwrap());
        static UNANCHORED_RE: LazyLock<Regex> =
            LazyLock::new(|| Regex::new(r"[a-z]+").unwrap());
        static CATCHALL_RE: LazyLock<Regex> =
            LazyLock::new(|| Regex::new(r"^.*$").unwrap());
        static NEGATED_CLASS_RE: LazyLock<Regex> =
            LazyLock::new(|| Regex::new(r"^[^;]+$").unwrap());

        // --- SAFE DOMINATING GUARDS (0 FPs + SafetyProofs) ---
        async fn safe_canonicalize_starts_with(Path(name): Path<String>) -> Result<Vec<u8>, ()> {
            let sandbox = tokio::fs::canonicalize("/srv/uploads").await.map_err(|_| ())?;
            let candidate = sandbox.join(&name);
            let resolved = tokio::fs::canonicalize(&candidate).await.map_err(|_| ())?;
            if !resolved.starts_with(&sandbox) {
                return Err(());
            }
            tokio::fs::read(&resolved).await.map_err(|_| ())
        }

        async fn safe_file_name_if_let_and_let_else(Path(name): Path<String>) -> Result<(), ()> {
            if let Some(fname) = Path::new(&name).file_name() {
                let p = PathBuf::from("/var/data").join(fname);
                let _ = tokio::fs::read(&p).await;
            }
            let Some(fname2) = Path::new(&name).file_name() else {
                return Err(());
            };
            let p2 = PathBuf::from("/var/data").join(fname2);
            let _ = tokio::fs::read(&p2).await;
            Ok(())
        }

        async fn safe_components_normal_checks(Path(name): Path<String>) -> Result<(), ()> {
            if !Path::new(&name).components().all(|c| matches!(c, Component::Normal(_))) {
                return Err(());
            }
            let full = PathBuf::from("/var/data").join(&name);
            let _ = tokio::fs::read(&full).await;
            Ok(())
        }

        async fn safe_components_any_parent_reject(Path(name): Path<String>) -> Result<(), ()> {
            if Path::new(&name).components().any(|c| matches!(c, Component::ParentDir | Component::RootDir | Component::Prefix(_))) {
                return Err(());
            }
            let full = PathBuf::from("/var/data").join(&name);
            let _ = tokio::fs::read(&full).await;
            Ok(())
        }

        async fn safe_components_loop_normal(Path(name): Path<String>) -> Result<(), ()> {
            let mut safe_path = PathBuf::from("/var/data");
            for comp in Path::new(&name).components() {
                match comp {
                    Component::Normal(seg) => safe_path.push(seg),
                    _ => return Err(()),
                }
            }
            let _ = tokio::fs::read(&safe_path).await;
            Ok(())
        }

        async fn safe_matches_macro_allowlist(Query(q): Query<Params>) -> Result<(), ()> {
            if !matches!(q.host.as_str(), "api.example.com" | "cdn.example.com") {
                return Err(());
            }
            let url = format!("https://{}/health", q.host);
            let _ = reqwest::get(&url).await;
            Ok(())
        }

        async fn safe_exhaustive_literal_match_and_if(Query(q): Query<Params>) {
            let col = match q.sort.as_str() {
                "name" => "name",
                "created" => "created_at",
                _ => "id",
            };
            let dir = if q.desc == "true" { "DESC" } else { "ASC" };
            let sql = format!("SELECT * FROM users ORDER BY {col} {dir}");
            let _ = sqlx::raw_sql(&sql);
        }

        async fn safe_typed_parse_and_uuid_guards(Query(q): Query<Params>) -> Result<(), ()> {
            let id: u64 = q.id.parse().map_err(|_| ())?;
            let _ = sqlx::raw_sql(&format!("SELECT * FROM items WHERE id = {id}"));

            if q.other_id.parse::<u64>().is_err() {
                return Err(());
            }
            let _ = sqlx::raw_sql(&format!("SELECT * FROM items WHERE id = {}", q.other_id));

            Uuid::parse_str(&q.uuid).map_err(|_| ())?;
            let _ = sqlx::raw_sql(&format!("SELECT * FROM items WHERE uuid = '{}'", q.uuid));
            Ok(())
        }

        async fn safe_anchored_regex_allowlist(Query(q): Query<Params>) -> Result<(), ()> {
            if !ANCHORED_IDENT_RE.is_match(&q.table) {
                return Err(());
            }
            let _ = sqlx::raw_sql(&format!("SELECT * FROM {}", q.table));

            let local_re = Regex::new(r"^[a-z0-9_]+$").unwrap();
            if !local_re.is_match(&q.col) {
                return Err(());
            }
            let _ = sqlx::raw_sql(&format!("SELECT {} FROM users", q.col));
            Ok(())
        }

        fn safe_subtle_ct_eq_variants(provided_sig: &str, expected_sig: &str, expected_flag: bool) -> bool {
            let choice = provided_sig.as_bytes().ct_eq(expected_sig.as_bytes());
            if choice == Choice::from(1u8) {
                return true;
            }
            let ok = bool::from(ConstantTimeEq::ct_eq(provided_sig.as_bytes(), expected_sig.as_bytes()));
            ok == expected_flag
        }

        // --- UNSAFE WEAK / MISSING GUARDS (MUST ALL BE CAUGHT!) ---
        async fn vuln_canonicalize_without_starts_with(Path(name): Path<String>) -> Result<Vec<u8>, ()> {
            let sandbox = PathBuf::from("/srv/uploads");
            let candidate = sandbox.join(&name);
            let resolved = std::fs::canonicalize(&candidate).map_err(|_| ())?;
            std::fs::read(&resolved).map_err(|_| ())
        }

        async fn vuln_starts_with_missing_early_return(Path(name): Path<String>) -> Result<Vec<u8>, ()> {
            let sandbox = std::fs::canonicalize("/srv/uploads").map_err(|_| ())?;
            let candidate = sandbox.join(&name);
            let resolved = std::fs::canonicalize(&candidate).map_err(|_| ())?;
            if !resolved.starts_with(&sandbox) {
                tracing::warn!("escape attempt");
            }
            std::fs::read(&resolved).map_err(|_| ())
        }

        async fn vuln_non_dominating_branch_guard(Query(q): Query<Params>, flag: bool) -> Result<(), ()> {
            if flag {
                if q.file.contains("..") {
                    return Err(());
                }
            }
            let _ = std::fs::read(&q.file);
            Ok(())
        }

        async fn vuln_unanchored_regex(Query(q): Query<Params>) -> Result<(), ()> {
            if !UNANCHORED_RE.is_match(&q.table) {
                return Err(());
            }
            let _ = sqlx::raw_sql(&format!("SELECT * FROM {}", q.table));
            Ok(())
        }

        async fn vuln_catchall_regex(Query(q): Query<Params>) -> Result<(), ()> {
            if !CATCHALL_RE.is_match(&q.table) {
                return Err(());
            }
            let _ = sqlx::raw_sql(&format!("SELECT * FROM {}", q.table));
            Ok(())
        }

        async fn vuln_negated_char_class_regex(Query(q): Query<Params>) -> Result<(), ()> {
            if !NEGATED_CLASS_RE.is_match(&q.table) {
                return Err(());
            }
            let _ = sqlx::raw_sql(&format!("SELECT * FROM {}", q.table));
            Ok(())
        }

        async fn vuln_wildcard_matches_macro(Query(q): Query<Params>) -> Result<(), ()> {
            if !matches!(q.host.as_str(), _) {
                return Err(());
            }
            let _ = reqwest::get(&format!("https://{}/x", q.host)).await;
            Ok(())
        }

        fn vuln_short_circuit_secret_eq(provided_sig: &str, expected_sig: &str) -> bool {
            provided_sig == expected_sig
        }
    "#;

    let rep = analyze_snippet(code);

    for (safe_fn, expected_proof_rule) in [
        ("safe_canonicalize_starts_with", RuleId::PathTraversal),
        ("safe_file_name_if_let_and_let_else", RuleId::PathTraversal),
        ("safe_components_normal_checks", RuleId::PathTraversal),
        ("safe_components_any_parent_reject", RuleId::PathTraversal),
        ("safe_components_loop_normal", RuleId::PathTraversal),
        ("safe_matches_macro_allowlist", RuleId::Ssrf),
        ("safe_exhaustive_literal_match_and_if", RuleId::SqlInjection),
        ("safe_typed_parse_and_uuid_guards", RuleId::SqlInjection),
        ("safe_anchored_regex_allowlist", RuleId::SqlInjection),
        ("safe_subtle_ct_eq_variants", RuleId::TimingSideChannel),
    ] {
        assert!(
            findings_in(&rep, safe_fn).is_empty(),
            "FALSE POSITIVE in `{safe_fn}`: {:?}",
            findings_in(&rep, safe_fn)
        );
        assert!(
            has_proof(&rep, safe_fn, expected_proof_rule),
            "expected SafetyProof ({expected_proof_rule:?}) for `{safe_fn}`"
        );
    }

    assert!(has_finding(&rep, "vuln_canonicalize_without_starts_with", RuleId::PathTraversal));
    assert!(has_finding(&rep, "vuln_starts_with_missing_early_return", RuleId::PathTraversal));
    assert!(has_finding(&rep, "vuln_non_dominating_branch_guard", RuleId::PathTraversal));
    assert!(has_finding(&rep, "vuln_unanchored_regex", RuleId::SqlInjection));
    assert!(has_finding(&rep, "vuln_catchall_regex", RuleId::SqlInjection));
    assert!(has_finding(&rep, "vuln_negated_char_class_regex", RuleId::SqlInjection));
    assert!(has_finding(&rep, "vuln_wildcard_matches_macro", RuleId::Ssrf));
    assert!(has_finding(&rep, "vuln_short_circuit_secret_eq", RuleId::TimingSideChannel));
}

#[test]
fn proves_multihop_interprocedural_taint_and_sanitizer_return_proofs() {
    let code = r#"
        use std::path::{Path, PathBuf};

        struct SanitizedPath(PathBuf);

        // --- 4-HOP INTERPROCEDURAL SQLI WITH LOCAL TRANSFORMS + LITERAL ARG OFFSET ---
        fn hop4_exec_sql(_tag: &str, raw_sql: &str) {
            let _ = sqlx::raw_sql(raw_sql);
        }

        fn hop3_build_query(filter_term: &str) {
            let stmt = format!("SELECT * FROM records WHERE name = '{filter_term}'");
            hop4_exec_sql("audit", &stmt);
        }

        fn hop2_repo_layer(term: &str) {
            let cleaned_ws = term.trim();
            hop3_build_query(cleaned_ws);
        }

        fn hop1_service_layer(raw: &str) {
            let owned = raw.to_string();
            hop2_repo_layer(&owned);
        }

        async fn vuln_four_hop_sqli_handler(Query(q): Query<Params>) {
            hop1_service_layer(&q.term);
        }

        // --- CROSS-FUNCTION SANITIZER RETURN PROOFS (1-HOP & 2-HOP, NON-KEYWORD NAMES!) ---
        fn resolve_tenant_asset(vault: &Path, rel: &str) -> Result<SanitizedPath, String> {
            let joined = vault.join(rel);
            let canon = std::fs::canonicalize(&joined).map_err(|_| format!("missing: {rel}"))?;
            if !canon.starts_with(vault) {
                return Err(format!("forbidden: {rel}"));
            }
            Ok(SanitizedPath(canon))
        }

        fn load_scoped_asset(vault: &Path, rel: &str) -> Result<SanitizedPath, String> {
            let verified = resolve_tenant_asset(vault, rel)?;
            Ok(verified)
        }

        async fn safe_caller_uses_sanitizer_return_proof(Path(file): Path<String>) -> Result<Vec<u8>, String> {
            let vault = tokio::fs::canonicalize("/srv/vault").await.map_err(|_| "init".to_string())?;
            let safe = load_scoped_asset(&vault, &file).context("bad asset")?;
            tokio::fs::read(&safe.0).await.map_err(|_| "io".to_string())
        }

        // --- IN-PLACE CHECKED VALIDATOR (`Result<(), Err>`) ---
        fn enforce_rel_segment(rel: &str) -> Result<(), &'static str> {
            if rel.contains("..") || rel.contains('/') || Path::new(rel).is_absolute() {
                return Err("traversal");
            }
            Ok(())
        }

        async fn safe_checked_validator_caller(Path(file): Path<String>) -> Result<(), &'static str> {
            enforce_rel_segment(&file)?;
            let full = PathBuf::from("/srv/vault").join(&file);
            let _ = tokio::fs::read(&full).await;
            Ok(())
        }

        async fn vuln_unchecked_validator_caller(Path(file): Path<String>) {
            let _ = enforce_rel_segment(&file);
            let full = PathBuf::from("/srv/vault").join(&file);
            let _ = std::fs::read(&full);
        }

        // --- BUGGY PARTIAL-BRANCH SANITIZER MUST NOT PROVE CALLER SAFE! ---
        fn buggy_partial_path_check(vault: &Path, rel: &str, strict: bool) -> Result<PathBuf, ()> {
            let joined = vault.join(rel);
            if strict {
                if rel.contains("..") || rel.contains('/') {
                    return Err(());
                }
                return Ok(joined);
            }
            Ok(joined)
        }

        async fn vuln_caller_of_buggy_sanitizer(Path(file): Path<String>) -> Result<(), ()> {
            let vault = PathBuf::from("/srv/vault");
            let p = buggy_partial_path_check(&vault, &file, false)?;
            let _ = std::fs::read(&p);
            Ok(())
        }

        // --- MUTUALLY RECURSIVE CALL GRAPH TERMINATION + DETECTION ---
        fn mut_rec_a(raw: &str, depth: usize) {
            if depth > 0 {
                mut_rec_b(raw, depth - 1);
            }
        }

        fn mut_rec_b(raw: &str, depth: usize) {
            if depth > 0 {
                mut_rec_a(raw, depth - 1);
            }
            let _ = reqwest::get(raw);
        }

        async fn vuln_mutually_recursive_ssrf(Query(q): Query<Params>) {
            mut_rec_a(&q.url, 3);
        }
    "#;

    let rep = analyze_snippet(code);

    // 4-hop SQLi must be caught with multi-hop chain detail
    let four_hop: Vec<_> = rep
        .findings
        .iter()
        .filter(|f| f.function.ends_with("vuln_four_hop_sqli_handler") && f.rule == RuleId::SqlInjection)
        .collect();
    assert_eq!(four_hop.len(), 1, "expected 4-hop SQLi finding: {:?}", rep.findings);
    assert!(
        four_hop[0].detail.contains("hop2_repo_layer") && four_hop[0].detail.contains("hop4_exec_sql"),
        "expected full multi-hop chain in finding detail, got: {}",
        four_hop[0].detail
    );

    // Sanitizer helpers + proved-safe callers must have 0 findings and emit SafetyProof certificates!
    for clean_fn in [
        "resolve_tenant_asset",
        "load_scoped_asset",
        "safe_caller_uses_sanitizer_return_proof",
        "safe_checked_validator_caller",
    ] {
        assert!(
            findings_in(&rep, clean_fn).is_empty(),
            "FALSE POSITIVE in `{clean_fn}`: {:?}",
            findings_in(&rep, clean_fn)
        );
    }
    assert!(has_proof(
        &rep,
        "safe_caller_uses_sanitizer_return_proof",
        RuleId::PathTraversal
    ));
    assert!(has_proof(
        &rep,
        "safe_checked_validator_caller",
        RuleId::PathTraversal
    ));

    // Unchecked validator caller & buggy partial sanitizer caller MUST be caught!
    assert!(has_finding(
        &rep,
        "vuln_unchecked_validator_caller",
        RuleId::PathTraversal
    ));
    assert!(has_finding(
        &rep,
        "vuln_caller_of_buggy_sanitizer",
        RuleId::PathTraversal
    ));
    assert!(has_finding(
        &rep,
        "vuln_mutually_recursive_ssrf",
        RuleId::Ssrf
    ));
}

#[test]
fn proves_explain_cli_rich_sarif_and_ward_toml_fail_on() {
    let bin = env!("CARGO_BIN_EXE_cargo-ward");

    // 1. Test `--explain CWE-89` and `--explain CWE-22`
    for (arg, expected_code, expected_uri, expected_hint) in [
        (
            "CWE-89",
            "WARD-SQLI-001",
            "https://cwe.mitre.org/data/definitions/89.html",
            "Proof Guard Hints",
        ),
        (
            "CWE-22",
            "WARD-PATH-002",
            "https://cwe.mitre.org/data/definitions/22.html",
            "canonicalize",
        ),
        (
            "89",
            "WARD-SQLI-001",
            "https://cwe.mitre.org/data/definitions/89.html",
            "Safe Rust Idiom",
        ),
    ] {
        let out = Command::new(bin)
            .args(["--explain", arg])
            .output()
            .expect("run --explain");
        assert!(out.status.success(), "--explain {arg} failed: {:?}", out);
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.contains(expected_code), "missing {expected_code} in:\n{stdout}");
        assert!(stdout.contains(expected_uri), "missing {expected_uri} in:\n{stdout}");
        assert!(stdout.contains(expected_hint), "missing {expected_hint} in:\n{stdout}");
        assert!(stdout.contains("Attack Surface:"), "missing Attack Surface in:\n{stdout}");
        assert!(stdout.contains("security-severity"), "missing security-severity in:\n{stdout}");
    }

    // 2. Test `--format sarif` stdout validity + rich GitHub Code Scanning fields + line-shift fingerprint stability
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

    let sarif_out = Command::new(bin)
        .args([
            dir.path().to_str().unwrap(),
            "--format",
            "sarif",
            "--fail-on",
            "none",
        ])
        .output()
        .expect("run --format sarif");
    assert!(sarif_out.status.success());
    let sarif: serde_json::Value =
        serde_json::from_slice(&sarif_out.stdout).expect("valid SARIF 2.1.0 JSON");
    assert_eq!(sarif["version"], "2.1.0");
    let driver = &sarif["runs"][0]["tool"]["driver"];
    assert_eq!(driver["name"], "cargo-ward");
    assert!(driver["semanticVersion"].is_string());

    let rule = &driver["rules"][0];
    assert_eq!(rule["id"], "WARD-SQLI-001");
    assert_eq!(rule["helpUri"], "https://cwe.mitre.org/data/definitions/89.html");
    assert_eq!(rule["properties"]["precision"], "very-high");
    assert_eq!(rule["properties"]["security-severity"], "9.1");
    assert!(rule["help"]["markdown"].as_str().unwrap().contains("Proof guard hints"));

    let res = &sarif["runs"][0]["results"][0];
    assert_eq!(res["ruleId"], "WARD-SQLI-001");
    assert_eq!(res["ruleIndex"], 0);
    let fp1 = res["partialFingerprints"]["primaryLocationLineHash"]
        .as_str()
        .expect("primaryLocationLineHash")
        .to_string();
    assert!(!fp1.is_empty());
    assert!(res["codeFlows"][0]["threadFlows"][0]["locations"]
        .as_array()
        .is_some_and(|a| a.len() >= 2));

    // Shift lines down by 12 lines and confirm `partialFingerprints` stays line-shift-resilient
    std::fs::write(
        &file,
        format!(
            "{}\nasync fn search(Query(q): Query<Params>) {{\n    let sql = format!(\"SELECT * FROM users WHERE name = '{{}}'\", q.name);\n    let _ = sqlx::raw_sql(&sql);\n}}\n",
            "\n".repeat(12)
        ),
    )
    .unwrap();
    let (_, rep2) = analyze_path(dir.path(), false);
    let sarif2 = to_sarif(&rep2, dir.path());
    let fp2 = sarif2["runs"][0]["results"][0]["partialFingerprints"]["primaryLocationLineHash"]
        .as_str()
        .unwrap();
    assert_eq!(fp1, fp2, "SARIF partialFingerprint must remain stable across line shifts");

    // 3. Test `ward.toml` `fail_on` honored when CLI `--fail-on` is omitted, and CLI overrides `ward.toml`
    std::fs::write(dir.path().join("ward.toml"), "fail_on = \"none\"\n").unwrap();
    let toml_none = Command::new(bin)
        .args([dir.path().to_str().unwrap(), "--quiet"])
        .output()
        .expect("run with ward.toml fail_on=none");
    assert!(
        toml_none.status.success(),
        "ward.toml fail_on = \"none\" should exit 0 when --fail-on is not passed"
    );

    let cli_override = Command::new(bin)
        .args([dir.path().to_str().unwrap(), "--fail-on", "critical", "--quiet"])
        .output()
        .expect("run with CLI --fail-on override");
    assert_eq!(
        cli_override.status.code(),
        Some(1),
        "explicit CLI --fail-on critical must override ward.toml fail_on = none"
    );
}

#[test]
fn proves_cfg_dominators_post_dominators_and_edge_blocking() {
    let span = SourceSpan {
        file: PathBuf::from("test.rs"),
        line: 1,
        col: 1,
    };
    let func = FunctionIr {
        name: "diamond".into(),
        qualified_name: "diamond".into(),
        file: PathBuf::from("test.rs"),
        span,
        params: vec![],
        param_types: vec![],
        has_self: false,
        is_handler_like: false,
        is_test: false,
        has_auth_extractor: false,
        uses_cookie_auth: false,
        has_csrf_guard: false,
        has_rate_limit: false,
        verifies_password_or_otp: false,
        entry: 0,
        blocks: vec![
            BasicBlock { id: 0, stmts: vec![], terminates: false },
            BasicBlock { id: 1, stmts: vec![], terminates: false },
            BasicBlock { id: 2, stmts: vec![], terminates: false },
            BasicBlock { id: 3, stmts: vec![], terminates: true },
        ],
        edges: vec![
            (0, 1, EdgeKind::Unconditional),
            (0, 2, EdgeKind::Unconditional),
            (1, 3, EdgeKind::Unconditional),
            (2, 3, EdgeKind::Unconditional),
        ],
    };

    let cfg = FunctionCfg::build(&func);
    assert!(cfg.dominates(0, 3));
    assert!(cfg.strictly_dominates(0, 3));
    assert!(!cfg.strictly_dominates(0, 0));
    assert!(!cfg.dominates(1, 3));
    assert!(cfg.post_dominates(3, 0));
    assert!(cfg.post_dominates(3, 1));
    assert!(cfg.post_dominates(3, 2));
    assert!(!cfg.post_dominates(1, 0));

    assert_eq!(cfg.successors(0).len(), 2);
    assert_eq!(cfg.predecessors(3).len(), 2);

    // Blocking edge (0, 1) still leaves path 0 -> 2 -> 3
    let mut blocked_edges = HashSet::new();
    blocked_edges.insert((0, 1));
    assert!(cfg.can_reach_without_guards(0, 3, &blocked_edges, &HashSet::new()));

    // Blocking BOTH edges (0, 1) and (0, 2) cuts all paths to 3
    blocked_edges.insert((0, 2));
    assert!(!cfg.can_reach_without_guards(0, 3, &blocked_edges, &HashSet::new()));
    let _ = Path::new(".");
}
