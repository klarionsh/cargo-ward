use cargo_ward::analyze_path;
use cargo_ward::cert::{issue_certificate, verify_certificate};
use cargo_ward::ir::RuleId;
use cargo_ward::sarif::to_sarif;
use tempfile::TempDir;

fn analyze_snippet(code: &str) -> (cargo_ward::ir::ProgramIr, cargo_ward::prover::VerificationReport) {
    let dir = TempDir::new().unwrap();
    let src = dir.path().join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(src.join("lib.rs"), code).unwrap();
    analyze_path(dir.path(), false)
}

#[test]
fn proves_sqli_unsafe_and_parameterized_bind_safe() {
    let code = r#"
        async fn vuln_sql(Query(q): Query<Search>) {
            let sql = format!("SELECT * FROM users WHERE email = '{}'", q.email);
            let _ = sqlx::raw_sql(&sql);
        }

        async fn safe_sql(Query(q): Query<Search>) {
            let _ = sqlx::query("SELECT * FROM users WHERE email = $1").bind(&q.email);
        }
    "#;
    let (_, rep) = analyze_snippet(code);
    let sqli_findings: Vec<_> = rep
        .findings
        .iter()
        .filter(|f| f.rule == RuleId::SqlInjection)
        .collect();
    assert_eq!(sqli_findings.len(), 1, "expected exactly 1 SQLi finding: {:?}", rep.findings);
    assert!(sqli_findings[0].function.contains("vuln_sql"));

    let sqli_proofs: Vec<_> = rep
        .proofs
        .iter()
        .filter(|p| p.rule == RuleId::SqlInjection && p.function.contains("safe_sql"))
        .collect();
    assert_eq!(sqli_proofs.len(), 1, "expected safe_sql to be proved safe");
}

#[test]
fn proves_pathbuf_join_traversal_unsafe_and_dominating_guard_safe() {
    let code = r#"
        async fn vuln_download(Path(file): Path<String>) {
            let base_dir = PathBuf::from("/var/uploads");
            let full = base_dir.join(&file);
            let _ = std::fs::read(&full);
        }

        async fn safe_download(Path(file): Path<String>) -> Result<(), &'static str> {
            if file.contains("..") || file.contains("/") {
                return Err("bad path");
            }
            let base_dir = PathBuf::from("/var/uploads");
            let full = base_dir.join(&file);
            let _ = std::fs::read(&full);
            Ok(())
        }
    "#;
    let (_, rep) = analyze_snippet(code);
    let path_findings: Vec<_> = rep
        .findings
        .iter()
        .filter(|f| f.rule == RuleId::PathTraversal)
        .collect();
    assert!(
        path_findings.iter().all(|f| f.function.contains("vuln_download")),
        "guarded safe_download must not trigger path traversal: {:?}",
        path_findings
    );
    assert!(!path_findings.is_empty(), "vuln_download must be proved unsafe");
}

#[test]
fn proves_ssrf_command_injection_and_open_redirect_with_guard_refinement() {
    let code = r#"
        async fn vuln_ssrf(Json(body): Json<Hook>) {
            let _ = reqwest::get(&body.url).await;
        }

        async fn safe_ssrf(Json(body): Json<Hook>) -> Result<(), &'static str> {
            let safe_url = validate_url(&body.url)?;
            let _ = reqwest::get(&safe_url).await;
            Ok(())
        }

        async fn vuln_cmd(Query(q): Query<Run>) {
            let _ = Command::new("sh").arg("-c").arg(format!("echo {}", q.name));
        }

        async fn vuln_redirect(Query(q): Query<Next>) {
            let _ = Redirect::to(&q.next);
        }

        async fn safe_redirect(Query(q): Query<Next>) {
            let dest = safe_return_to(&q.next);
            let _ = Redirect::to(&dest);
        }

        async fn safe_fixed_prefix_redirect(Query(q): Query<Next>) {
            let _ = Redirect::to(&format!("/protection?site={}", q.next));
        }
    "#;
    let (_, rep) = analyze_snippet(code);
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::Ssrf && f.function.contains("vuln_ssrf")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::Ssrf && f.function.contains("safe_ssrf")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::CommandInjection && f.function.contains("vuln_cmd")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::OpenRedirect && f.function.contains("vuln_redirect")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::OpenRedirect && f.function.contains("safe_redirect")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::OpenRedirect && f.function.contains("safe_fixed_prefix_redirect")));
}

#[test]
fn proves_timing_side_channel_remote_panic_unsafe_and_route_auth_dominance() {
    let code = r#"
        fn check_sig_vuln(provided_sig: &str, expected_sig: &str) -> bool {
            provided_sig == expected_sig
        }

        fn check_sig_safe(provided_sig: &str, expected_sig: &str) -> bool {
            provided_sig.len() == expected_sig.len() && bool::from(provided_sig.as_bytes().ct_eq(expected_sig.as_bytes()))
        }

        async fn vuln_panic(Query(q): Query<Input>) {
            let _ = &q.text[..10];
        }

        async fn safe_len_guarded_index(headers: HeaderMap) -> Result<(), ()> {
            let raw = headers.get("authorization").unwrap_or(&default);
            let parts: Vec<&str> = raw.split('.').collect();
            if parts.len() != 3 {
                return Err(());
            }
            let _ = parts[1];
            Ok(())
        }

        async fn safe_json_key_index(Json(v): Json<Value>) {
            let _ = v["type"].as_str();
        }

        async fn vuln_unsafe(Query(q): Query<Idx>, buf: &[u8]) -> u8 {
            unsafe { *buf.get_unchecked(q.i) }
        }

        async fn admin_delete_unguarded(Json(b): Json<Req>) -> &'static str {
            let _ = b;
            "deleted"
        }

        async fn admin_delete_guarded(headers: HeaderMap, Json(b): Json<Req>) -> Result<&'static str, ()> {
            let Some(_auth) = resolve_session(&headers).await else { return Err(()); };
            let _ = b;
            Ok("deleted")
        }

        fn router() -> Router {
            Router::new()
                .route("/api/admin/unguarded", post(admin_delete_unguarded))
                .route("/api/admin/guarded", post(admin_delete_guarded))
        }
    "#;
    let (prog, rep) = analyze_snippet(code);
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::TimingSideChannel && f.function.contains("check_sig_vuln")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::TimingSideChannel && f.function.contains("check_sig_safe")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::RemotePanicDos && f.function.contains("vuln_panic")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::RemotePanicDos && f.function.contains("safe_len_guarded_index")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::RemotePanicDos && f.function.contains("safe_json_key_index")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UnsafeTaintedReach && f.function.contains("vuln_unsafe")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::MissingRouteAuth && f.function.contains("admin_delete_unguarded")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::MissingRouteAuth && f.function.contains("admin_delete_guarded")));

    // Certificate sign + verify + tamper detection
    let mut cert = issue_certificate(&prog, &rep);
    assert!(verify_certificate(&cert).is_ok());
    cert.payload.proved_unsafe_count = 0;
    assert!(verify_certificate(&cert).is_err());

    // SARIF 2.1.0 output validation
    let sarif = to_sarif(&rep, std::path::Path::new("."));
    assert_eq!(sarif["version"], "2.1.0");
    assert!(!sarif["runs"][0]["results"].as_array().unwrap().is_empty());
}

#[test]
fn proves_interprocedural_cross_function_taint_and_new_rules() {
    let code = r#"
        async fn run_raw_lookup(email: &str) {
            let q = format!("SELECT * FROM accounts WHERE email = '{email}'");
            let _ = sqlx::raw_sql(&q);
        }

        async fn search_handler(Query(p): Query<SearchParams>) {
            run_raw_lookup(&p.email).await;
        }

        async fn decode_blob(body: Bytes) {
            let _ = bincode::deserialize::<Payload>(&body);
        }

        fn bad_cors() {
            let _ = CorsLayer::permissive();
        }

        async fn admin_action(Json(b): Json<Req>) -> &'static str {
            let _ = b;
            "ok"
        }

        fn nested_router() -> Router {
            let admin = Router::new()
                .route("/delete", post(admin_action))
                .route_layer(from_fn(require_auth_middleware));
            Router::new().nest("/api/admin", admin)
        }
    "#;
    let (_, rep) = analyze_snippet(code);
    assert!(
        rep.findings
            .iter()
            .any(|f| f.rule == RuleId::SqlInjection && f.function.contains("search_handler")),
        "interprocedural SQLi through helper function must be caught: {:?}",
        rep.findings
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.rule == RuleId::UnboundedDeserialization && f.function.contains("decode_blob")),
        "bincode::deserialize on untrusted Bytes must be caught: {:?}",
        rep.findings
    );
    assert!(
        rep.findings
            .iter()
            .any(|f| f.rule == RuleId::PermissiveCors && f.function.contains("bad_cors")),
        "CorsLayer::permissive() must be caught: {:?}",
        rep.findings
    );
    assert!(
        !rep.findings
            .iter()
            .any(|f| f.rule == RuleId::MissingRouteAuth && f.function.contains("admin_action")),
        "route_layer(require_auth_middleware) must prove admin_action safe: {:?}",
        rep.findings
    );

    let policy = cargo_ward::klarion_export::build_klarion_policy(&rep);
    assert_eq!(policy["mode"], "observe");
    let routes = policy["routes"].as_array().unwrap();
    assert!(!routes.is_empty(), "expected exported Klarion routes");
}
