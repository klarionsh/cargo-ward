//! Paired SAFE vs UNSAFE regression tests grounded directly in real-world Rust ecosystem audits
//! (Tokio, SQLx, Tonic, Diesel, Actix-web, Rustls, Reqwest, Qdrant, Alloy, Deno, Meilisearch,
//! Poem, Rocket, Ruff, Salvo, uv, Wasmtime and rmcp).
//!
//! Every test proves BOTH:
//!   1. The real-world idiomatic/guarded benign pattern produces 0 findings (proved safe).
//!   2. The corresponding genuinely vulnerable pattern still triggers the exact CWE rule.

use cargo_ward::analyze_path;
use cargo_ward::ir::RuleId;
use cargo_ward::prover::VerificationReport;
use tempfile::TempDir;

fn analyze_files(files: &[(&str, &str)]) -> VerificationReport {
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

fn assert_unsafe(rep: &VerificationReport, symbol: &str, rule: RuleId) {
    assert!(
        rep.findings.iter().any(|f| {
            f.rule == rule
                && (f.function.contains(symbol) || f.span.file.to_string_lossy().contains(symbol))
        }),
        "EXPECTED {:?} ({}) in `{}` — actual findings: {:?}",
        rule,
        rule.code(),
        symbol,
        rep.findings
            .iter()
            .map(|f| (&f.code, &f.function, &f.detail))
            .collect::<Vec<_>>()
    );
}

fn assert_safe(rep: &VerificationReport, symbol: &str) {
    let hits: Vec<_> = rep
        .findings
        .iter()
        .filter(|f| {
            f.function == symbol
                || f.function.ends_with(&format!("::{symbol}"))
                || f.function.starts_with(&format!("{symbol}."))
                || f.function.starts_with(&format!("{symbol}::"))
                || f.span.file.to_string_lossy().ends_with(symbol)
        })
        .map(|f| (&f.code, &f.function, &f.detail))
        .collect();
    assert!(
        hits.is_empty(),
        "FALSE POSITIVE in safe target `{symbol}`: {hits:?}"
    );
}

#[test]
fn fp_regression_ffi_nul_terminator_and_unsafe_memory() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        use std::ffi::CString;
        use std::mem::MaybeUninit;
        use std::pin::Pin;

        // SAFE (Diesel): shadowing `&str` parameter with `CString::new(...)`
        fn safe_cstring_shadow(query: &str) -> Result<(), ()> {
            let query = CString::new(query).map_err(|_| ())?;
            unsafe {
                mysql_real_query(query.as_ptr() as *const libc::c_char, query.count_bytes());
            }
            Ok(())
        }

        // SAFE (SQLx): length-delimited FFI API passing `(v.as_ptr() as *const c_char, v.len())`
        fn safe_len_delimited_ffi(v: &str) {
            unsafe {
                sqlite3_bind_text64(v.as_ptr() as *const libc::c_char, v.len() as u64);
            }
        }

        // UNSAFE: non-NUL-terminated Rust `&str` passed to NUL-delimited C FFI
        fn unsafe_non_nul_ffi(s: &str) {
            unsafe {
                libc::puts(s.as_ptr() as *const libc::c_char);
            }
        }

        // SAFE (Tokio Readiness::poll): `mem::replace` on an Unpin sub-field, not the pinned struct
        fn safe_pin_replace_unpin_field(self_pin: Pin<&mut MyFut>, waker: &mut Waker, next: Waker) {
            let _me = unsafe { self_pin.get_unchecked_mut() };
            let _old = std::mem::replace(waker, next);
        }

        // UNSAFE: moving the pinned receiver itself out of `Pin::get_unchecked_mut()`
        fn unsafe_pin_swap_self(self_pin: Pin<&mut MyFut>, other: &mut MyFut) {
            unsafe {
                let me = self_pin.get_unchecked_mut();
                std::mem::swap(me, other);
            }
        }

        // SAFE (Deno): dominating range guard before `transmute::<u8, Enum>`
        fn safe_range_guarded_enum_transmute(setter: u8) -> u32 {
            if setter > 8 {
                return 0;
            }
            let _s = unsafe { std::mem::transmute::<u8, UrlSetter>(setter) };
            1
        }

        // UNSAFE: unguarded raw integer to enum transmute
        fn unsafe_unguarded_enum_transmute(raw: u8) -> UrlSetter {
            unsafe { std::mem::transmute::<u8, UrlSetter>(raw) }
        }

        // SAFE (Deno): shadowing same variable name reborrows after NLL ends first reference
        fn safe_shadowed_mut_reborrow(ptr: *mut State) {
            let inner = unsafe { &mut *ptr };
            let _ = inner.count;
            callback();
            let inner = unsafe { &mut *ptr };
            inner.count = 0;
        }

        // UNSAFE: two distinct simultaneous `&mut *ptr` bindings in same block
        fn unsafe_aliasing_mut_refs(ptr: *mut State) {
            let a = unsafe { &mut *ptr };
            let b = unsafe { &mut *ptr };
            a.count += b.count;
        }

        // SAFE (Wasmtime): ZST `size_of::<T>() == 0` and `.as_mut()` slice initialization
        fn safe_zst_assume_init<T>() -> T {
            assert_eq!(std::mem::size_of::<T>(), 0);
            unsafe { MaybeUninit::uninit().assume_init() }
        }

        fn safe_array_as_mut_init() -> [u8; 4] {
            let mut result: MaybeUninit<[u8; 4]> = MaybeUninit::uninit();
            let _slice = result.as_mut();
            unsafe { result.assume_init() }
        }

        // UNSAFE: `MaybeUninit::uninit().assume_init()` without write or ZST guard
        fn unsafe_uninit_assume_init() -> u64 {
            unsafe { MaybeUninit::<u64>::uninit().assume_init() }
        }

        // SAFE (Wasmtime): fn-pointer alias transmute (not raw integer/data pointer)
        fn safe_fnptr_alias_transmute(entry: RawFiberEntry) -> extern "C" fn(*mut u8) {
            unsafe { core::mem::transmute::<RawFiberEntry, extern "C" fn(*mut u8)>(entry) }
        }

        // UNSAFE: integer-to-function-pointer transmute
        fn unsafe_int_to_fnptr_transmute(addr: usize) -> extern "C" fn() {
            unsafe { std::mem::transmute::<usize, extern "C" fn()>(addr) }
        }

        // SAFE (Deno): dominating `headers.len() > out.len()` bounds check before `from_raw_parts`
        async fn safe_bounded_from_raw_parts(request: Request<Body>, out: &mut [MaybeUninit<u8>]) -> Result<&[u8], ()> {
            if request.headers.len() > out.len() {
                return Err(());
            }
            let header_len = request.headers.len();
            Ok(unsafe { std::slice::from_raw_parts(out.as_ptr() as *const u8, header_len) })
        }

        // UNSAFE: unbounded tainted length in `from_raw_parts`
        async fn unsafe_unbounded_from_raw_parts(Query(q): Query<Req>, out: &[u8]) -> &[u8] {
            unsafe { std::slice::from_raw_parts(out.as_ptr(), q.len) }
        }
        "#,
    )]);

    assert_safe(&rep, "safe_cstring_shadow");
    assert_safe(&rep, "safe_len_delimited_ffi");
    assert_safe(&rep, "safe_pin_replace_unpin_field");
    assert_safe(&rep, "safe_range_guarded_enum_transmute");
    assert_safe(&rep, "safe_shadowed_mut_reborrow");
    assert_safe(&rep, "safe_zst_assume_init");
    assert_safe(&rep, "safe_array_as_mut_init");
    assert_safe(&rep, "safe_fnptr_alias_transmute");
    assert_safe(&rep, "safe_bounded_from_raw_parts");

    assert_unsafe(&rep, "unsafe_non_nul_ffi", RuleId::FfiMissingNullTerminator);
    assert_unsafe(&rep, "unsafe_pin_swap_self", RuleId::UnsafePinGetUncheckedMut);
    assert_unsafe(&rep, "unsafe_unguarded_enum_transmute", RuleId::UnsafeIntToEnumTransmute);
    assert_unsafe(&rep, "unsafe_aliasing_mut_refs", RuleId::UnsafeCellAliasingMut);
    assert_unsafe(&rep, "unsafe_uninit_assume_init", RuleId::MaybeUninitWithoutWrite);
    assert_unsafe(&rep, "unsafe_int_to_fnptr_transmute", RuleId::UntrustedExternFunctionPointer);
    assert_unsafe(&rep, "unsafe_unbounded_from_raw_parts", RuleId::UnsafeOutOfBoundsRead);
}

#[test]
fn fp_regression_web_auth_xss_ssrf_panic_and_interproc() {
    let rep = analyze_files(&[
        (
            "src/helpers.rs",
            r#"
            use std::path::{Component, Path, PathBuf};

            // Same-named non-route helper should not clobber authenticated Actix handler
            pub fn create_snap(_x: &str) {}

            // Free function named `status` should not collide with `Response::builder().status(...)`
            pub fn status(maybe_name: &str) -> PathBuf {
                let root = PathBuf::from("/var/data");
                root.join(maybe_name)
            }

            // Positional helper where ONLY arg 0 reaches sink (arg 1 is benign)
            pub fn build_dist(source_tree: &Path, _out_dir: &Path) {
                let _ = std::fs::read_to_string(source_tree);
            }

            // Genuinely vulnerable positional helper where arg 1 reaches sink
            pub fn load_user_doc(_tag: &str, user_path: &str) {
                let _ = std::fs::read_to_string(user_path);
            }

            // Post-join canonicalize + Component::ParentDir validator (Qdrant pattern)
            pub fn resolve_safe_path(shard_base: &Path, root: &Path, rel: &str) -> Result<PathBuf, ()> {
                let canonical_root = fs_err::canonicalize(root).map_err(|_| ())?;
                let rel_p = Path::new(rel);
                for c in rel_p.components() {
                    match c {
                        Component::Normal(_) => {}
                        Component::Prefix(_) | Component::RootDir | Component::CurDir | Component::ParentDir => {
                            return Err(());
                        }
                    }
                }
                let full = shard_base.join(rel_p);
                let canon = fs_err::canonicalize(&full).map_err(|_| ())?;
                if !canon.starts_with(&canonical_root) {
                    return Err(());
                }
                Ok(canon)
            }
            "#,
        ),
        (
            "src/routes.rs",
            r#"
            use std::path::PathBuf;
            use crate::helpers::{build_dist, load_user_doc, resolve_safe_path};

            // SAFE (Qdrant): custom typed Actix auth extractors
            #[post("/audit/logs")]
            async fn safe_actix_auth_route(ActixAuth(_auth): ActixAuth) -> HttpResponse {
                HttpResponse::Ok().finish()
            }

            #[post("/snapshots")]
            async fn create_snap(_early: ActixAccessManage) -> HttpResponse {
                HttpResponse::Ok().finish()
            }

            // UNSAFE: mutating Actix route with no auth extractor or guard
            #[post("/admin/delete")]
            async fn unsafe_unauth_route(Query(q): Query<Req>) -> HttpResponse {
                let _ = q;
                HttpResponse::Ok().finish()
            }

            // SAFE (Actix-files): HTML5 escaped via `v_html5escape::escape_fmt` inside `format!`
            async fn safe_html5_escaped_listing(req: HttpRequest) -> HttpResponse {
                let index_of = format!("Index of {}", v_html5escape::escape_fmt(req.path()));
                let html = format!("<html><h1>{}</h1></html>", index_of);
                HttpResponse::Ok().content_type("text/html; charset=utf-8").body(html)
            }

            // UNSAFE: mixing one escaped arg and one unescaped arg in `format!`
            async fn unsafe_partial_escaped_xss(Query(q): Query<Req>) -> HttpResponse {
                let html = format!("<h1>{} {}</h1>", v_html5escape::escape_fmt(&q.title), q.raw_bio);
                HttpResponse::Ok().content_type("text/html").body(html)
            }

            // SAFE (Alloy): 2-arg JSON-RPC `client.request("rpcMethod", (params,))`
            async fn safe_jsonrpc_request(&self, addr: String, code: Bytes) {
                let _ = self.client().request("anvil_setCode", (addr, code)).await;
            }

            // UNSAFE: HTTP `client.request(Method::GET, tainted_url)`
            async fn unsafe_http_request_ssrf(Query(q): Query<Req>, client: &reqwest::Client) {
                let _ = client.request(reqwest::Method::GET, &q.url).await;
            }

            // SAFE (uv): arg 0 is safe `current_dir()`, tainted arg is at index 1 (not index 0)
            fn safe_positional_interproc() {
                let mut args = std::env::args();
                let sdist_dir = PathBuf::from(args.next().unwrap_or_default());
                build_dist(&std::env::current_dir().unwrap(), &sdist_dir);
            }

            // SAFE (Qdrant/Deno): method call `.status(...)` + canonicalized path validator
            async fn safe_method_and_validator(Query(q): Query<Req>, parts: Parts) -> HttpResponse {
                let _builder = hyper::Response::builder().status(parts.status);
                let _p = resolve_safe_path(&PathBuf::from("/data/s0"), &PathBuf::from("/data"), &q.path);
                HttpResponse::Ok().finish()
            }

            // UNSAFE: real interprocedural taint at matching positional slot 1
            async fn unsafe_positional_interproc(Query(q): Query<Req>) {
                load_user_doc("fixed", &q.path);
            }

            // SAFE (Actix/Poem/Salvo/rmcp/Rocket/Tonic): dominating panic guards & infallible builders
            async fn safe_panic_guards(
                req: HttpRequest,
                batch: Request<Batch>,
                headers: HeaderMap,
                hops: Option<usize>,
            ) -> Result<HttpResponse, ()> {
                if !req.headers().contains_key("sec-websocket-key") {
                    return Err(());
                }
                let _k = req.headers().get("sec-websocket-key").unwrap();
                let _cm = req.rocket().state::<ContextManager>().expect("registered");

                if batch.len() == 1 && batch.requests()[0].is_init() {
                    let _ = 1;
                }

                let _picked = match hops {
                    None => None,
                    Some(0) => None,
                    Some(h) => {
                        let items: Vec<&str> = headers.get_all("x-fwd").iter().collect();
                        items.len().checked_sub(h).map(|idx| items[idx])
                    }
                };

                let Some(val) = headers.get("grpc-timeout") else { return Err(()); };
                let (_v, _u) = val
                    .to_str()
                    .map_err(|_| ())
                    .and_then(|s| if s.is_empty() { Err(()) } else { Ok(s) })?
                    .split_at(val.len() - 1);

                let body_bytes = serde_json::to_vec(&batch).map_err(|_| ())?;
                Ok(Response::builder()
                    .status(http::StatusCode::OK)
                    .header(http::header::CONTENT_TYPE, "application/json")
                    .body(Full::new(Bytes::from(body_bytes)))
                    .expect("valid response"))
            }

            // UNSAFE: unguarded `.unwrap()`, unguarded index, unguarded `.split_at()`
            async fn unsafe_panic_sinks(Query(q): Query<Req>, req: HttpRequest) {
                let _k = req.headers().get("sec-websocket-key").unwrap();
                let _first = q.items[0];
                let _s = q.text.split_at(q.pos);
            }

            // SAFE (Poem/Deno): `trim_start_matches` and `target_module` must not trigger ZipSlip
            fn safe_non_archive_tar_substring(target_module: &DocModule) -> PathBuf {
                let name = target_module.uri.path().trim_start_matches('/');
                PathBuf::from("/cache").join(name)
            }

            // UNSAFE: genuine archive entry without `enclosed_name()`
            fn unsafe_archive_zip_slip(zip_entry: &ZipFile) -> PathBuf {
                let entry_name = zip_entry.name();
                PathBuf::from("/extract").join(entry_name)
            }
            "#,
        ),
    ]);

    assert_safe(&rep, "safe_actix_auth_route");
    assert_safe(&rep, "create_snap");
    assert_safe(&rep, "safe_html5_escaped_listing");
    assert_safe(&rep, "safe_jsonrpc_request");
    assert_safe(&rep, "safe_positional_interproc");
    assert_safe(&rep, "safe_method_and_validator");
    assert_safe(&rep, "safe_panic_guards");
    assert_safe(&rep, "safe_non_archive_tar_substring");

    assert_unsafe(&rep, "unsafe_unauth_route", RuleId::MissingRouteAuth);
    assert_unsafe(&rep, "unsafe_partial_escaped_xss", RuleId::HtmlXss);
    assert_unsafe(&rep, "unsafe_http_request_ssrf", RuleId::Ssrf);
    assert_unsafe(&rep, "unsafe_positional_interproc", RuleId::PathTraversal);
    assert_unsafe(&rep, "unsafe_panic_sinks", RuleId::RemotePanicDos);
    assert_unsafe(&rep, "unsafe_panic_sinks", RuleId::UntrustedSplitAtPanic);
    assert_unsafe(&rep, "unsafe_archive_zip_slip", RuleId::ZipSlipTraversal);
}

#[test]
fn fp_regression_crypto_tls_async_debug_and_toctou() {
    let rep = analyze_files(&[
        (
            "build.rs",
            r#"
            // SAFE (Tonic/Wasmtime): build.rs cleaning $OUT_DIR is not a runtime TOCTOU race
            fn main() {
                let gen_dir = std::path::PathBuf::from("out/gen");
                if gen_dir.exists() {
                    let _ = std::fs::remove_dir_all(&gen_dir);
                }
            }
            "#,
        ),
        (
            "src/lib.rs",
            r#"
            use std::fmt;
            use std::fs::File;
            use std::path::Path;
            use std::time::Duration;

            // SAFE (uv): wrapper type with explicit redacted `impl fmt::Debug`
            pub struct Password(String);
            impl fmt::Debug for Password {
                fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                    write!(f, "****")
                }
            }

            #[derive(Debug)]
            pub struct SafeRedactedCreds {
                pub password: Option<Password>,
            }

            // SAFE (Poem OpenAPI): schema descriptor struct, not raw secret bytes/string
            #[derive(Debug)]
            pub struct SafeMetaOAuthFlows {
                pub password: Option<MetaOAuthFlow>,
            }

            // UNSAFE: raw cleartext `Option<String>` password under `#[derive(Debug)]`
            #[derive(Debug)]
            pub struct UnsafeCleartextCreds {
                pub password: Option<String>,
            }

            // SAFE (Tonic/Reqwest): rustls custom verifier calling `verify_server_cert_signed_by_trust_anchor`
            impl ServerCertVerifier for SafeTrustAnchorVerifier {
                fn verify_server_cert(&self, end_entity: &[u8], intermediates: &[u8], now: u64) -> Result<ServerCertVerified, Error> {
                    verify_server_cert_signed_by_trust_anchor(end_entity, &self.roots, intermediates, now)?;
                    Ok(ServerCertVerified::assertion())
                }
            }

            // SAFE (SQLx/Deno): custom verifier delegating to inner `verify_server_cert`
            impl ServerCertVerifier for SafeDelegatingVerifier {
                fn verify_server_cert(&self, end_entity: &[u8], intermediates: &[u8], now: u64) -> Result<ServerCertVerified, Error> {
                    match self.inner.verify_server_cert(end_entity, intermediates, now) {
                        Err(NotValidForName) => Ok(ServerCertVerified::assertion()),
                        res => res,
                    }
                }
            }

            // UNSAFE: no-op TLS verifier returning `ServerCertVerified::assertion()` unconditionally
            impl ServerCertVerifier for UnsafeDummyVerifier {
                fn verify_server_cert(&self, _end_entity: &[u8]) -> Result<ServerCertVerified, Error> {
                    Ok(ServerCertVerified::assertion())
                }
            }

            // SAFE (Alloy): `write_all` inside `select!` arm handler body AFTER `=>`
            async fn safe_select_handler_body(rx: &mut Receiver<Vec<u8>>, writer: &mut Writer) {
                tokio::select! {
                    item = rx.recv() => {
                        if let Some(bytes) = item {
                            let _ = writer.write_all(&bytes).await;
                        }
                    }
                }
            }

            // UNSAFE: `write_all` polled directly as a `select!` branch future BEFORE `=>`
            async fn unsafe_select_polled_write(rx: &mut Receiver<()>, writer: &mut Writer, buf: &[u8]) {
                tokio::select! {
                    _ = writer.write_all(buf) => {}
                    _ = rx.recv() => {}
                }
            }

            // SAFE (Meilisearch/Qdrant): blocking sleep offloaded inside `tokio::task::spawn_blocking`
            async fn safe_spawn_blocking_sleep() {
                let _ = tokio::task::spawn_blocking(move || {
                    std::thread::sleep(Duration::from_millis(50));
                })
                .await;
            }

            // UNSAFE: blocking sleep directly on async worker thread
            async fn unsafe_direct_async_sleep() {
                std::thread::sleep(Duration::from_millis(50));
            }

            // SAFE (Diesel/Deno): dynamic per-iteration regex compilation (cannot be hoisted to OnceLock)
            fn safe_dynamic_regex_loop(patterns: &[String]) {
                for pat in patterns {
                    let _ = regex::Regex::new(pat);
                }
            }

            // UNSAFE: loop-invariant literal regex compiled on every loop iteration
            fn unsafe_literal_regex_loop(items: &[String]) {
                for _item in items {
                    let _ = regex::Regex::new(r"^[a-z0-9]+$");
                }
            }

            // SAFE (Ruff/Wasmtime): compiler type-system signatures & VMSharedTypeIndex are not crypto secrets
            fn safe_compiler_type_signatures(
                decorator_signature: &Signature,
                target_signature: &Signature,
                signature: VMSharedTypeIndex,
            ) -> bool {
                log::trace!("trampoline for {signature:?}");
                let a = Type::Callable == decorator_signature.return_ty.resolve_type_alias();
                let b = overloads[0] == *target_signature;
                a && b
            }

            // UNSAFE: cryptographic signature timing attack & secret logging
            fn unsafe_crypto_sig_and_log(provided_signature: &[u8], expected_signature: &[u8], api_secret: &str) -> bool {
                log::info!("key={api_secret}");
                provided_signature == expected_signature
            }

            // SAFE (Alloy): `validate_exp = false` paired with explicit `is_exp_valid()` check
            fn safe_manual_jwt_exp(jwt: &str, key: &DecodingKey) -> Result<(), ()> {
                let mut validation = Validation::new(Algorithm::HS256);
                validation.validate_exp = false;
                let token = jsonwebtoken::decode::<Claims>(jwt, key, &validation).map_err(|_| ())?;
                if !token.claims.is_exp_valid() {
                    return Err(());
                }
                Ok(())
            }

            // UNSAFE: `validate_exp = false` without manual expiration check
            fn unsafe_disabled_jwt_exp(jwt: &str, key: &DecodingKey) {
                let mut validation = Validation::new(Algorithm::HS256);
                validation.validate_exp = false;
                let _ = jsonwebtoken::decode::<Claims>(jwt, key, &validation);
            }

            // SAFE (Alloy): `#[cfg(target_family = "wasm")] reqwest::Client::new()`
            fn safe_wasm_reqwest_client() {
                #[cfg(not(target_family = "wasm"))]
                let _client = reqwest::Client::builder().timeout(Duration::from_secs(10)).build();
                #[cfg(target_family = "wasm")]
                let _client = reqwest::Client::new();
            }

            // UNSAFE: non-wasm `reqwest::Client::new()` with no timeout
            fn unsafe_no_timeout_reqwest_client() {
                let _client = reqwest::Client::new();
            }

            // SAFE (Meilisearch): bounded in-flight task queue in handler loop
            async fn safe_bounded_spawn_queue(Query(q): Query<Req>) {
                let mut in_flight = std::collections::VecDeque::new();
                for item in q.items {
                    if in_flight.len() == 16 {
                        if let Some(t) = in_flight.pop_front() {
                            let _ = t.await;
                        }
                    }
                    in_flight.push_back(tokio::spawn(async move { let _ = item; }));
                }
            }

            // UNSAFE: unbounded `tokio::spawn` inside handler loop
            async fn unsafe_unbounded_spawn_loop(Query(q): Query<Req>) {
                for item in q.items {
                    tokio::spawn(async move { let _ = item; });
                }
            }

            // SAFE (Meilisearch/Rocket): read-only `File::open` after `.exists()`, or exclusive file lock
            fn safe_toctou_readonly_and_locked(p: &Path, lock_file: &File) -> std::io::Result<()> {
                if p.exists() {
                    let _f = File::open(p)?;
                }
                unix::lock_exclusive_nonblocking(lock_file)?;
                if p.exists() {
                    std::fs::remove_file(p)?;
                }
                Ok(())
            }

            // UNSAFE: unlocked check-then-write TOCTOU race
            fn unsafe_toctou_write(p: &Path) -> std::io::Result<()> {
                if !p.exists() {
                    std::fs::write(p, b"data")?;
                }
                Ok(())
            }
            "#,
        ),
    ]);

    assert_safe(&rep, "build.rs");
    assert_safe(&rep, "SafeRedactedCreds");
    assert_safe(&rep, "SafeMetaOAuthFlows");
    assert_safe(&rep, "SafeTrustAnchorVerifier::verify_server_cert");
    assert_safe(&rep, "SafeDelegatingVerifier::verify_server_cert");
    assert_safe(&rep, "safe_select_handler_body");
    assert_safe(&rep, "safe_spawn_blocking_sleep");
    assert_safe(&rep, "safe_dynamic_regex_loop");
    assert_safe(&rep, "safe_compiler_type_signatures");
    assert_safe(&rep, "safe_manual_jwt_exp");
    assert_safe(&rep, "safe_wasm_reqwest_client");
    assert_safe(&rep, "safe_bounded_spawn_queue");
    assert_safe(&rep, "safe_toctou_readonly_and_locked");

    assert_unsafe(&rep, "UnsafeCleartextCreds", RuleId::DebugDeriveOnSecretStruct);
    assert_unsafe(&rep, "UnsafeDummyVerifier::verify_server_cert", RuleId::X509SkipValidityCheck);
    assert_unsafe(&rep, "unsafe_select_polled_write", RuleId::TokioSelectNonCancelSafe);
    assert_unsafe(&rep, "unsafe_direct_async_sleep", RuleId::BlockingCallInAsync);
    assert_unsafe(&rep, "unsafe_literal_regex_loop", RuleId::RegexCompiledInLoop);
    assert_unsafe(&rep, "unsafe_crypto_sig_and_log", RuleId::TimingSideChannel);
    assert_unsafe(&rep, "unsafe_crypto_sig_and_log", RuleId::CleartextSecretLogging);
    assert_unsafe(&rep, "unsafe_disabled_jwt_exp", RuleId::JwtExpirationDisabled);
    assert_unsafe(&rep, "unsafe_no_timeout_reqwest_client", RuleId::HttpClientNoTimeout);
    assert_unsafe(&rep, "unsafe_unbounded_spawn_loop", RuleId::UnboundedTokioSpawnLoop);
    assert_unsafe(&rep, "unsafe_toctou_write", RuleId::FilesystemToctou);
}

#[test]
fn fp_regression_v082_unified_rules_and_prover_precision() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        use std::ffi::c_void;
        use std::mem::MaybeUninit;
        use std::sync::Arc;
        use std::time::Duration;

        // 1. WARD-ENVSETVAR-241: sync CLI bootstrap helper vs async/spawn env mutation
        fn safe_sync_cli_env_init() {
            unsafe {
                std::env::remove_var("COMPLETE");
            }
        }
        async fn unsafe_async_env_mutation() {
            std::env::set_var("APP_ENV", "prod");
        }
        fn unsafe_spawned_thread_env_mutation() {
            std::thread::spawn(|| {
                std::env::remove_var("SECRET_KEY");
            });
        }

        // 2. WARD-RAWPTRSEND-235: opaque *mut c_void, C callback fn pointers, Sync-bounded guard vs unsync *mut u8
        struct SafeOpaqueUserData(*mut c_void);
        unsafe impl Send for SafeOpaqueUserData {}
        unsafe impl Sync for SafeOpaqueUserData {}

        struct SafeFfiCallbackHandle {
            userdata: *mut c_void,
            read_cb: Option<extern "C" fn(*mut c_void, *mut u8, usize) -> usize>,
        }
        unsafe impl Send for SafeFfiCallbackHandle {}
        unsafe impl Sync for SafeFfiCallbackHandle {}

        struct SafeMappedGuard<'a, T: ?Sized> {
            ptr: *mut T,
            _m: std::marker::PhantomData<&'a mut T>,
        }
        unsafe impl<'a, T: ?Sized + Sync> Sync for SafeMappedGuard<'a, T> {}

        struct UnsafeMutDataPtr {
            buf: *mut u8,
        }
        unsafe impl Sync for UnsafeMutDataPtr {}

        // 3. WARD-NOAUTOESC-219: full-AST MiniJinja callback with HTML escaping vs global None
        fn safe_minijinja_autoescape_callback(env: &mut minijinja::Environment) {
            env.set_auto_escape_callback(|name| {
                let Some((stem, ext)) = name.rsplit_once('.') else {
                    return AutoEscape::None;
                };
                let ext = match ext {
                    "j2" | "jinja2" => match stem.rsplit_once('.') {
                        Some((_, inner)) => inner,
                        None => return AutoEscape::None,
                    },
                    _ => ext,
                };
                if ["html", "htm", "xml"].iter().any(|s| ext.eq_ignore_ascii_case(s)) {
                    AutoEscape::Html
                } else {
                    minijinja::default_auto_escape_callback(name)
                }
            });
        }
        fn unsafe_minijinja_autoescape_disabled(env: &mut minijinja::Environment) {
            env.set_auto_escape_callback(|_| AutoEscape::None);
        }

        // 4. WARD-UNINITSLICE-229: Arc::new_uninit_slice initialized via *mut slice cast vs uninit assume_init
        async fn safe_arc_uninit_slice_read(read: &mut Reader, len: usize) -> Arc<[u8]> {
            let arc = Arc::<[u8]>::new_uninit_slice(len);
            let mut buf = unsafe { &mut *(Arc::as_ptr(&arc) as *mut [MaybeUninit<u8>]) };
            let _ = read.read_buf(&mut buf).await;
            unsafe { arc.assume_init() }
        }
        fn unsafe_arc_uninit_slice_assume(len: usize) -> Arc<[u8]> {
            let arc = Arc::<[u8]>::new_uninit_slice(len);
            unsafe { arc.assume_init() }
        }

        // 5. WARD-RAWPARTSNULL-231: internal Rust helper vs extern "C" unchecked ptr and explicit null
        fn safe_internal_raw_parts_helper(ptr: *const u8, len: usize) -> &'static [u8] {
            unsafe { std::slice::from_raw_parts(ptr, len) }
        }
        extern "C" fn unsafe_extern_c_raw_parts(ptr: *const u8, len: usize) {
            unsafe {
                let _s = std::slice::from_raw_parts(ptr, len);
            }
        }
        fn unsafe_explicit_null_raw_parts() {
            unsafe {
                let _s = std::slice::from_raw_parts(std::ptr::null::<u8>(), 0);
            }
        }

        // 6. WARD-PANIC-007: splitn(2).next().unwrap(), match-arm len guard, str::find(), Some-wrapped state
        async fn safe_panic_proofs(headers: HeaderMap, Query(q): Query<Req>, trailers: HeaderMap) -> Option<()> {
            let mut parts = q.accept.splitn(2, ';');
            let _first = parts.next().unwrap();

            match parse_ranges(&q.range) {
                Ok(ranges) if ranges.len() == 1 => {
                    let _start = ranges[0];
                }
                _ => {}
            }

            if let Some(i) = q.cookie.find(':') {
                let _left = &q.cookie[..i];
                let _right = &q.cookie[(i + 1)..];
            }

            let mut cur_name = None;
            for (opt_name, _val) in trailers {
                if let Some(n) = opt_name {
                    cur_name = Some(n);
                }
                let _nm = cur_name.as_ref().expect("current header name");
            }
            let _ = headers;
            Some(())
        }
        async fn unsafe_unchecked_header_unwrap(headers: HeaderMap) {
            let _v = headers.get("x-token").unwrap();
        }

        // 7. Err(e) isolation for WARD-LOG-021 and WARD-TIMERSLEEP-127
        async fn safe_err_binding_logging_and_backoff(
            Query(q): Query<Req>,
            file: &mut KeyLog,
            secret_key: &str,
        ) {
            match file.try_write("CLIENT_RANDOM", &q.rand, secret_key) {
                Ok(()) => {}
                Err(e) => {
                    eprintln!("key log write failed: {e}");
                }
            }
            match try_remote(&q.payload).await {
                Ok(_) => {}
                Err(retry) => {
                    let backoff = retry.into_duration();
                    tokio::time::sleep(backoff).await;
                }
            }
        }
        async fn unsafe_direct_secret_log_and_sleep(Query(q): Query<Req>, secret: &str) {
            eprintln!("leaked secret: {}", secret);
            tokio::time::sleep(Duration::from_secs(q.delay_secs)).await;
        }

        // 8. External crate qualified call (`actix_web::body::to_bytes`) & top-level `spawn` collision immunity
        struct LocalEncoder;
        impl LocalEncoder {
            fn to_bytes(&self) {
                let _v: Vec<u8> = Vec::with_capacity(self.n * 8);
            }
        }
        fn spawn(options: &mut u8) {
            unsafe {
                std::ptr::write(options as *mut u8, 1);
            }
        }
        async fn safe_external_to_bytes_and_task_spawn(Query(q): Query<Req>) {
            let body = build_body(&q.name);
            let _bytes = actix_web::body::to_bytes(body).await;
            spawn(async move {
                let _ = q.name;
            });
        }

        // 9. `.map_err(...)` error-closure isolation & paired `for (body, node)` tuple separation
        async fn safe_map_err_and_paired_loop(
            Query(q): Query<Req>,
            remotes: Vec<Remote>,
            client: &reqwest::Client,
        ) -> Result<(), String> {
            let body = Body::inline(q.rule);
            for (payload, remote) in body
                .into_bytes_iter(remotes)
                .map_err(|err| format_err(err, &q.index_uid))?
            {
                let _ = client.post(&remote.url).body(payload).send().await;
            }
            Ok(())
        }
        async fn unsafe_direct_ssrf_post(Query(q): Query<Req>, client: &reqwest::Client) {
            let _ = client.get(&q.target_url).send().await;
        }

        // 10. Server-configured Rocket state & limits vs untrusted alloc
        async fn safe_rocket_state_and_limits(req: &rocket::Request<'_>) {
            let _ctx = req.rocket().state::<AppContext>();
            let lim = req.limits().get("bytes").unwrap_or(1024);
            let _buf: Vec<u8> = Vec::with_capacity(lim);
        }
        async fn unsafe_unbounded_query_alloc(Query(q): Query<Req>) {
            let _buf: Vec<u8> = Vec::with_capacity(q.count);
        }
        "#,
    )]);

    assert_safe(&rep, "safe_sync_cli_env_init");
    assert_safe(&rep, "SafeOpaqueUserData");
    assert_safe(&rep, "SafeFfiCallbackHandle");
    assert_safe(&rep, "SafeMappedGuard");
    assert_safe(&rep, "safe_minijinja_autoescape_callback");
    assert_safe(&rep, "safe_arc_uninit_slice_read");
    assert_safe(&rep, "safe_internal_raw_parts_helper");
    assert_safe(&rep, "safe_panic_proofs");
    assert_safe(&rep, "safe_err_binding_logging_and_backoff");
    assert_safe(&rep, "safe_external_to_bytes_and_task_spawn");
    assert_safe(&rep, "safe_map_err_and_paired_loop");
    assert_safe(&rep, "safe_rocket_state_and_limits");

    assert_unsafe(&rep, "unsafe_async_env_mutation", RuleId::EnvSetVarMultithreadedUb);
    assert_unsafe(&rep, "unsafe_spawned_thread_env_mutation", RuleId::EnvSetVarMultithreadedUb);
    assert_unsafe(&rep, "UnsafeMutDataPtr", RuleId::UnsafeSendSyncRawPtrStruct);
    assert_unsafe(&rep, "unsafe_minijinja_autoescape_disabled", RuleId::TemplateAutoEscapeDisabled);
    assert_unsafe(&rep, "unsafe_arc_uninit_slice_assume", RuleId::MaybeUninitSliceAssumeInitUb);
    assert_unsafe(&rep, "unsafe_extern_c_raw_parts", RuleId::SliceFromRawPartsNullPtrUb);
    assert_unsafe(&rep, "unsafe_explicit_null_raw_parts", RuleId::SliceFromRawPartsNullPtrUb);
    assert_unsafe(&rep, "unsafe_unchecked_header_unwrap", RuleId::RemotePanicDos);
    assert_unsafe(&rep, "unsafe_direct_secret_log_and_sleep", RuleId::CleartextSecretLogging);
    assert_unsafe(&rep, "unsafe_direct_secret_log_and_sleep", RuleId::UntrustedAsyncSleepDos);
    assert_unsafe(&rep, "unsafe_direct_ssrf_post", RuleId::Ssrf);
    assert_unsafe(&rep, "unsafe_unbounded_query_alloc", RuleId::UnboundedAllocation);
}
