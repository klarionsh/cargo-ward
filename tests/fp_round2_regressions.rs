//! Round 2 paired SAFE vs UNSAFE real-world false-positive regression tests.
//!
//! Grounded directly in Klarion-Guard dogfooding and our 40-repository (8.10M Prod LoC)
//! open-source Rust ecosystem audit (Deno, Meilisearch, Nushell, Pingora, Poem, Qdrant,
//! Rocket, Ruff, Rustls, SurrealDB, Tantivy, Tokio, uv, Vector, Zellij and rmcp).
//!
//! Every test proves BOTH:
//!   1. The idiomatic, mathematically guarded benign Rust pattern emits 0 findings.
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
        "EXPECTED {:?} ({}) in `{}` -- actual findings: {:?}",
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
fn fp_round2_crypto_006_and_secret_dataflow_precision() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        use std::collections::HashMap;

        struct Invite {
            workspace_id: u64,
            role: u8,
            invited_email: Option<String>,
        }
        struct StoreInner {
            invites: HashMap<String, Invite>,
            members: HashMap<(u64, u64), u8>,
        }
        struct MemoryStore {
            inner: StoreInner,
        }

        // SAFE (Klarion-Guard): `token_hash` is a HashMap lookup key; comparing non-secret
        // `target_email != user_email` and `*w == ws_id` must NEVER trigger WARD-CRYPTO-006.
        impl MemoryStore {
            pub fn safe_accept_invite(
                &self,
                token_hash: &str,
                user_email: &str,
            ) -> Result<u64, &'static str> {
                let (ws_id, _role, invited_email) = {
                    let inv = self.inner.invites.get(token_hash).ok_or("not found")?;
                    (inv.workspace_id, inv.role, inv.invited_email.clone())
                };
                if let Some(target_email) = invited_email
                    .as_deref()
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                {
                    if target_email.to_ascii_lowercase() != user_email {
                        return Err("email mismatch");
                    }
                }
                let _count = self.inner.members.keys().filter(|(w, _)| *w == ws_id).count();
                Ok(ws_id)
            }

            // UNSAFE: directly comparing `token_hash` with non-constant-time `==`.
            pub fn unsafe_compare_token_hash(&self, token_hash: &str, provided: &str) -> bool {
                token_hash == provided
            }
        }

        // SAFE (Nushell / Ruff / Rustls): compiler/CLI `Signature`, `SignatureScheme`,
        // tuple-annotated `Box<Signature>` and `.certificate_type()` metadata are not secrets.
        struct Signature;
        struct SignatureScheme;

        fn safe_compiler_signature_parse(
            signature: &Signature,
            signature_schemes: &[SignatureScheme],
            negotiated_type: u8,
            contents: &[u8],
            kw: &[u8],
        ) -> bool {
            let (local_sig, _skip): (Option<(Box<Signature>, usize)>, usize) = (None, 0);
            let _ = (signature, signature_schemes, local_sig);
            let cert_ok = identity.certificate_type() != negotiated_type;
            cert_ok && contents == kw
        }

        // UNSAFE: byte-slice cryptographic `signature: &[u8]` compared with `!=`.
        fn unsafe_crypto_signature_eq(signature: &[u8], expected: &[u8]) -> bool {
            signature != expected
        }

        // SAFE (SurrealDB): comparing JSON `"mediaType"` field against a media-type constant.
        const ENVELOPE_MEDIA_TYPE: &str = "application/vnd.dev.sigstore.bundle+json";
        fn safe_sigstore_media_type(signature: &[u8]) -> bool {
            let json: serde_json::Value = serde_json::from_slice(signature).unwrap_or_default();
            json["mediaType"] != ENVELOPE_MEDIA_TYPE
        }

        // SAFE (Deno): `assign_highest_satisfying` (contains "sign_" only inside "assign_")
        // and `hmac_jwk_alg` (returns algorithm identifier, not an HMAC digest).
        fn assign_highest_satisfying(pkg: &str) -> String {
            pkg.to_string()
        }
        fn hmac_jwk_alg(hash: &str) -> &'static str {
            match hash {
                "SHA-256" => "HS256",
                _ => "HS512",
            }
        }
        fn safe_assign_and_alg_compare(pkg: &str, alg: &str, current: &str) -> bool {
            let target_version = assign_highest_satisfying(pkg);
            tracing::debug!("selected: {}", target_version);
            let expected_alg = hmac_jwk_alg("SHA-256");
            target_version != current && alg != expected_alg
        }

        // UNSAFE: genuine `sign_payload` helper returning a MAC compared with `==`.
        fn sign_payload(secret: &[u8], msg: &[u8]) -> Vec<u8> {
            let _ = (secret, msg);
            vec![1, 2, 3]
        }
        fn unsafe_signed_mac_eq(secret: &[u8], msg: &[u8], provided: &[u8]) -> bool {
            let expected = sign_payload(secret, msg);
            expected == provided
        }

        // SAFE (uv): struct destructuring non-secret `*_error` sibling field from credential gatherer.
        struct Gathered {
            credentials: String,
            trusted_publishing_error: Option<String>,
        }
        fn gather_creds(password: Option<String>) -> Gathered {
            Gathered {
                credentials: password.unwrap_or_default(),
                trusted_publishing_error: Some("oidc unavailable".into()),
            }
        }
        fn safe_log_sibling_error(password: Option<String>) {
            let Gathered {
                credentials: _,
                trusted_publishing_error,
            } = gather_creds(password);
            if let Some(err) = trusted_publishing_error {
                tracing::trace!("Error trace: {err:?}");
            }
        }

        // UNSAFE: renaming a secret struct field to `err` must STILL stay tainted and flag WARD-LOG-021.
        fn unsafe_log_renamed_secret_field(password: Option<String>) {
            let Gathered {
                credentials: err,
                trusted_publishing_error: _,
            } = gather_creds(password);
            tracing::trace!("Leaked credential: {err}");
        }

        // UNSAFE: logging `password` directly in `trace!`.
        fn unsafe_log_password(password: String) {
            tracing::trace!("Publishing with password: {password}");
        }
        "#,
    )]);

    assert_safe(&rep, "safe_accept_invite");
    assert_safe(&rep, "safe_compiler_signature_parse");
    assert_safe(&rep, "safe_sigstore_media_type");
    assert_safe(&rep, "safe_assign_and_alg_compare");
    assert_safe(&rep, "safe_log_sibling_error");

    assert_unsafe(&rep, "unsafe_compare_token_hash", RuleId::TimingSideChannel);
    assert_unsafe(&rep, "unsafe_crypto_signature_eq", RuleId::TimingSideChannel);
    assert_unsafe(&rep, "unsafe_signed_mac_eq", RuleId::TimingSideChannel);
    assert_unsafe(
        &rep,
        "unsafe_log_renamed_secret_field",
        RuleId::CleartextSecretLogging,
    );
    assert_unsafe(&rep, "unsafe_log_password", RuleId::CleartextSecretLogging);
}

#[test]
fn fp_round2_ssrf_alloc_utf8_and_interproc_return_mask() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        use std::collections::HashMap;
        use std::path::{Path, PathBuf};

        // 1. WARD-SSRF-004: dominating `if validate_siem_endpoint(...).is_err() { return ...; }`
        //    (Klarion-Guard `deliver_to_siem`) vs unvalidated `TcpStream::connect`.
        fn validate_siem_endpoint(_ep: &str) -> Result<(), &'static str> {
            Ok(())
        }
        async fn safe_validated_siem_connect(Query(q): Query<Req>) -> Result<(), &'static str> {
            if validate_siem_endpoint(&q.endpoint).is_err() {
                return Err("blocked");
            }
            let _ = tokio::net::TcpStream::connect(&q.endpoint).await;
            Ok(())
        }
        async fn unsafe_unvalidated_tcp_connect(Query(q): Query<Req>) {
            let _ = tokio::net::TcpStream::connect(&q.endpoint).await;
        }

        // 2. WARD-SSRF-004: `client_*` HashMap field `.get()` (Zellij) + `Request::builder().header()`
        //    (Deno) + outbound `HttpClient::send` wrapper (Vector) + `http::uri::PathAndQuery` (Meilisearch).
        struct ConnectionTable {
            client_session_token_hash: HashMap<String, String>,
        }
        impl ConnectionTable {
            fn lookup_client(&self, id: &str) -> Option<&String> {
                self.client_session_token_hash.get(id)
            }
        }
        async fn safe_client_map_lookup(Query(q): Query<Req>, tbl: &ConnectionTable) {
            let _ = tbl.lookup_client(&q.id);
        }
        async fn safe_request_builder_fixed_uri(headers: HeaderMap, client: &Client) {
            let mut builder = http::Request::builder()
                .method("PUT")
                .uri("https://storage.internal.example/objects/fixed");
            for (k, v) in headers.iter() {
                builder = builder.header(k, v);
            }
            let req = builder.body(vec![]).unwrap();
            let _ = client.request(req).await;
        }
        struct HttpClient {
            inner: Client,
        }
        impl HttpClient {
            pub async fn safe_outbound_send(&self, request: http::Request<Vec<u8>>) {
                let _ = self.inner.request(request).await;
            }
        }
        fn url_from_base_and_route(base: &str, route: http::uri::PathAndQuery) -> String {
            format!("{base}{route}")
        }
        async fn safe_path_and_query_proxy(Query(q): Query<Req>, client: &Client) -> Result<(), ()> {
            let route = http::uri::PathAndQuery::try_from(format!("/indexes/{}/docs", q.index))
                .map_err(|_| ())?;
            let url = url_from_base_and_route("https://replica.internal", route);
            let _ = client.get(url).send().await;
            Ok(())
        }
        async fn unsafe_direct_http_client_get(Query(q): Query<Req>, client: &Client) {
            let _ = client.get(&q.target_url).send().await;
        }

        // 3. WARD-OOMALLOC-046 & WARD-UNCHECKEDUTF8-087 (Klarion-Guard `pct_decode_pass` -> `pct_decode_lower`,
        //    Deno length-sum alloc, Ruff `TypedDictConstructorForm`).
        fn hex_val(b: u8) -> Option<u8> {
            Some(b & 0xf)
        }
        fn pct_decode_pass(b: &[u8], decode_plus: bool) -> Vec<u8> {
            let n = b.len();
            let mut out = Vec::with_capacity(n);
            let mut i = 0usize;
            while i < n {
                let ch = b[i];
                if ch == b'%' && i + 2 < n {
                    if let (Some(h1), Some(h2)) = (hex_val(b[i + 1]), hex_val(b[i + 2])) {
                        let mut val = (h1 << 4) | h2;
                        if (0x20..=0x7E).contains(&val) {
                            if (b'A'..=b'Z').contains(&val) {
                                val += 32;
                            }
                            out.push(val);
                            i += 3;
                            continue;
                        }
                    }
                }
                if decode_plus && ch == b'+' {
                    out.push(b' ');
                } else if ch.is_ascii_uppercase() {
                    out.push(ch + 32);
                } else if ch < 0x80 {
                    out.push(ch);
                } else {
                    out.push(b'?');
                }
                i += 1;
            }
            out
        }
        fn safe_pct_decode_lower(text: &str) -> String {
            let b = text.as_bytes();
            let n = b.len().min(1024);
            let pass1 = pct_decode_pass(&b[..n], true);
            let final_bytes = if pass1.contains(&b'%') {
                pct_decode_pass(&pass1, false)
            } else {
                pass1
            };
            unsafe { String::from_utf8_unchecked(final_bytes) }
        }
        fn safe_cli_ascii_decode() {
            let args: Vec<String> = std::env::args().collect();
            let _ = safe_pct_decode_lower(&args[1]);
        }
        fn unguarded_copy_bytes(b: &[u8]) -> Vec<u8> {
            let mut out = Vec::new();
            for &ch in b {
                out.push(ch);
            }
            out
        }
        fn unsafe_unchecked_utf8_passthrough() {
            let args: Vec<String> = std::env::args().collect();
            let raw = unguarded_copy_bytes(args[1].as_bytes());
            let _ = unsafe { String::from_utf8_unchecked(raw) };
        }
        struct TypedDictConstructorForm<T>(T);
        fn safe_non_http_form_alloc(form: TypedDictConstructorForm<usize>) -> Vec<u8> {
            Vec::with_capacity(form.0)
        }
        async fn unsafe_unbounded_http_form_alloc(Form(f): Form<CountReq>) -> Vec<u8> {
            Vec::with_capacity(f.count)
        }

        // 4. Positional `return_param_mask` + `.filter()` predicate isolation (Qdrant `audit_reader`)
        //    and `url::Url::join` vs `PathBuf::join` (Deno) + `Uuid` param (Meilisearch).
        fn filter_files_by_query<'a>(files: &'a [PathBuf], query: &Req) -> Vec<&'a PathBuf> {
            files
                .iter()
                .filter(|p| p.to_string_lossy().len() > query.min_len)
                .collect()
        }
        async fn safe_filtered_audit_files(Query(q): Query<Req>, log_files: &[PathBuf]) {
            let matched = filter_files_by_query(log_files, &q);
            for path in matched {
                let _ = std::fs::File::open(path);
            }
        }
        fn safe_url_join_redirect(headers: HeaderMap, base_url: &url::Url) {
            if let Some(loc) = headers.get("location").and_then(|v| v.to_str().ok()) {
                let _ = base_url.join(loc);
            }
        }
        fn select_second_arg(_safe: &str, evil: &str) -> String {
            evil.to_string()
        }
        async fn unsafe_interproc_tainted_path_return(Query(q): Query<Req>) {
            let chosen = select_second_arg("safe.txt", &q.filename);
            let _ = std::fs::File::open(chosen);
        }
        "#,
    )]);

    assert_safe(&rep, "safe_validated_siem_connect");
    assert_safe(&rep, "safe_client_map_lookup");
    assert_safe(&rep, "safe_request_builder_fixed_uri");
    assert_safe(&rep, "safe_outbound_send");
    assert_safe(&rep, "safe_path_and_query_proxy");
    assert_safe(&rep, "safe_cli_ascii_decode");
    assert_safe(&rep, "safe_non_http_form_alloc");
    assert_safe(&rep, "safe_filtered_audit_files");
    assert_safe(&rep, "safe_url_join_redirect");

    assert_unsafe(&rep, "unsafe_unvalidated_tcp_connect", RuleId::Ssrf);
    assert_unsafe(&rep, "unsafe_direct_http_client_get", RuleId::Ssrf);
    assert_unsafe(
        &rep,
        "unsafe_unchecked_utf8_passthrough",
        RuleId::UncheckedUtf8FromUntrusted,
    );
    assert_unsafe(
        &rep,
        "unsafe_unbounded_http_form_alloc",
        RuleId::UnboundedAllocation,
    );
    assert_unsafe(
        &rep,
        "unsafe_interproc_tainted_path_return",
        RuleId::PathTraversal,
    );
}

#[test]
fn fp_round2_unsafe_ffi_panic_auth_bodylimit_and_graphql() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        use std::ffi::CString;
        use std::fs::File;

        // 1. WARD-NULTERM-081: `&CString` param (Pingora) vs `&str` param.
        unsafe fn safe_cstring_param_ffi(name: &CString) {
            let _ = libc::getpwnam(name.as_ptr() as *const libc::c_char);
        }
        unsafe fn unsafe_str_param_ffi(name: &str) {
            let _ = libc::getpwnam(name.as_ptr() as *const libc::c_char);
        }

        // 2. WARD-ENUMCAST-176: `(0..=13).contains(&num)` range guard (Tantivy) vs unguarded transmute.
        #[repr(u8)]
        enum Kind { A = 0, B = 1 }
        fn safe_range_contains_transmute(num: u8) -> Result<Kind, ()> {
            if (0..=1).contains(&num) {
                Ok(unsafe { std::mem::transmute::<u8, Kind>(num) })
            } else {
                Err(())
            }
        }
        fn unsafe_unguarded_kind_transmute(num: u8) -> Kind {
            unsafe { std::mem::transmute::<u8, Kind>(num) }
        }

        // 3. WARD-OOBWRITE-083: safe `File::set_len` outside `unsafe` (Qdrant) + exact-capacity
        //    `Vec::with_capacity(n)` -> `unsafe { v.set_len(n) }` (Deno) vs unbounded `set_len`.
        fn safe_file_set_len(f: &File) {
            let args: Vec<String> = std::env::args().collect();
            let cap: u64 = args[1].parse().unwrap_or(1024);
            let _ = f.set_len(cap);
        }
        async fn safe_exact_cap_vec_set_len(headers: &[&[u8]]) -> Vec<u8> {
            let byte_len: usize = headers.iter().map(|h| h.len()).sum();
            let mut bytes = Vec::with_capacity(byte_len);
            unsafe {
                bytes.set_len(byte_len);
            }
            bytes
        }
        async fn unsafe_unbounded_vec_set_len(Query(q): Query<Req>, buf: &mut Vec<u8>) {
            unsafe {
                buf.set_len(q.len);
            }
        }

        // 4. WARD-PANIC-007: `if x.is_none() { return ...; }` (Deno/Poem), `req.extensions().get::<T>()`
        //    (Poem), trusted `self.route_map.get(&req.method())` (Rocket) vs unchecked `.unwrap()`.
        async fn safe_is_none_guarded_unwrap(
            Query(q): Query<Req>,
            req: poem::Request,
            routes: &std::collections::HashMap<String, Vec<usize>>,
            table: &[u8],
        ) -> Result<(), ()> {
            let maybe = q.session_id.clone();
            if maybe.is_none() {
                return Err(());
            }
            let _id = maybe.unwrap();
            if let Some(ext) = req.extensions().get::<String>() {
                let _parsed: usize = ext.parse().unwrap();
            }
            let _ = routes
                .get(&q.method)
                .into_iter()
                .flat_map(|ids| ids.iter().map(|&idx| table[idx]));
            Ok(())
        }
        async fn unsafe_unguarded_opt_unwrap(Query(q): Query<Req>) -> String {
            q.session_id.unwrap()
        }

        // 5. WARD-DROPABORT-134: fixed-length slice `[off..off + 2].try_into().unwrap()` (Rustls)
        //    vs fallible `.unwrap()` in `Drop`.
        struct SafeLenPrefix {
            buf: Vec<u8>,
            off: usize,
        }
        impl Drop for SafeLenPrefix {
            fn drop(&mut self) {
                let out: &mut [u8; 2] = (&mut self.buf[self.off..self.off + 2])
                    .try_into()
                    .unwrap();
                *out = [0, 1];
            }
        }
        struct UnsafeDropUnwrap(Option<u32>);
        impl Drop for UnsafeDropUnwrap {
            fn drop(&mut self) {
                let _ = self.0.take().unwrap();
            }
        }

        // 6. WARD-FFIPANIC-039: NaN-guarded `f64::partial_cmp` in `extern "C"` (Tantivy) vs raw unwrap.
        extern "C" fn safe_nan_guarded_ffi_cmp(lhs: f64, rhs: i64) -> i8 {
            if lhs.is_nan() {
                return 0;
            }
            let _ord = lhs.partial_cmp(&(rhs as f64)).unwrap();
            1
        }
        extern "C" fn unsafe_raw_ffi_unwrap(val: Option<i32>) -> i32 {
            val.unwrap()
        }

        // 7. WARD-RAWPTRSEND-235: ZST unit marker `*mut ()` (Tokio `SyncNotSend`) vs `*mut u8`.
        struct SafeZstMarker(*mut ());
        unsafe impl Sync for SafeZstMarker {}

        struct UnsafeMutData(*mut u8);
        unsafe impl Sync for UnsafeMutData {}

        // 8. WARD-BODYLIMIT-045 & WARD-AUTH-009 (SurrealDB): `DefaultBodyLimit::disable()` paired with
        //    `RequestBodyLimitLayer::new(...)` and `Extension<Session>` vs bare disable / unauthed route.
        async fn safe_authed_sql_handler(
            Extension(_session): Extension<Session>,
            _body: Bytes,
        ) -> &'static str {
            "ok"
        }
        async fn unsafe_unauthed_sql_handler(_body: Bytes) -> &'static str {
            "ok"
        }
        fn safe_router_custom_body_limit() {
            let _r = axum::Router::new()
                .route("/sql", axum::routing::post(safe_authed_sql_handler))
                .route_layer(axum::extract::DefaultBodyLimit::disable())
                .layer(tower_http::limit::RequestBodyLimitLayer::new(1024 * 1024));
        }
        fn unsafe_router_disabled_body_limit() {
            let _r = axum::Router::new()
                .route("/unauthed", axum::routing::post(unsafe_unauthed_sql_handler))
                .route_layer(axum::extract::DefaultBodyLimit::disable());
        }

        // 9. WARD-GQLINJ-162: plain English audit log starting with "Subscription" (Klarion-Guard)
        //    vs actual GraphQL `format!("mutation {{ ... }}", x)`.
        async fn safe_english_subscription_log(Query(q): Query<Req>) -> String {
            format!("Subscription status '{}' downgraded workspace to plan 'none'", q.status)
        }
        async fn unsafe_graphql_mutation_format(Query(q): Query<Req>) -> String {
            format!("mutation {{ updatePlan(status: \"{}\") {{ ok }} }}", q.status)
        }

        // 10. WARD-OOBREAD-084: sync Win32 PE `read_resource` helper (uv) vs `#[resource]` MCP handler.
        fn read_resource(handle: HMODULE, size: u32) -> Option<Vec<u8>> {
            let ptr = lock_resource(handle);
            if ptr.is_null() {
                return None;
            }
            Some(unsafe { std::slice::from_raw_parts(ptr, size as usize).to_vec() })
        }
        #[resource]
        async fn unsafe_mcp_read_resource(uri: String) {
            let _ = reqwest::get(&uri).await;
        }
        "#,
    )]);

    assert_safe(&rep, "safe_cstring_param_ffi");
    assert_safe(&rep, "safe_range_contains_transmute");
    assert_safe(&rep, "safe_file_set_len");
    assert_safe(&rep, "safe_exact_cap_vec_set_len");
    assert_safe(&rep, "safe_is_none_guarded_unwrap");
    assert_safe(&rep, "SafeLenPrefix::drop");
    assert_safe(&rep, "safe_nan_guarded_ffi_cmp");
    assert_safe(&rep, "SafeZstMarker");
    assert_safe(&rep, "safe_authed_sql_handler");
    assert_safe(&rep, "safe_router_custom_body_limit");
    assert_safe(&rep, "safe_english_subscription_log");
    assert_safe(&rep, "read_resource");

    assert_unsafe(&rep, "unsafe_str_param_ffi", RuleId::FfiMissingNullTerminator);
    assert_unsafe(
        &rep,
        "unsafe_unguarded_kind_transmute",
        RuleId::UnsafeIntToEnumTransmute,
    );
    assert_unsafe(
        &rep,
        "unsafe_unbounded_vec_set_len",
        RuleId::UnsafeOutOfBoundsWrite,
    );
    assert_unsafe(&rep, "unsafe_unguarded_opt_unwrap", RuleId::RemotePanicDos);
    assert_unsafe(&rep, "UnsafeDropUnwrap::drop", RuleId::PanicInsideDropImpl);
    assert_unsafe(&rep, "unsafe_raw_ffi_unwrap", RuleId::FfiUncaughtPanicUb);
    assert_unsafe(
        &rep,
        "UnsafeMutData",
        RuleId::UnsafeSendSyncRawPtrStruct,
    );
    assert_unsafe(
        &rep,
        "unsafe_router_disabled_body_limit",
        RuleId::DisabledBodyLimit,
    );
    assert_unsafe(&rep, "unsafe_unauthed_sql_handler", RuleId::MissingRouteAuth);
    assert_unsafe(
        &rep,
        "unsafe_graphql_mutation_format",
        RuleId::GraphqlDynamicQueryFormat,
    );
    assert_unsafe(
        &rep,
        "unsafe_mcp_read_resource",
        RuleId::McpResourceReadUnvalidatedUri,
    );
}

#[test]
fn ffi_panic_unwind_default_allows_catch_unwind_and_flags_raw_panic() {
    let rep = analyze_files(&[
        (
            "Cargo.toml",
            r#"
            [package]
            name = "ffi-unwind-demo"
            version = "0.1.0"
            edition = "2021"
            "#,
        ),
        (
            "src/lib.rs",
            r#"
            #[no_mangle]
            pub extern "C" fn safe_unwind_catch_unwind(x: Option<i32>) -> i32 {
                std::panic::catch_unwind(|| x.unwrap()).unwrap_or(-1)
            }

            #[no_mangle]
            pub extern "C" fn vuln_unwind_no_catch(x: Option<i32>) -> i32 {
                x.unwrap()
            }
            "#,
        ),
    ]);

    assert_safe(&rep, "safe_unwind_catch_unwind");
    assert_unsafe(&rep, "vuln_unwind_no_catch", RuleId::FfiUncaughtPanicUb);
    let f = rep
        .findings
        .iter()
        .find(|f| f.rule == RuleId::FfiUncaughtPanicUb && f.function.contains("vuln_unwind_no_catch"))
        .expect("expected WARD-FFIPANIC-039 on vuln_unwind_no_catch");
    assert!(
        f.witness.contains("1.81+"),
        "expected Rust 1.81+ abort-on-FFI note in witness, got: {}",
        f.witness
    );
}

#[test]
fn ffi_panic_abort_profile_rejects_ineffective_catch_unwind_and_accepts_fallible_error_code() {
    // 1. Single-crate Cargo.toml with `[profile.release] panic = "abort"`
    let rep_release_abort = analyze_files(&[
        (
            "Cargo.toml",
            r#"
            [package]
            name = "ffi-abort-demo"
            version = "0.1.0"
            edition = "2021"

            [profile.release]
            panic = "abort"
            "#,
        ),
        (
            "src/lib.rs",
            r#"
            #[no_mangle]
            pub extern "C" fn vuln_abort_catch_unwind_unwrap(x: Option<i32>) -> i32 {
                std::panic::catch_unwind(|| x.unwrap()).unwrap_or(-1)
            }

            #[no_mangle]
            pub extern "C" fn vuln_abort_catch_unwind_panic_macro(bad: bool) -> i32 {
                std::panic::catch_unwind(|| {
                    if bad {
                        panic!("fatal ffi state");
                    }
                    0
                })
                .unwrap_or(-1)
            }

            #[no_mangle]
            pub extern "C" fn vuln_abort_raw_expect(x: Option<i32>) -> i32 {
                x.expect("non-null value")
            }

            #[no_mangle]
            pub extern "C" fn safe_abort_fallible_match(ptr: *const u8, len: usize) -> i32 {
                if ptr.is_null() {
                    return -1;
                }
                let bytes = unsafe { std::slice::from_raw_parts(ptr, len) };
                match std::str::from_utf8(bytes) {
                    Ok(s) => s.len() as i32,
                    Err(_) => -2,
                }
            }
            "#,
        ),
    ]);

    assert_safe(&rep_release_abort, "safe_abort_fallible_match");
    assert_unsafe(
        &rep_release_abort,
        "vuln_abort_catch_unwind_unwrap",
        RuleId::FfiUncaughtPanicUb,
    );
    assert_unsafe(
        &rep_release_abort,
        "vuln_abort_catch_unwind_panic_macro",
        RuleId::FfiUncaughtPanicUb,
    );
    assert_unsafe(
        &rep_release_abort,
        "vuln_abort_raw_expect",
        RuleId::FfiUncaughtPanicUb,
    );

    let caught_unwrap = rep_release_abort
        .findings
        .iter()
        .find(|f| {
            f.rule == RuleId::FfiUncaughtPanicUb
                && f.function.contains("vuln_abort_catch_unwind_unwrap")
        })
        .unwrap();
    assert!(
        caught_unwrap.detail.contains("[profile.release]")
            && caught_unwrap.detail.contains("panic = \"abort\"")
            && caught_unwrap.detail.contains("no-op"),
        "expected detail to explain ineffective catch_unwind under [profile.release] panic = \"abort\", got: {}",
        caught_unwrap.detail
    );

    let raw_expect = rep_release_abort
        .findings
        .iter()
        .find(|f| f.rule == RuleId::FfiUncaughtPanicUb && f.function.contains("vuln_abort_raw_expect"))
        .unwrap();
    assert!(
        !raw_expect.detail.contains("without `catch_unwind`")
            && raw_expect.detail.contains("panic = \"abort\""),
        "must not tell user to add catch_unwind when panic = \"abort\" is set, got: {}",
        raw_expect.detail
    );

    // 2. Workspace root Cargo.toml with `[profile.dev] panic = "abort"` and member crate scanned directly
    let ws_dir = TempDir::new().unwrap();
    std::fs::write(
        ws_dir.path().join("Cargo.toml"),
        r#"
        [workspace]
        members = ["crates/ffi-member"]

        [profile.dev]
        panic = "abort"
        "#,
    )
    .unwrap();
    let member_dir = ws_dir.path().join("crates/ffi-member");
    std::fs::create_dir_all(member_dir.join("src")).unwrap();
    std::fs::write(
        member_dir.join("Cargo.toml"),
        r#"
        [package]
        name = "ffi-member"
        version = "0.1.0"
        edition = "2021"
        "#,
    )
    .unwrap();
    std::fs::write(
        member_dir.join("src/lib.rs"),
        r#"
        #[no_mangle]
        pub extern "C" fn member_catch_unwind_under_ws_abort(x: Option<i32>) -> i32 {
            std::panic::catch_unwind(|| x.unwrap()).unwrap_or(-1)
        }

        #[no_mangle]
        pub extern "C" fn member_safe_option_match(x: Option<i32>) -> i32 {
            match x {
                Some(v) => v,
                None => -1,
            }
        }
        "#,
    )
    .unwrap();

    let rep_member = analyze_path(&member_dir, false).1;
    assert_safe(&rep_member, "member_safe_option_match");
    assert_unsafe(
        &rep_member,
        "member_catch_unwind_under_ws_abort",
        RuleId::FfiUncaughtPanicUb,
    );
}

#[test]
fn ffi_panic_advisory_and_explain_distinguish_unwind_vs_abort() {
    let rem = cargo_ward::prover::remediation_for(RuleId::FfiUncaughtPanicUb);
    assert!(rem.contains("panic = \"unwind\""), "remediation missing unwind guidance: {rem}");
    assert!(rem.contains("panic = \"abort\""), "remediation missing abort guidance: {rem}");
    assert!(rem.contains("no-op"), "remediation should explain catch_unwind is a no-op under abort: {rem}");

    let idiom = cargo_ward::prover::safe_rust_idiom(RuleId::FfiUncaughtPanicUb);
    assert!(idiom.contains("panic = \"abort\"") && idiom.contains("match"));

    let hints = cargo_ward::prover::proof_guard_hints(RuleId::FfiUncaughtPanicUb).join("\n");
    assert!(hints.contains("panic = \"unwind\"") && hints.contains("panic = \"abort\""));
}
