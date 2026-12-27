//! Comprehensive paired UNSAFE vs SAFE verification suite for cargo-ward v0.8.3 rulepack expansion
//! (WARD-242 through WARD-281: Financial/Web3/Crypto, Wasm/Embedded/eBPF, Cloud-Native K8s/AWS/gRPC/GraphQL,
//! Deep Rust Memory/Atomics UB and 2026 AI Agent Frameworks).
//!
//! Every single one of the 40 new CWE rules has BOTH:
//!   1. Realistic vulnerable Rust code that MUST detect the exact `RuleId`.
//!   2. Realistic hardened/idiomatic Rust code that MUST produce 0 findings.

use cargo_ward::analyze_path;
use cargo_ward::ir::RuleId;
use cargo_ward::prover::{concrete_witness, remediation_for, VerificationReport};
use cargo_ward::registry::RuleRegistry;
use std::collections::HashSet;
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

fn assert_detected(rep: &VerificationReport, scope: &str, rule: RuleId) {
    assert!(
        rep.findings.iter().any(|f| {
            f.rule == rule
                && (f.function.contains(scope)
                    || f.span.file.to_string_lossy().contains(scope))
        }),
        "EXPECTED {:?} ({}) in `{}` -- actual findings in `{}`: {:?}",
        rule,
        rule.code(),
        scope,
        scope,
        rep.findings
            .iter()
            .filter(|f| {
                f.function.contains(scope) || f.span.file.to_string_lossy().contains(scope)
            })
            .map(|f| (&f.code, &f.function, &f.detail))
            .collect::<Vec<_>>()
    );
}

fn assert_clean(rep: &VerificationReport, scope: &str) {
    let hits: Vec<_> = rep
        .findings
        .iter()
        .filter(|f| {
            f.function == scope
                || f.function.ends_with(&format!("::{scope}"))
                || f.function.starts_with(&format!("{scope}."))
                || f.function.starts_with(&format!("{scope}::"))
                || f.function.ends_with(&format!("for {scope}"))
                || f.function.contains(&format!("`{scope}`"))
        })
        .map(|f| (&f.code, &f.function, &f.detail))
        .collect();
    assert!(
        hits.is_empty(),
        "FALSE POSITIVE in safe `{scope}`: {hits:?}"
    );
}

#[test]
fn verifies_v083_registry_281_rules_5150_plus_matchers_and_metadata() {
    let reg = RuleRegistry::builtin();
    let st = reg.stats();
    assert_eq!(RuleId::ALL.len(), 281);
    assert_eq!(st.cwe_rules, 281);
    assert!(
        st.total_concrete_rules() >= 5150,
        "expected >= 5150 concrete matchers, got {}",
        st.total_concrete_rules()
    );

    let mut codes = HashSet::new();
    for &rule in RuleId::ALL {
        assert!(
            codes.insert(rule.code()),
            "duplicate rule code {}",
            rule.code()
        );
        assert!(rule.cwe().starts_with("CWE-"), "bad CWE on {:?}", rule);
        assert!(!rule.title().is_empty());
        assert!(!rule.domain().is_empty());
        assert!(!concrete_witness(rule, "v", "s").is_empty());
        assert!(!remediation_for(rule).is_empty());
        assert_eq!(RuleId::from_code(rule.code()), Some(rule));
    }

    // Verify modern 2026 AI & Fintech secret patterns dynamically (no raw secret literals in source)
    let nv_key = concat!("nvapi-", "9ZxQ2mK8vLpR4nW7cB1tY6fH3jD5sA0eU8wX2qV4kM7nP1rT");
    assert!(reg.detect_secret_literal("NIM_KEY", nv_key).is_some());
    let ls_key = concat!("lsv2_pt_", "9a8b7c6d5e4f3a2b1c0d9e8f7a6b5c4d_1234abcd");
    assert!(reg.detect_secret_literal("LANGSMITH", ls_key).is_some());
    let qdr_key = concat!("qdr_live_", "K9mP4xR7vN2qW8tL5bF1hJ6dC3yS0eA9zU4");
    assert!(reg.detect_secret_literal("QDRANT", qdr_key).is_some());
}

#[test]
fn proves_family1_financial_web3_and_advanced_crypto_ward_242_to_251() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        // --- WARD-242: FloatMoneyArithmetic ---
        struct UnsafeInvoice {
            amount_usd: f64,
            fee_amount: f32,
        }
        fn unsafe_float_money_calc(price_cents: f64, fee_amount: f64) -> f64 {
            price_cents + fee_amount
        }
        struct SafeInvoice {
            amount_usd: Decimal,
            price_cents: i64,
        }
        struct SafeShaderUniform {
            exposure: f32,
            color_balance: f64,
        }
        fn safe_decimal_and_graphics(amount_cents: i64, fee_cents: i64, balance_factor: f64) -> (i64, f64) {
            let total = amount_cents.saturating_add(fee_cents);
            let normalized = balance_factor * 0.5;
            (total, normalized)
        }

        // --- WARD-243: NonCryptoRngForKeygen ---
        fn unsafe_thread_rng_keygen() {
            let mut rng = rand::thread_rng();
            let _k = Aes256Gcm::generate_key(&mut rng);
            let mut aes_key = [0u8; 32];
            rng.fill_bytes(&mut aes_key);
        }
        fn safe_osrng_keygen() {
            let _k = Aes256Gcm::generate_key(&mut OsRng);
            let mut aes_key = [0u8; 32];
            getrandom::getrandom(&mut aes_key).unwrap();
        }

        // --- WARD-244: MissingZeroizeOnKeyStruct ---
        struct UnsafeWalletSeed {
            raw: [u8; 32],
            phrase: String,
        }
        #[derive(Zeroize, ZeroizeOnDrop)]
        struct SafeDerivedWalletSeed {
            raw: [u8; 32],
            phrase: String,
        }
        struct SafeManualDropWalletSeed {
            raw: [u8; 32],
        }
        impl Drop for SafeManualDropWalletSeed {
            fn drop(&mut self) {
                self.raw.zeroize();
            }
        }
        struct SafeWrappedSigningKey {
            raw: Zeroizing<[u8; 32]>,
        }
        struct SafeClientSessionKey {
            config_hash: [u8; 32],
        }

        // --- WARD-245: JwtMissingAudOrIssValidation ---
        fn unsafe_jwt_disable_aud() {
            let mut v = Validation::new(Algorithm::RS256);
            v.validate_aud = false;
        }
        fn unsafe_jwt_wildcard_iss() {
            let mut v = Validation::new(Algorithm::EdDSA);
            v.set_issuer(&["*"]);
        }
        fn safe_jwt_pinned_aud_iss() {
            let mut v = Validation::new(Algorithm::RS256);
            v.set_audience(&["https://api.klarion.sh"]);
            v.set_issuer(&["https://auth.klarion.sh"]);
        }

        // --- WARD-246: WeakPasswordKdfParams ---
        fn unsafe_weak_kdf_params(pw: &[u8], salt: &[u8]) {
            let _p = argon2::ParamsBuilder::new().m_cost(4096).t_cost(2).build();
            let _sc = scrypt::Params::new(10, 8, 1, 32);
            let mut dk = [0u8; 32];
            pbkdf2::pbkdf2_hmac::<Sha256>(pw, salt, 5_000, &mut dk);
        }
        fn safe_strong_kdf_params(pw: &[u8], salt: &[u8]) {
            let _p = argon2::ParamsBuilder::new().m_cost(65536).t_cost(3).build();
            let _sc = scrypt::Params::new(15, 8, 1, 32);
            let mut dk = [0u8; 32];
            pbkdf2::pbkdf2_hmac::<Sha256>(pw, salt, 600_000, &mut dk);
        }

        // --- WARD-247: RustlsInsecureAlpnOrMinProtocol ---
        fn unsafe_rustls_weak_protocol_and_verifier() {
            let _c1 = rustls::ClientConfig::builder_with_protocol_versions(&[&rustls::version::TLS11]);
            let _c2 = rustls::ClientConfig::builder()
                .dangerous()
                .with_custom_certificate_verifier(Arc::new(EmptyVerifier));
        }
        fn safe_rustls_modern_config(roots: RootCertStore) {
            let _c = rustls::ClientConfig::builder_with_protocol_versions(&[&rustls::version::TLS13])
                .with_root_certificates(roots)
                .with_no_client_auth();
        }

        // --- WARD-248: EcdsaNoncePredictableOrReuse ---
        fn unsafe_ecdsa_static_and_reused_nonce(sk: &Scalar, k: &Scalar, z1: &[u8], z2: &[u8]) {
            let _s0 = k256::ecdsa::hazmat::sign_prehashed(sk, Scalar::ONE, z1);
            let _s1 = k256::ecdsa::hazmat::sign_prehashed(sk, k, z1);
            let _s2 = k256::ecdsa::hazmat::sign_prehashed(sk, k, z2);
        }
        fn safe_ecdsa_rfc6979_signing(signing_key: &SigningKey, msg: &[u8]) {
            let _sig = signing_key.sign(msg);
        }

        // --- WARD-249: RsaPkcs1v15BleichenbacherPadding ---
        fn unsafe_rsa_pkcs1v15_encrypt(pub_key: &RsaPublicKey, priv_key: &RsaPrivateKey, data: &[u8]) {
            let _ct = pub_key.encrypt(&mut OsRng, Pkcs1v15Encrypt, data);
            let _pt = priv_key.private_decrypt(data, &mut buf, Padding::PKCS1);
        }
        fn safe_rsa_oaep_sha256(pub_key: &RsaPublicKey, data: &[u8]) {
            let padding = rsa::Oaep::new::<Sha256>();
            let _ct = pub_key.encrypt(&mut OsRng, padding, data);
        }

        // --- WARD-250: UncheckedArithmeticFinancialOverflow ---
        fn unsafe_transfer_wrapping_overflow(mut balance: u64, amount: u64) -> u64 {
            let next = balance.wrapping_sub(amount);
            balance += amount;
            let _ = balance;
            next
        }
        fn safe_transfer_checked_and_hash_wrapping(balance: u64, amount: u64, hash: u64) -> Option<(u64, u64)> {
            let next = balance.checked_sub(amount)?;
            let mixed = hash.wrapping_mul(0x9e3779b97f4a7c15);
            Some((next, mixed))
        }

        // --- WARD-251: PlaintextPrivateKeyFileWrite ---
        fn unsafe_write_private_key_default_umask(private_key_pem: &str) {
            let _ = std::fs::write("/var/lib/app/server_private_key.pem", private_key_pem);
        }
        fn safe_write_private_key_mode_0600(private_key_pem: &str) {
            let mut f = std::fs::OpenOptions::new()
                .create(true)
                .write(true)
                .mode(0o600)
                .open("/var/lib/app/server_private_key.pem")
                .unwrap();
            let _ = f.write_all(private_key_pem.as_bytes());
        }
        fn safe_write_public_cert_and_encrypted_pem(public_key_pem: &str, encrypted_pem: &str) {
            let _ = std::fs::write("/var/lib/app/public_key.pub", public_key_pem);
            let _ = std::fs::write("/var/lib/app/keystore.pem", encrypted_pem);
        }
        "#,
    )]);

    assert_detected(&rep, "UnsafeInvoice", RuleId::FloatMoneyArithmetic);
    assert_detected(&rep, "unsafe_float_money_calc", RuleId::FloatMoneyArithmetic);
    assert_detected(&rep, "unsafe_thread_rng_keygen", RuleId::NonCryptoRngForKeygen);
    assert_detected(&rep, "UnsafeWalletSeed", RuleId::MissingZeroizeOnKeyStruct);
    assert_detected(&rep, "unsafe_jwt_disable_aud", RuleId::JwtMissingAudOrIssValidation);
    assert_detected(&rep, "unsafe_jwt_wildcard_iss", RuleId::JwtMissingAudOrIssValidation);
    assert_detected(&rep, "unsafe_weak_kdf_params", RuleId::WeakPasswordKdfParams);
    assert_detected(&rep, "unsafe_rustls_weak_protocol_and_verifier", RuleId::RustlsInsecureAlpnOrMinProtocol);
    assert_detected(&rep, "unsafe_ecdsa_static_and_reused_nonce", RuleId::EcdsaNoncePredictableOrReuse);
    assert_detected(&rep, "unsafe_rsa_pkcs1v15_encrypt", RuleId::RsaPkcs1v15BleichenbacherPadding);
    assert_detected(&rep, "unsafe_transfer_wrapping_overflow", RuleId::UncheckedArithmeticFinancialOverflow);
    assert_detected(&rep, "unsafe_write_private_key_default_umask", RuleId::PlaintextPrivateKeyFileWrite);

    for safe_scope in [
        "SafeInvoice",
        "SafeShaderUniform",
        "safe_decimal_and_graphics",
        "safe_osrng_keygen",
        "SafeDerivedWalletSeed",
        "SafeManualDropWalletSeed",
        "SafeWrappedSigningKey",
        "SafeClientSessionKey",
        "safe_jwt_pinned_aud_iss",
        "safe_strong_kdf_params",
        "safe_rustls_modern_config",
        "safe_ecdsa_rfc6979_signing",
        "safe_rsa_oaep_sha256",
        "safe_transfer_checked_and_hash_wrapping",
        "safe_write_private_key_mode_0600",
        "safe_write_public_cert_and_encrypted_pem",
    ] {
        assert_clean(&rep, safe_scope);
    }
}

#[test]
fn proves_family2_wasm_embedded_and_ebpf_ward_252_to_259() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        static mut SHARED_RING_HEAD: usize = 0;
        extern "C" {
            static mut EXTERN_C_BUFFER_STATE: u32;
        }

        // --- WARD-252: WasmtimeNoFuelOrEpochLimit ---
        fn unsafe_wasmtime_no_fuel_or_epoch(wasm_bytes: &[u8]) {
            let engine = wasmtime::Engine::default();
            let module = wasmtime::Module::new(&engine, wasm_bytes).unwrap();
            let mut store = wasmtime::Store::new(&engine, ());
            let _inst = wasmtime::Instance::new(&mut store, &module, &[]);
        }
        fn safe_wasmtime_with_fuel_and_limits(wasm_bytes: &[u8]) {
            let mut config = wasmtime::Config::new();
            config.consume_fuel(true);
            let engine = wasmtime::Engine::new(&config).unwrap();
            let module = wasmtime::Module::new(&engine, wasm_bytes).unwrap();
            let mut store = wasmtime::Store::new(&engine, HostState::new());
            store.set_fuel(10_000).unwrap();
            store.limiter(|s| &mut s.limits);
            let _inst = wasmtime::Instance::new(&mut store, &module, &[]);
        }

        // --- WARD-253: WasiPreopenRootDirEscape ---
        async fn unsafe_wasi_preopen_tainted_and_root(Query(q): Query<WasiReq>, wasi: &mut WasiCtxBuilder) {
            wasi.preopened_dir(&q.host_dir, "/guest");
            wasi.preopened_dir("/", "/");
        }
        async fn safe_wasi_preopen_isolated_dir(wasi: &mut WasiCtxBuilder) {
            wasi.preopened_dir("/srv/wasm/tenant_sandbox", "/work");
        }

        // --- WARD-254: WasmUnboundedLinearMemory ---
        fn unsafe_wasm_unbounded_memory(cfg: &mut wasmtime::Config) {
            cfg.consume_fuel(true);
            let _ty = wasmtime::MemoryType::new(1, None);
        }
        fn safe_wasm_bounded_memory(cfg: &mut wasmtime::Config) {
            cfg.consume_fuel(true);
            let _ty = wasmtime::MemoryType::new(1, Some(16));
            let _limits = wasmtime::StoreLimitsBuilder::new().memory_size(16 * 1024 * 1024).build();
        }

        // --- WARD-255: UnsafeMmioUnboundedOffset ---
        async fn unsafe_mmio_tainted_offset(Query(q): Query<MmioReq>, mmio_base: *mut u32) {
            unsafe {
                std::ptr::write_volatile(mmio_base.add(q.reg_offset), q.value);
            }
        }
        async fn safe_mmio_bounds_checked(Query(q): Query<MmioReq>, mmio_base: *mut u32) -> Result<(), ()> {
            const MMIO_MAX_REGS: usize = 64;
            if q.reg_offset >= MMIO_MAX_REGS {
                return Err(());
            }
            unsafe {
                std::ptr::write_volatile(mmio_base.add(q.reg_offset), 1);
            }
            Ok(())
        }

        // --- WARD-256: InlineAsmUntrustedInput ---
        async fn unsafe_inline_asm_tainted(Query(q): Query<AsmReq>) {
            let val = q.arg;
            unsafe {
                core::arch::asm!("mov rax, {}", in(reg) val);
            }
        }
        fn safe_inline_asm_constant() {
            unsafe {
                core::arch::asm!("nop");
            }
        }

        // --- WARD-257: UnsafeExternStaticMutAlias ---
        async fn unsafe_async_static_mut_alias() {
            unsafe {
                let r = &mut SHARED_RING_HEAD;
                *r += 1;
            }
        }
        fn unsafe_extern_static_mut_ref() {
            unsafe {
                let p = &mut EXTERN_C_BUFFER_STATE;
                *p = 42;
            }
        }
        async fn safe_atomic_and_critical_section(counter: &AtomicUsize) {
            counter.fetch_add(1, Ordering::AcqRel);
            critical_section::with(|_cs| {
                let _ = 1;
            });
        }

        // --- WARD-258: EbpfUncheckedMapLookupDeref ---
        fn unsafe_ebpf_map_lookup_unchecked(key: u32) -> Result<u32, i64> {
            let ptr = unsafe { COUNTERS.get_ptr_mut(&key) }.unwrap();
            unsafe {
                *ptr += 1;
            }
            Ok(0)
        }
        fn safe_ebpf_map_lookup_null_checked(key: u32) -> Result<u32, i64> {
            let Some(ptr) = (unsafe { COUNTERS.get_ptr_mut(&key) }) else {
                return Ok(0);
            };
            if !ptr.is_null() {
                unsafe {
                    *ptr += 1;
                }
            }
            Ok(0)
        }

        // --- WARD-259: NoStdPanicInInterruptHandler ---
        #[interrupt]
        fn unsafe_timer_isr() {
            let pkt = RX_QUEUE.pop().unwrap();
            if pkt == 0 {
                panic!("bad frame");
            }
        }
        #[interrupt]
        fn safe_timer_isr() {
            if let Some(pkt) = RX_QUEUE.pop() {
                let _ = pkt;
            }
        }
        "#,
    )]);

    assert_detected(&rep, "unsafe_wasmtime_no_fuel_or_epoch", RuleId::WasmtimeNoFuelOrEpochLimit);
    assert_detected(&rep, "unsafe_wasmtime_no_fuel_or_epoch", RuleId::WasmUnboundedLinearMemory);
    assert_detected(&rep, "unsafe_wasi_preopen_tainted_and_root", RuleId::WasiPreopenRootDirEscape);
    assert_detected(&rep, "unsafe_wasm_unbounded_memory", RuleId::WasmUnboundedLinearMemory);
    assert_detected(&rep, "unsafe_mmio_tainted_offset", RuleId::UnsafeMmioUnboundedOffset);
    assert_detected(&rep, "unsafe_inline_asm_tainted", RuleId::InlineAsmUntrustedInput);
    assert_detected(&rep, "unsafe_async_static_mut_alias", RuleId::UnsafeExternStaticMutAlias);
    assert_detected(&rep, "unsafe_extern_static_mut_ref", RuleId::UnsafeExternStaticMutAlias);
    assert_detected(&rep, "unsafe_ebpf_map_lookup_unchecked", RuleId::EbpfUncheckedMapLookupDeref);
    assert_detected(&rep, "unsafe_timer_isr", RuleId::NoStdPanicInInterruptHandler);

    for safe_scope in [
        "safe_wasmtime_with_fuel_and_limits",
        "safe_wasi_preopen_isolated_dir",
        "safe_wasm_bounded_memory",
        "safe_mmio_bounds_checked",
        "safe_inline_asm_constant",
        "safe_atomic_and_critical_section",
        "safe_ebpf_map_lookup_null_checked",
        "safe_timer_isr",
    ] {
        assert_clean(&rep, safe_scope);
    }
}

#[test]
fn proves_family3_cloud_native_k8s_aws_grpc_graphql_ward_260_to_269() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        // --- WARD-260: AsyncGraphqlMissingDepthOrComplexityLimit ---
        fn unsafe_async_graphql_no_limits() {
            let _s = async_graphql::Schema::new(QueryRoot, EmptyMutation, EmptySubscription);
        }
        fn unsafe_async_graphql_multiline_no_limits() {
            let builder = async_graphql::Schema::build(QueryRoot, EmptyMutation, EmptySubscription);
            let _s = builder.data(AppState).finish();
        }
        fn safe_async_graphql_bounded() {
            let _s = async_graphql::Schema::build(QueryRoot, EmptyMutation, EmptySubscription)
                .limit_depth(10)
                .limit_complexity(150)
                .disable_introspection()
                .finish();
        }

        // --- WARD-261: AsyncGraphqlIntrospectionInProd ---
        async fn unsafe_graphiql_in_prod() -> String {
            async_graphql::http::GraphiQLSource::build().endpoint("/graphql").finish()
        }
        async fn safe_graphiql_dev_only() -> String {
            if cfg!(debug_assertions) {
                return async_graphql::http::GraphiQLSource::build().endpoint("/graphql").finish();
            }
            String::new()
        }

        // --- WARD-262: TonicMissingMaxDecodingMessageSize ---
        async fn unsafe_tonic_no_max_size(svc: MyGreeter) {
            let _ = tonic::transport::Server::builder()
                .add_service(GreeterServer::new(svc))
                .serve(addr)
                .await;
        }
        async fn safe_tonic_bounded_size(svc: MyGreeter) {
            let _ = tonic::transport::Server::builder()
                .add_service(GreeterServer::new(svc).max_decoding_message_size(4 * 1024 * 1024))
                .serve(addr)
                .await;
        }

        // --- WARD-263: TonicReflectionUnauthenticated ---
        async fn unsafe_tonic_unauth_reflection(svc: MyGreeter) {
            let reflection = tonic_reflection::server::Builder::configure()
                .register_encoded_file_descriptor_set(DESCRIPTOR)
                .build_v1()
                .unwrap();
            let _ = tonic::transport::Server::builder()
                .add_service(GreeterServer::new(svc).max_decoding_message_size(4 * 1024 * 1024))
                .add_service(reflection)
                .serve(addr)
                .await;
        }
        async fn safe_tonic_authenticated_reflection(svc: MyGreeter) {
            let reflection = tonic_reflection::server::Builder::configure()
                .register_encoded_file_descriptor_set(DESCRIPTOR)
                .build_v1()
                .unwrap();
            let guarded = InterceptedService::new(reflection, check_grpc_auth);
            let _ = tonic::transport::Server::builder()
                .add_service(GreeterServer::new(svc).max_decoding_message_size(4 * 1024 * 1024))
                .add_service(guarded)
                .serve(addr)
                .await;
        }

        // --- WARD-264: KubeRbacWildcardPrivilege ---
        fn unsafe_kube_rbac_wildcard() {
            let _rule = PolicyRule {
                api_groups: Some(vec!["".to_string()]),
                resources: Some(vec!["*".to_string()]),
                verbs: vec!["*".to_string()],
                ..Default::default()
            };
        }
        fn safe_kube_rbac_least_privilege() {
            let _rule = PolicyRule {
                api_groups: Some(vec!["".to_string()]),
                resources: Some(vec!["pods".to_string()]),
                verbs: vec!["get".to_string(), "list".to_string()],
                ..Default::default()
            };
        }

        // --- WARD-265: KubePodHostNetworkOrHostPath ---
        fn unsafe_kube_pod_host_path_and_network() {
            let _pod = PodSpec {
                host_network: Some(true),
                host_pid: Some(true),
                volumes: Some(vec![Volume {
                    name: "host-root".into(),
                    host_path: Some(HostPathVolumeSource { path: "/".into(), ..Default::default() }),
                    ..Default::default()
                }]),
                ..Default::default()
            };
        }
        fn safe_kube_pod_isolated() {
            let _pod = PodSpec {
                host_network: Some(false),
                host_pid: Some(false),
                volumes: Some(vec![Volume {
                    name: "tmp".into(),
                    host_path: None,
                    ..Default::default()
                }]),
                ..Default::default()
            };
        }

        // --- WARD-266: AwsS3PresignedUrlExcessiveExpiry ---
        fn unsafe_s3_presign_7_days() {
            let _cfg = PresigningConfig::expires_in(Duration::from_secs(7 * 86_400)).unwrap();
        }
        fn safe_s3_presign_15_mins() {
            let _cfg = PresigningConfig::expires_in(Duration::from_secs(900)).unwrap();
        }

        // --- WARD-267: AwsSdkTlsVerificationDisabled ---
        async fn unsafe_aws_cleartext_remote_endpoint() {
            let _cfg = aws_config::defaults(BehaviorVersion::latest())
                .endpoint_url("http://s3.corp-external.example.com:9000")
                .load()
                .await;
        }
        async fn safe_aws_https_and_localstack() {
            let _prod = aws_config::defaults(BehaviorVersion::latest())
                .endpoint_url("https://s3.us-east-1.amazonaws.com")
                .load()
                .await;
            let _dev = aws_config::defaults(BehaviorVersion::latest())
                .endpoint_url("http://localhost:4566")
                .load()
                .await;
        }

        // --- WARD-268: SqlxPoolUnboundedMaxConnections ---
        async fn unsafe_sqlx_pool_unbounded(url: &str) {
            let _p = PgPoolOptions::new()
                .max_connections(2000)
                .connect(url)
                .await;
        }
        async fn safe_sqlx_pool_bounded(url: &str) {
            let _p = PgPoolOptions::new()
                .max_connections(32)
                .acquire_timeout(Duration::from_secs(5))
                .connect(url)
                .await;
        }

        // --- WARD-269: UnboundedRegexOrGlobInput ---
        async fn unsafe_tainted_glob(Query(q): Query<GlobReq>) {
            let _paths = glob::glob(&q.pattern);
            let _w = wax::Glob::new(&q.pattern);
        }
        async fn safe_escaped_and_static_glob(Query(q): Query<GlobReq>) {
            let _static_g = glob::glob("assets/*.svg");
            let safe_pat = glob::Pattern::escape(&q.pattern);
            let _w = wax::Glob::new(&safe_pat);
        }
        "#,
    )]);

    assert_detected(&rep, "unsafe_async_graphql_no_limits", RuleId::AsyncGraphqlMissingDepthOrComplexityLimit);
    assert_detected(&rep, "unsafe_async_graphql_multiline_no_limits", RuleId::AsyncGraphqlMissingDepthOrComplexityLimit);
    assert_detected(&rep, "unsafe_graphiql_in_prod", RuleId::AsyncGraphqlIntrospectionInProd);
    assert_detected(&rep, "unsafe_tonic_no_max_size", RuleId::TonicMissingMaxDecodingMessageSize);
    assert_detected(&rep, "unsafe_tonic_unauth_reflection", RuleId::TonicReflectionUnauthenticated);
    assert_detected(&rep, "unsafe_kube_rbac_wildcard", RuleId::KubeRbacWildcardPrivilege);
    assert_detected(&rep, "unsafe_kube_pod_host_path_and_network", RuleId::KubePodHostNetworkOrHostPath);
    assert_detected(&rep, "unsafe_s3_presign_7_days", RuleId::AwsS3PresignedUrlExcessiveExpiry);
    assert_detected(&rep, "unsafe_aws_cleartext_remote_endpoint", RuleId::AwsSdkTlsVerificationDisabled);
    assert_detected(&rep, "unsafe_sqlx_pool_unbounded", RuleId::SqlxPoolUnboundedMaxConnections);
    assert_detected(&rep, "unsafe_tainted_glob", RuleId::UnboundedRegexOrGlobInput);

    for safe_scope in [
        "safe_async_graphql_bounded",
        "safe_graphiql_dev_only",
        "safe_tonic_bounded_size",
        "safe_tonic_authenticated_reflection",
        "safe_kube_rbac_least_privilege",
        "safe_kube_pod_isolated",
        "safe_s3_presign_15_mins",
        "safe_aws_https_and_localstack",
        "safe_sqlx_pool_bounded",
        "safe_escaped_and_static_glob",
    ] {
        assert_clean(&rep, safe_scope);
    }
}

#[test]
fn proves_family4_deep_rust_memory_atomics_and_concurrency_ub_ward_270_to_277() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        // --- WARD-270: AtomicRelaxedLockSyncBug ---
        fn unsafe_spinlock_relaxed_unlock(spin_lock: &AtomicBool) {
            while spin_lock.swap(true, Ordering::Relaxed) {}
            spin_lock.store(false, Ordering::Relaxed);
        }
        fn safe_spinlock_acqrel_and_stats_counter(spin_lock: &AtomicBool, req_counter: &AtomicUsize) {
            while spin_lock.swap(true, Ordering::Acquire) {}
            req_counter.fetch_add(1, Ordering::Relaxed);
            spin_lock.store(false, Ordering::Release);
        }
        fn safe_mutex_guarded_telemetry_alloc_swap(idx: usize, group_idx: usize) {
            let mutex = THREAD_LOCAL_REFS.lock().unwrap();
            let _a = mutex[idx].allocations[group_idx].swap(0, Ordering::Relaxed);
            let _d = mutex[idx].deallocations[group_idx].swap(0, Ordering::Relaxed);
        }

        // --- WARD-271: ManuallyDropDoubleDropOrLeak ---
        fn unsafe_manually_drop_double_drop(s: String) {
            let mut md = std::mem::ManuallyDrop::new(s);
            unsafe {
                std::mem::ManuallyDrop::drop(&mut md);
                std::mem::ManuallyDrop::drop(&mut md);
            }
        }
        fn safe_manually_drop_single_drop(s: String) {
            let mut md = std::mem::ManuallyDrop::new(s);
            unsafe {
                std::mem::ManuallyDrop::drop(&mut md);
            }
        }

        // --- WARD-272: BoxOrArcFromRawDoubleFree ---
        fn unsafe_arc_from_raw_borrowed(a: &Arc<String>) -> Arc<String> {
            let raw = Arc::as_ptr(a);
            unsafe { Arc::from_raw(raw) }
        }
        fn safe_arc_and_box_into_raw(a: Arc<String>, b: Box<u64>, nn: NonNull<u64>) -> (Arc<String>, Box<u64>, Box<u64>) {
            let ap = Arc::into_raw(a);
            let bp = Box::into_raw(b);
            unsafe { (Arc::from_raw(ap), Box::from_raw(bp), Box::from_raw(nn.as_ptr())) }
        }

        // --- WARD-273: StrFromUtf8UncheckedUntrusted ---
        fn unsafe_utf8_unchecked_file_bytes(path: &Path) -> String {
            let bytes = std::fs::read(path).unwrap();
            unsafe { std::str::from_utf8_unchecked(&bytes).to_string() }
        }
        fn safe_utf8_validated_file_bytes(path: &Path) -> Result<String, std::str::Utf8Error> {
            let bytes = std::fs::read(path).unwrap();
            Ok(std::str::from_utf8(&bytes)?.to_string())
        }

        // --- WARD-274: NonZeroOrUnreachableUncheckedTainted ---
        async fn unsafe_nonzero_and_unreachable_tainted(Query(q): Query<NumReq>) -> usize {
            let nz = unsafe { std::num::NonZeroUsize::new_unchecked(q.count) };
            if q.mode == 1 {
                nz.get()
            } else {
                unsafe { std::hint::unreachable_unchecked() }
            }
        }
        async fn safe_nonzero_checked(Query(q): Query<NumReq>) -> Option<usize> {
            let nz = std::num::NonZeroUsize::new(q.count)?;
            Some(nz.get())
        }

        // --- WARD-275: PtrCopyNonoverlappingOverlapUb ---
        fn unsafe_copy_nonoverlapping_same_buf(buf: &mut [u8], shift: usize, len: usize) {
            let src = buf.as_ptr();
            let dst = unsafe { buf.as_mut_ptr().add(shift) };
            unsafe {
                std::ptr::copy_nonoverlapping(src, dst, len);
            }
        }
        fn safe_copy_overlap_and_disjoint(buf: &mut [u8], dst_buf: &mut [u8], len: usize) {
            unsafe {
                std::ptr::copy(buf.as_ptr(), buf.as_mut_ptr().add(1), len);
                std::ptr::copy_nonoverlapping(buf.as_ptr(), dst_buf.as_mut_ptr(), len);
            }
        }

        // --- WARD-276: MemForgetMutexGuardDeadlock ---
        fn unsafe_forget_mutex_guard(mu: &std::sync::Mutex<u32>) {
            let guard = mu.lock().unwrap();
            std::mem::forget(guard);
        }
        fn safe_drop_mutex_guard(mu: &std::sync::Mutex<u32>) {
            let mut guard = mu.lock().unwrap();
            *guard += 1;
            drop(guard);
        }

        // --- WARD-277: ThreadLocalRefCellBorrowAcrossAwait ---
        async fn unsafe_refcell_borrow_across_await(cell: &std::cell::RefCell<Vec<u8>>) {
            let mut guard = cell.borrow_mut();
            do_async_io().await;
            guard.push(1);
        }
        async fn safe_refcell_scoped_before_await(cell: &std::cell::RefCell<Vec<u8>>) {
            {
                let mut guard = cell.borrow_mut();
                guard.push(1);
            }
            do_async_io().await;
        }
        async fn safe_refcell_inner_block_and_chained_borrow_before_await(
            state: std::rc::Rc<std::cell::RefCell<OpState>>,
            arm: bool,
        ) {
            let extracted = {
                let s = state.borrow();
                s.borrow::<InnerState>().clone()
            };
            let cloned_val = state.borrow().len();
            let _ = state.borrow_mut();
            let next_req = if arm {
                let mut s = state.borrow_mut();
                s.reset();
                0usize
            } else {
                cloned_val
            };
            do_async_io(extracted, next_req).await;
        }
        "#,
    )]);

    assert_detected(&rep, "unsafe_spinlock_relaxed_unlock", RuleId::AtomicRelaxedLockSyncBug);
    assert_detected(&rep, "unsafe_manually_drop_double_drop", RuleId::ManuallyDropDoubleDropOrLeak);
    assert_detected(&rep, "unsafe_arc_from_raw_borrowed", RuleId::BoxOrArcFromRawDoubleFree);
    assert_detected(&rep, "unsafe_utf8_unchecked_file_bytes", RuleId::StrFromUtf8UncheckedUntrusted);
    assert_detected(&rep, "unsafe_nonzero_and_unreachable_tainted", RuleId::NonZeroOrUnreachableUncheckedTainted);
    assert_detected(&rep, "unsafe_copy_nonoverlapping_same_buf", RuleId::PtrCopyNonoverlappingOverlapUb);
    assert_detected(&rep, "unsafe_forget_mutex_guard", RuleId::MemForgetMutexGuardDeadlock);
    assert_detected(&rep, "unsafe_refcell_borrow_across_await", RuleId::ThreadLocalRefCellBorrowAcrossAwait);

    for safe_scope in [
        "safe_spinlock_acqrel_and_stats_counter",
        "safe_mutex_guarded_telemetry_alloc_swap",
        "safe_manually_drop_single_drop",
        "safe_arc_and_box_into_raw",
        "safe_utf8_validated_file_bytes",
        "safe_nonzero_checked",
        "safe_copy_overlap_and_disjoint",
        "safe_drop_mutex_guard",
        "safe_refcell_scoped_before_await",
        "safe_refcell_inner_block_and_chained_borrow_before_await",
    ] {
        assert_clean(&rep, safe_scope);
    }
}

#[test]
fn proves_family5_2026_ai_agent_frameworks_ward_278_to_281() {
    let rep = analyze_files(&[(
        "src/lib.rs",
        r#"
        static GLOBAL_AGENT_MEMORY: LazyLock<Mutex<SimpleMemory>> = LazyLock::new(|| Mutex::new(SimpleMemory::new()));

        // --- WARD-278: AgentToolArbitraryEvalOrCodeExec ---
        async fn unsafe_agent_rhai_eval(agent: &Agent, user_goal: &str) {
            let generated_script = agent.prompt(user_goal).await.unwrap();
            let engine = rhai::Engine::new();
            let _res = engine.eval::<i64>(&generated_script);
        }
        async fn safe_agent_sandboxed_rhai_and_static(agent: &Agent, user_goal: &str) {
            let _reply = agent.prompt(user_goal).await.unwrap();
            let mut engine = rhai::Engine::new();
            engine.set_max_operations(10_000);
            let _res = engine.eval::<i64>("40 + 2");
        }

        // --- WARD-279: VectorDbFilterInjection ---
        async fn unsafe_lancedb_and_meili_filter_injection(
            Query(q): Query<SearchReq>,
            table: &lancedb::Table,
            meili_index: &meilisearch_sdk::Index,
        ) {
            let filter = format!("category = '{}' AND public = true", q.category);
            let _rows = table.query().only_if(&filter);
            let _hits = meili_index.search().with_filter(&filter);
        }
        async fn safe_qdrant_typed_filter_and_escaped_lancedb(
            Query(q): Query<SearchReq>,
            table: &lancedb::Table,
            auth: AuthSession,
        ) {
            let _cond = Condition::matches("tenant_id", auth.tenant_id);
            let safe_cat = escape_lancedb_filter(&q.category);
            let _rows = table.query().only_if(&safe_cat);
        }

        // --- WARD-280: UnvalidatedModelWeightDownload ---
        async fn unsafe_http_and_unverified_model_download() {
            let _r1 = reqwest::get("http://models.untrusted.example.com/llama3-8b.gguf").await;
            let _r2 = reqwest::get("https://huggingface.co/org/model/resolve/main/model.safetensors").await;
        }
        async fn safe_https_sha256_verified_model_download(expected_hash: &[u8]) -> Result<(), ()> {
            let bytes = reqwest::get("https://huggingface.co/org/model/resolve/main/model.safetensors")
                .await
                .map_err(|_| ())?
                .bytes()
                .await
                .map_err(|_| ())?;
            let actual = Sha256::digest(&bytes);
            if !bool::from(actual.as_slice().ct_eq(expected_hash)) {
                return Err(());
            }
            Ok(())
        }

        // --- WARD-281: AgentMemoryCrossTenantLeak ---
        async fn unsafe_shared_global_agent_memory(Json(body): Json<ChatReq>) {
            let mut mem = GLOBAL_AGENT_MEMORY.lock().unwrap();
            mem.add_user_message(&body.message);
        }
        async fn safe_tenant_scoped_agent_memory(
            auth: AuthSession,
            Json(body): Json<ChatReq>,
            memories: State<Arc<Mutex<HashMap<String, SimpleMemory>>>>,
        ) {
            let tenant_id = auth.tenant_id;
            let Ok(mut map) = memories.lock() else { return; };
            let mem = map.entry(tenant_id).or_insert_with(SimpleMemory::new);
            mem.add_user_message(&body.message);
        }
        "#,
    )]);

    assert_detected(&rep, "unsafe_agent_rhai_eval", RuleId::AgentToolArbitraryEvalOrCodeExec);
    assert_detected(&rep, "unsafe_lancedb_and_meili_filter_injection", RuleId::VectorDbFilterInjection);
    assert_detected(&rep, "unsafe_http_and_unverified_model_download", RuleId::UnvalidatedModelWeightDownload);
    assert_detected(&rep, "unsafe_shared_global_agent_memory", RuleId::AgentMemoryCrossTenantLeak);

    for safe_scope in [
        "safe_agent_sandboxed_rhai_and_static",
        "safe_qdrant_typed_filter_and_escaped_lancedb",
        "safe_https_sha256_verified_model_download",
        "safe_tenant_scoped_agent_memory",
    ] {
        assert_clean(&rep, safe_scope);
    }
}
