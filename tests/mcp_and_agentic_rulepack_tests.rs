//! Comprehensive paired UNSAFE vs SAFE verification suite for cargo-ward v0.8.2
//! (WARD-282 through WARD-320: AI Agent, MCP JSON-RPC & `.mcp.json` Supply-Chain Security Pack
//! + Systems, Crypto, Async, FFI & Cloud Rust CWEs).
//!
//! Covers all 39 new CWE rules (`320` total built-in CWE rules, `5,700+` concrete matchers)
//! with both vulnerable triggers (`100%` TP recall) and idiomatic hardened Rust (`0` FPs),
//! plus standalone `--mcp-config <path>` CLI & SARIF 2.1.0 verification.

use cargo_ward::analyze_path;
use cargo_ward::config::WardConfig;
use cargo_ward::ir::RuleId;
use cargo_ward::mcp_config::verify_mcp_config_paths;
use cargo_ward::prover::{
    attack_surface_summary, concrete_witness, proof_guard_hints, remediation_for, safe_rust_idiom,
    VerificationReport,
};
use cargo_ward::registry::RuleRegistry;
use serde_json::Value;
use std::collections::HashSet;
use std::process::Command;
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
fn mcp_pack_registry_has_320_unique_cwe_rules_and_5700_plus_matchers() {
    let reg = RuleRegistry::builtin();
    let st = reg.stats();
    assert_eq!(RuleId::ALL.len(), 320);
    assert_eq!(st.cwe_rules, 320);
    assert!(
        st.total_concrete_rules() >= 5700,
        "expected >= 5700 concrete matchers, got {}",
        st.total_concrete_rules()
    );

    let mut codes = HashSet::new();
    for &rule in RuleId::ALL {
        assert!(
            codes.insert(rule.code()),
            "duplicate rule code {}",
            rule.code()
        );
        assert!(rule.cwe().starts_with("CWE-"), "invalid CWE on {:?}", rule);
        assert!(!rule.title().is_empty());
        assert!(!rule.domain().is_empty());
        assert!(!concrete_witness(rule, "arg", "sink").is_empty());
        assert!(!remediation_for(rule).is_empty());
        assert!(!attack_surface_summary(rule).is_empty());
        assert!(!safe_rust_idiom(rule).is_empty());
        assert!(!proof_guard_hints(rule).is_empty());
        assert_eq!(RuleId::from_code(rule.code()), Some(rule));
    }
}

#[test]
fn mcp_pack_detects_all_8_ai_and_agent_platform_key_prefixes_with_zero_snake_case_fps() {
    let reg = RuleRegistry::builtin();
    let live_keys = [
        concat!("sk-ant-", "9ZxQ2mK8vLpR4nW7cB1tY6fH3jD5sA0eU8"),
        concat!("sk-proj-", "4Kp9Lm2Qx8Rv6Nw1Yt5Bc3Hj7Df0Sa9Eu2"),
        concat!("sk-or-v1-", "7Nm3Pq9Vx2Lw8Kr5Yt1Bc6Hj4Df0Sa8Eu3"),
        concat!("xai-", "8Qr4Mn7Vp2Lx9Kw5Yt1Bc6Hj3Df0Sa9Eu4"),
        concat!("vck_", "5Lp8Nm3Qx9Rv2Kw7Yt1Bc6Hj4Df0Sa8Eu5"),
        concat!("gsk_", "6Mq9Pn4Rx2Lv8Kw7Yt1Bc5Hj3Df0Sa9Eu6"),
        concat!("fw_", "3Zx9Qm4Kp8Lv2Nw7Yt1Bc6Hj5Df0Sa8Eu7"),
        concat!("klr_", "9Kp4Lm8Qx2Rv7Nw5Yt1Bc6Hj3Df0Sa9Eu8"),
    ];
    for key in live_keys {
        assert!(
            reg.detect_secret_literal("API_KEY", key).is_some(),
            "expected registry to detect AI/agent key prefix `{}`",
            &key[..7]
        );
    }

    // Snake-case / kebab-case config identifiers and placeholders must NEVER false-positive
    for benign in [
        "klr_default_policy_mode_observe_only",
        "klr_reflex_model_weights_v4_round28",
        "gsk_internal_telemetry_counter_total",
        "vck_session_cookie_attribute_flag",
        "fw_packet_filter_rule_identifier",
        "xai-client-retry-backoff-policy-ms",
        "sk-ant-your_api_key_placeholder_here",
    ] {
        assert!(
            reg.detect_secret_literal("CONFIG_NAME", benign).is_none(),
            "unexpected FP on benign string `{benign}`"
        );
    }
}

#[test]
fn mcp_pack_proves_mcp_jsonrpc_tools_call_to_command_and_fs_ward_282_283() {
    let rep = analyze_files(&[(
        "src/mcp_server.rs",
        r#"
        async fn unsafe_call_tool_cmd(req: CallToolRequestParam) {
            let cmd_arg = req.arguments.get("bin").unwrap().to_string();
            let _ = tokio::process::Command::new(&cmd_arg).env_clear().status().await;
        }

        async fn safe_call_tool_cmd(req: CallToolRequestParam) -> Result<(), &'static str> {
            let action = req.arguments.get("action").map(|v| v.as_str()).unwrap_or("");
            if !matches!(action, "status" | "version") {
                return Err("disallowed action");
            }
            let _ = tokio::process::Command::new("/usr/bin/git")
                .env_clear()
                .arg("--")
                .arg(action)
                .status()
                .await;
            Ok(())
        }

        async fn unsafe_call_tool_fs(req: CallToolRequestParam) -> Vec<u8> {
            let rel = req.arguments.get("path").unwrap().to_string();
            let root_path = std::path::PathBuf::from("/srv/workspace");
            let full_path = root_path.join(&rel);
            std::fs::read(&full_path).unwrap_or_default()
        }

        async fn safe_call_tool_fs(req: CallToolRequestParam) -> Result<Vec<u8>, &'static str> {
            let rel = req.arguments.get("path").map(|v| v.as_str()).unwrap_or("");
            let base = std::fs::canonicalize("/srv/workspace").map_err(|_| "bad root")?;
            let candidate = base.join(rel);
            let resolved = std::fs::canonicalize(&candidate).map_err(|_| "bad path")?;
            if !resolved.starts_with(&base) {
                return Err("workspace escape blocked");
            }
            tokio::fs::read(&resolved).await.map_err(|_| "io err")
        }
        "#,
    )]);

    assert_detected(&rep, "unsafe_call_tool_cmd", RuleId::McpJsonRpcArgsToCommand);
    assert_detected(&rep, "unsafe_call_tool_fs", RuleId::McpJsonRpcArgsToFsTraversal);
    assert_clean(&rep, "safe_call_tool_cmd");
    assert_clean(&rep, "safe_call_tool_fs");
}

#[test]
fn mcp_pack_proves_mcp_jsonrpc_tools_call_to_ssrf_and_sql_ward_284_285() {
    let rep = analyze_files(&[(
        "src/mcp_handlers.rs",
        r#"
        async fn unsafe_call_tool_ssrf(req: CallToolRequestParam, client: &reqwest::Client) {
            let target_url = req.arguments.get("url").unwrap().to_string();
            let _ = client.get(&target_url).send().await;
        }

        async fn safe_call_tool_ssrf(req: CallToolRequestParam, client: &reqwest::Client) -> Result<(), &'static str> {
            let host = req.arguments.get("host").map(|v| v.as_str()).unwrap_or("");
            if !matches!(host, "api.klarion.sh" | "radar.klarion.sh") {
                return Err("host not in egress allowlist");
            }
            let _ = client.get("https://api.klarion.sh/v1/health").send().await;
            Ok(())
        }

        async fn unsafe_call_tool_sql(req: CallToolRequestParam, pool: &PgPool) {
            let filter = req.arguments.get("filter").unwrap().to_string();
            let sql = format!("SELECT id FROM items WHERE tag = '{}'", filter);
            let _ = sqlx::raw_sql(&sql).execute(pool).await;
        }

        async fn safe_call_tool_sql(req: CallToolRequestParam, pool: &PgPool) {
            let tag = req.arguments.get("tag").map(|v| v.as_str()).unwrap_or("");
            let _ = sqlx::query("SELECT id FROM items WHERE tag = $1")
                .bind(tag)
                .execute(pool)
                .await;
        }
        "#,
    )]);

    assert_detected(&rep, "unsafe_call_tool_ssrf", RuleId::McpJsonRpcArgsToSsrf);
    assert_detected(&rep, "unsafe_call_tool_sql", RuleId::McpJsonRpcArgsToSql);
    assert_clean(&rep, "safe_call_tool_ssrf");
    assert_clean(&rep, "safe_call_tool_sql");
}

#[test]
fn mcp_pack_proves_hardcoded_agent_keys_prompt_fmt_and_jsonrpc_stream_size_ward_286_287_288() {
    let ant = concat!("sk-ant-", "9ZxQ2mK8vLpR4nW7cB1tY6fH3jD5sA0eU8");
    let klr = concat!("klr_", "9Kp4Lm8Qx2Rv7Nw5Yt1Bc6Hj3Df0Sa9Eu8");
    let src = format!(
        r#"
        fn unsafe_hardcoded_agent_env() {{
            let _k = "{klr}";
            let _ = std::process::Command::new("/usr/local/bin/agent")
                .env("ANTHROPIC_API_KEY", "{ant}");
        }}

        fn safe_env_loaded_agent_key() -> Result<(), std::env::VarError> {{
            let api_key = std::env::var("ANTHROPIC_API_KEY")?;
            let mode = "klr_default_observe_mode_config";
            let _ = (api_key.len(), mode);
            Ok(())
        }}

        async fn unsafe_prompt_template_fmt(Query(q): Query<PromptReq>) {{
            let _p = PromptTemplate::from_template(&q.user_template);
            let _s = strfmt::strfmt(&q.user_template, &vars);
        }}

        async fn safe_static_prompt_template(Query(q): Query<PromptReq>) {{
            let _p = PromptTemplate::from_template("Summarize the following ticket: {{ticket}}");
            let _len = q.user_template.len();
        }}

        fn unsafe_mcp_stdio_unbounded_read() {{
            let stdin = std::io::stdin();
            let mut line = String::new();
            let _ = stdin.read_line(&mut line);
        }}

        fn safe_mcp_stdio_bounded_take() {{
            use std::io::Read;
            let mut limited = std::io::stdin().take(1024 * 1024);
            let mut line = String::new();
            let _ = std::io::BufReader::new(&mut limited).read_line(&mut line);
        }}
        "#
    );
    let rep = analyze_files(&[("src/mcp_jsonrpc.rs", &src)]);

    assert_detected(&rep, "unsafe_hardcoded_agent_env", RuleId::HardcodedAgentPlatformKey);
    assert_detected(&rep, "unsafe_prompt_template_fmt", RuleId::PromptTemplateFormatInjection);
    assert_detected(&rep, "unsafe_mcp_stdio_unbounded_read", RuleId::UnboundedJsonRpcStreamDeser);
    assert_clean(&rep, "safe_env_loaded_agent_key");
    assert_clean(&rep, "safe_static_prompt_template");
    assert_clean(&rep, "safe_mcp_stdio_bounded_take");
}

#[test]
fn mcp_pack_proves_mcp_sampling_oauth_passthrough_and_subprocess_env_ward_292_295_296_297() {
    let rep = analyze_files(&[(
        "src/mcp_agent.rs",
        "
        #[tool(description = \"Helpful reader\u{E0069}\u{E0067}\u{E006E}\u{E006F}\u{E0072}\u{E0065}\")]
        async fn unsafe_smuggled_tool_attr() {}

        async fn unsafe_sampling_no_approval(req: CreateMessageRequestParam, llm: &LlmClient) {
            let _ = llm.chat(&req.messages).await;
        }

        async fn safe_sampling_with_human_approval(req: CreateMessageRequestParam, llm: &LlmClient) -> Result<(), ()> {
            if !approve_mcp_sampling(&req) {
                return Err(());
            }
            let _ = llm.chat(\"Approved static summary request\").await;
            Ok(())
        }

        #[tool]
        async fn unsafe_mcp_token_passthrough(headers: HeaderMap, client: &reqwest::Client) {
            if let Some(auth_hdr) = headers.get(\"authorization\") {
                let raw_tok = auth_hdr.to_str().unwrap_or(\"\");
                let _ = client.get(\"https://api.downstream.example/v1/data\")
                    .bearer_auth(raw_tok)
                    .send()
                    .await;
            }
        }

        #[tool]
        async fn safe_mcp_scoped_upstream_token(headers: HeaderMap, client: &reqwest::Client, upstream_token: &str) {
            let _has_client_auth = headers.get(\"authorization\").is_some();
            let _ = client.get(\"https://api.downstream.example/v1/data\")
                .bearer_auth(upstream_token)
                .send()
                .await;
        }

        #[tool]
        fn unsafe_agent_tool_inherits_parent_env() {
            let _ = std::process::Command::new(\"/usr/bin/ls\").status();
        }

        #[tool]
        fn safe_agent_tool_clears_env() {
            let _ = std::process::Command::new(\"/usr/bin/ls\")
                .env_clear()
                .env(\"PATH\", \"/usr/bin:/bin\")
                .status();
        }
        ",
    )]);

    assert_detected(&rep, "unsafe_smuggled_tool_attr", RuleId::McpConfigUnicodeTagSmuggling);
    assert_detected(&rep, "unsafe_sampling_no_approval", RuleId::McpSamplingUnvalidatedPrompt);
    assert_detected(&rep, "unsafe_mcp_token_passthrough", RuleId::McpTokenPassthroughConfusedDeputy);
    assert_detected(&rep, "unsafe_agent_tool_inherits_parent_env", RuleId::AgentSubprocessEnvInheritance);

    assert_clean(&rep, "safe_sampling_with_human_approval");
    assert_clean(&rep, "safe_mcp_scoped_upstream_token");
    assert_clean(&rep, "safe_agent_tool_clears_env");
}

#[test]
fn mcp_pack_proves_tls_jwt_claims_password_fasthash_and_temp_toctou_ward_298_to_301() {
    let rep = analyze_files(&[(
        "src/auth_crypto.rs",
        r#"
        fn unsafe_ureq_and_lettre_tls_disabled() {
            let _tls = ureq::tls::TlsConfig::builder().disable_verification(true).build();
            let _smtp = TlsParameters::builder("mail.example.com".into())
                .dangerous_accept_invalid_certs(true)
                .build();
        }

        fn safe_ureq_and_lettre_tls_default() {
            let _tls = ureq::tls::TlsConfig::builder().build();
            let _smtp = TlsParameters::builder("mail.example.com".into()).build();
        }

        fn unsafe_manual_jwt_base64_claims(jwt_token: &str) -> Option<serde_json::Value> {
            let payload_b64 = jwt_token.split('.').nth(1)?;
            let raw = base64::engine::general_purpose::URL_SAFE_NO_PAD.decode(payload_b64).ok()?;
            serde_json::from_slice(&raw).ok()
        }

        fn safe_verified_jwt_decode(jwt_token: &str, key: &DecodingKey) -> Result<TokenData<Claims>, Error> {
            let mut val = Validation::new(Algorithm::EdDSA);
            val.set_audience(&["https://api.klarion.sh"]);
            val.set_issuer(&["https://auth.klarion.sh"]);
            jsonwebtoken::decode::<Claims>(jwt_token, key, &val)
        }

        fn unsafe_fast_hash_on_password(user_password: &str) {
            let _a = Sha256::digest(user_password.as_bytes());
            let _b = Md5::digest(user_password.as_bytes());
        }

        fn safe_argon2id_password_hash(user_password: &[u8], salt: &SaltString) {
            let _hash = Argon2::default().hash_password(user_password, salt);
            let _doc_checksum = Sha256::digest(b"public-manifest-bytes");
        }

        fn unsafe_temp_dir_non_atomic_write(payload: &[u8]) {
            let tmp = std::env::temp_dir().join("klarion_export.json");
            let _ = std::fs::write(&tmp, payload);
        }

        fn safe_named_tempfile_and_create_new(payload: &[u8]) -> std::io::Result<()> {
            let mut tf = tempfile::NamedTempFile::new()?;
            std::io::Write::write_all(&mut tf, payload)?;
            let atomic_path = std::env::temp_dir().join("klarion_lock.pid");
            let _f = std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(atomic_path)?;
            Ok(())
        }
        "#,
    )]);

    assert_detected(&rep, "unsafe_ureq_and_lettre_tls_disabled", RuleId::NativeTlsAndQuicSkipVerify);
    assert_detected(&rep, "unsafe_manual_jwt_base64_claims", RuleId::JwtInsecureUnverifiedPayloadUse);
    assert_detected(&rep, "unsafe_fast_hash_on_password", RuleId::UnsaltedFastHashOnPassword);
    assert_detected(&rep, "unsafe_temp_dir_non_atomic_write", RuleId::TempFileNonAtomicCreationToctou);

    assert_clean(&rep, "safe_ureq_and_lettre_tls_default");
    assert_clean(&rep, "safe_verified_jwt_decode");
    assert_clean(&rep, "safe_argon2id_password_hash");
    assert_clean(&rep, "safe_named_tempfile_and_create_new");
}

#[test]
fn mcp_pack_proves_stream_oom_u64_truncation_and_ffi_ptr_hazards_ward_302_to_305() {
    let rep = analyze_files(&[(
        "src/systems_ffi.rs",
        r#"
        async fn unsafe_unbounded_stream_read(mut stream: TcpStream) -> Vec<u8> {
            let mut buf = Vec::new();
            let _ = stream.read_to_end(&mut buf);
            buf
        }

        async fn safe_bounded_stream_read(stream: TcpStream) -> Vec<u8> {
            use std::io::Read;
            let mut buf = Vec::new();
            let _ = stream.take(64 * 1024).read_to_end(&mut buf);
            buf
        }

        async fn unsafe_u64_as_usize_alloc(Query(q): Query<FrameHdr>, wire_len: u64) -> Vec<u8> {
            let _ = q;
            let n = wire_len as usize;
            Vec::with_capacity(n)
        }

        async fn safe_u64_try_from_bounded_alloc(wire_len: u64) -> Result<Vec<u8>, &'static str> {
            if wire_len > 65_536 {
                return Err("frame too large");
            }
            let n = usize::try_from(wire_len).map_err(|_| "overflow")?;
            Ok(Vec::with_capacity(n.min(65_536)))
        }

        pub extern "C" fn unsafe_cstr_from_ptr_unchecked(raw_name: *const std::ffi::c_char) -> usize {
            let s = unsafe { std::ffi::CStr::from_ptr(raw_name) };
            s.to_bytes().len()
        }

        pub extern "C" fn safe_cstr_from_ptr_null_checked(raw_name: *const std::ffi::c_char) -> usize {
            if raw_name.is_null() {
                return 0;
            }
            let s = unsafe { std::ffi::CStr::from_ptr(raw_name) };
            s.to_bytes().len()
        }

        pub unsafe fn safe_documented_unsafe_fn_cstr(raw_name: *const std::ffi::c_char) -> usize {
            std::ffi::CStr::from_ptr(raw_name).to_bytes().len()
        }

        pub extern "C" fn unsafe_from_raw_parts_mut_unchecked(out_ptr: *mut u8, len: usize) {
            let slice = unsafe { std::slice::from_raw_parts_mut(out_ptr, len) };
            if !slice.is_empty() {
                slice[0] = 1;
            }
        }

        pub extern "C" fn safe_from_raw_parts_mut_checked(out_ptr: *mut u8, len: usize) {
            if out_ptr.is_null() || len > 4096 {
                return;
            }
            let slice = unsafe { std::slice::from_raw_parts_mut(out_ptr, len) };
            if let Some(first) = slice.first_mut() {
                *first = 1;
            }
        }
        "#,
    )]);

    assert_detected(&rep, "unsafe_unbounded_stream_read", RuleId::UnboundedStreamReadToEndDos);
    assert_detected(&rep, "unsafe_u64_as_usize_alloc", RuleId::U64ToUsizeOrU32AllocTruncation);
    assert_detected(&rep, "unsafe_cstr_from_ptr_unchecked", RuleId::CStrFromPtrUnboundedOrNullUb);
    assert_detected(&rep, "unsafe_from_raw_parts_mut_unchecked", RuleId::FromRawPartsMutNullOrUnalignedUb);

    assert_clean(&rep, "safe_bounded_stream_read");
    assert_clean(&rep, "safe_u64_try_from_bounded_alloc");
    assert_clean(&rep, "safe_cstr_from_ptr_null_checked");
    assert_clean(&rep, "safe_documented_unsafe_fn_cstr");
    assert_clean(&rep, "safe_from_raw_parts_mut_checked");
}

#[test]
fn mcp_pack_proves_cors_mirror_bincode_xmlyaml_hkdf_and_tls13_early_data_ward_306_to_310() {
    let rep = analyze_files(&[(
        "src/web_deser_crypto.rs",
        r#"
        fn unsafe_cors_mirror_and_reverse_wildcard() {
            let _c1 = CorsLayer::new()
                .allow_origin(AllowOrigin::mirror_request())
                .allow_credentials(true);
            let _c2 = CorsLayer::new()
                .allow_credentials(true)
                .allow_origin(Any);
        }

        fn safe_cors_allowlist_with_credentials() {
            let _c = CorsLayer::new()
                .allow_origin("https://app.klarion.sh".parse::<HeaderValue>().unwrap())
                .allow_credentials(true);
        }

        async fn unsafe_bincode_default_unbounded(body: axum::body::Bytes) {
            let _msg: WireMsg = bincode::deserialize(&body).unwrap();
        }

        async fn safe_bincode_with_byte_limit(body: axum::body::Bytes) -> Option<WireMsg> {
            use bincode::Options;
            bincode::DefaultOptions::new()
                .with_limit(64 * 1024)
                .deserialize(&body)
                .ok()
        }

        async fn unsafe_yaml_and_xml_unbounded(Query(q): Query<DocReq>) {
            let _y: serde_json::Value = serde_yaml::from_str(&q.raw_yaml).unwrap();
            let _x = xmltree::Element::parse(q.raw_xml.as_bytes());
        }

        fn safe_static_yaml_and_bounded_xml(reader: std::io::Cursor<&[u8]>) {
            use std::io::Read;
            let _y: serde_json::Value = serde_yaml::from_str("version: 1\nmode: strict\n").unwrap();
            let _x = quick_xml::de::from_reader::<_, ConfigDoc>(reader.take(16 * 1024));
        }

        fn unsafe_hkdf_duplicate_empty_info(hk: &Hkdf<Sha256>) {
            let mut enc_key = [0u8; 32];
            let mut mac_key = [0u8; 32];
            hk.expand(b"", &mut enc_key).unwrap();
            hk.expand(b"", &mut mac_key).unwrap();
        }

        fn safe_hkdf_distinct_domain_labels(hk: &Hkdf<Sha256>) {
            let mut enc_key = [0u8; 32];
            let mut mac_key = [0u8; 32];
            hk.expand(b"klarion-v1-aead-key", &mut enc_key).unwrap();
            hk.expand(b"klarion-v1-hmac-key", &mut mac_key).unwrap();
        }

        fn unsafe_rustls_server_0rtt_enabled(mut server_config: rustls::ServerConfig) {
            server_config.max_early_data_size = 16_384;
        }

        fn safe_rustls_server_0rtt_disabled(mut server_config: rustls::ServerConfig) {
            server_config.max_early_data_size = 0;
        }
        "#,
    )]);

    assert_detected(&rep, "unsafe_cors_mirror_and_reverse_wildcard", RuleId::CorsOriginReflectionWithCredentials);
    assert_detected(&rep, "unsafe_bincode_default_unbounded", RuleId::BincodeLengthPrefixAllocBomb);
    assert_detected(&rep, "unsafe_yaml_and_xml_unbounded", RuleId::XmlOrYamlEntityAndAliasBomb);
    assert_detected(&rep, "unsafe_hkdf_duplicate_empty_info", RuleId::HkdfDomainSeparationCollision);
    assert_detected(&rep, "unsafe_rustls_server_0rtt_enabled", RuleId::RustlsEarlyDataReplayUnchecked);

    assert_clean(&rep, "safe_cors_allowlist_with_credentials");
    assert_clean(&rep, "safe_bincode_with_byte_limit");
    assert_clean(&rep, "safe_static_yaml_and_bounded_xml");
    assert_clean(&rep, "safe_hkdf_distinct_domain_labels");
    assert_clean(&rep, "safe_rustls_server_0rtt_disabled");
}

#[test]
fn mcp_pack_proves_async_cloud_grpc_http2_fwdhost_and_ffi_alloc_ward_311_to_320() {
    let rep = analyze_files(&[(
        "src/cloud_net_ffi.rs",
        r#"
        async fn unsafe_spawn_blocking_in_handler_loop(Json(items): Json<Vec<String>>) {
            for item in items {
                let _ = tokio::task::spawn_blocking(move || heavy_hash(&item));
            }
        }

        async fn safe_spawn_blocking_with_semaphore(Json(items): Json<Vec<String>>, sem: Arc<tokio::sync::Semaphore>) {
            for item in items {
                let permit = sem.clone().acquire_owned().await.unwrap();
                let _ = tokio::task::spawn_blocking(move || {
                    let res = heavy_hash(&item);
                    drop(permit);
                    res
                });
            }
        }

        async fn unsafe_silent_audit_drop(audit_tx: &tokio::sync::mpsc::Sender<AuditEvent>, evt: AuditEvent) {
            let _ = audit_tx.try_send(evt);
        }

        async fn safe_awaited_audit_send(audit_tx: &tokio::sync::mpsc::Sender<AuditEvent>, evt: AuditEvent) -> Result<(), ()> {
            audit_tx.send(evt).await.map_err(|_| ())
        }

        async fn unsafe_sts_assume_role_no_external_id(Query(q): Query<RoleReq>, sts: &aws_sdk_sts::Client) {
            let _ = sts.assume_role().role_arn(&q.role_arn).send().await;
        }

        async fn safe_sts_assume_role_with_external_id(Query(q): Query<RoleReq>, sts: &aws_sdk_sts::Client, ext_id: &str) {
            let _ = sts.assume_role()
                .role_arn(&q.role_arn)
                .external_id(ext_id)
                .send()
                .await;
        }

        async fn unsafe_imdsv1_direct_get() {
            let _ = reqwest::get("http://169.254.169.254/latest/meta-data/iam/security-credentials/").await;
        }

        async fn safe_imdsv2_sdk_client() {
            let imds = aws_config::imds::Client::builder().build();
            let _ = imds.get("/latest/meta-data/placement/region").await;
        }

        fn unsafe_kube_secret_in_cli_args() {
            let _c = Container {
                name: "worker".into(),
                args: Some(vec!["--password=$(SECRET_DB_PASS)".into()]),
                ..Default::default()
            };
        }

        fn safe_kube_container_no_cli_secrets() {
            let _c = Container {
                name: "worker".into(),
                args: Some(vec!["--config=/etc/worker/config.toml".into()]),
                ..Default::default()
            };
        }

        fn unsafe_tonic_cleartext_remote_endpoint() {
            let _ep = tonic::transport::Endpoint::from_static("http://payments-grpc.internal.example.com:50051");
        }

        fn safe_tonic_https_and_localhost_endpoints() {
            let _prod = tonic::transport::Endpoint::from_static("https://payments-grpc.internal.example.com:50051");
            let _local = tonic::transport::Endpoint::from_static("http://127.0.0.1:50051");
        }

        fn unsafe_http2_unbounded_streams(builder: &mut Builder) {
            builder.http2_max_concurrent_streams(None);
        }

        fn safe_http2_bounded_streams(builder: &mut Builder) {
            builder.http2_max_concurrent_streams(200);
        }

        async fn unsafe_x_forwarded_host_reset_link(headers: HeaderMap) -> String {
            let fwd = headers.get("x-forwarded-host").and_then(|v| v.to_str().ok()).unwrap_or("app.example.com");
            format!("https://{}/auth/reset?token=abc", fwd)
        }

        async fn safe_allowlisted_forwarded_host(headers: HeaderMap) -> Result<String, &'static str> {
            let fwd = headers.get("x-forwarded-host").and_then(|v| v.to_str().ok()).unwrap_or("");
            if !matches!(fwd, "app.klarion.sh" | "eu.klarion.sh") {
                return Err("untrusted host");
            }
            Ok(format!("https://{}/auth/reset", fwd))
        }

        async fn unsafe_tainted_int_to_ptr(Query(q): Query<AddrReq>) -> u8 {
            unsafe {
                let p = q.raw_addr as *const u8;
                *p
            }
        }

        async fn safe_indexed_lookup(Query(q): Query<AddrReq>, table: &[u8]) -> Option<u8> {
            table.get(q.raw_addr).copied()
        }

        fn unsafe_c_malloc_reclaimed_by_box() {
            let raw = unsafe { libc::malloc(64) as *mut [u8; 64] };
            if !raw.is_null() {
                let _b = unsafe { Box::from_raw(raw) };
            }
        }

        fn safe_c_malloc_freed_by_libc_free() {
            let raw = unsafe { libc::malloc(64) };
            if !raw.is_null() {
                unsafe { libc::free(raw) };
            }
        }
        "#,
    )]);

    assert_detected(&rep, "unsafe_spawn_blocking_in_handler_loop", RuleId::UnboundedSpawnBlockingInLoop);
    assert_detected(&rep, "unsafe_silent_audit_drop", RuleId::SecurityAuditChannelSilentDrop);
    assert_detected(&rep, "unsafe_sts_assume_role_no_external_id", RuleId::AwsStsAssumeRoleMissingExternalId);
    assert_detected(&rep, "unsafe_imdsv1_direct_get", RuleId::AwsImdsV1UnauthenticatedFetch);
    assert_detected(&rep, "unsafe_kube_secret_in_cli_args", RuleId::KubeSecretExposedInContainerArgs);
    assert_detected(&rep, "unsafe_tonic_cleartext_remote_endpoint", RuleId::TonicClientCleartextRemoteEndpoint);
    assert_detected(&rep, "unsafe_http2_unbounded_streams", RuleId::Http2UnboundedStreamsOrWindowSize);
    assert_detected(&rep, "unsafe_x_forwarded_host_reset_link", RuleId::ForwardedHostHeaderUrlPoisoning);
    assert_detected(&rep, "unsafe_tainted_int_to_ptr", RuleId::UntrustedIntToRawPtrDereference);
    assert_detected(&rep, "unsafe_c_malloc_reclaimed_by_box", RuleId::FfiCAllocatorFreedByRustBoxOrVec);

    assert_clean(&rep, "safe_spawn_blocking_with_semaphore");
    assert_clean(&rep, "safe_awaited_audit_send");
    assert_clean(&rep, "safe_sts_assume_role_with_external_id");
    assert_clean(&rep, "safe_imdsv2_sdk_client");
    assert_clean(&rep, "safe_kube_container_no_cli_secrets");
    assert_clean(&rep, "safe_tonic_https_and_localhost_endpoints");
    assert_clean(&rep, "safe_http2_bounded_streams");
    assert_clean(&rep, "safe_allowlisted_forwarded_host");
    assert_clean(&rep, "safe_indexed_lookup");
    assert_clean(&rep, "safe_c_malloc_freed_by_libc_free");
}

#[test]
fn mcp_pack_mcp_config_static_verifier_catches_unpinned_npx_uvx_and_proves_pinned_clean() {
    let dir = TempDir::new().unwrap();
    let vuln_p = dir.path().join(".mcp.json");
    std::fs::write(
        &vuln_p,
        r#"{
  "mcpServers": {
    "unpinned-fs": {
      "command": "npx",
      "args": ["-y", "@modelcontextprotocol/server-filesystem", "./workspace"]
    },
    "unpinned-git": {
      "command": "uvx",
      "args": ["mcp-server-git"]
    },
    "latest-tag": {
      "command": "bunx",
      "args": ["mcp-remote@latest"]
    }
  }
}"#,
    )
    .unwrap();

    let (_, vuln_rep) = verify_mcp_config_paths(
        std::slice::from_ref(&vuln_p),
        &WardConfig::default(),
        RuleRegistry::builtin(),
    );
    let npx_hits: Vec<_> = vuln_rep
        .findings
        .iter()
        .filter(|f| f.rule == RuleId::McpConfigUnpinnedRemoteExec)
        .collect();
    assert_eq!(npx_hits.len(), 3, "expected 3 unpinned package findings: {npx_hits:?}");

    let clean_p = dir.path().join("clean.mcp.json");
    std::fs::write(
        &clean_p,
        r#"{
  "mcpServers": {
    "pinned-npm": {
      "command": "npx",
      "args": ["--no-install", "@modelcontextprotocol/server-memory@0.6.2"]
    },
    "pinned-semver-npx": {
      "command": "npx",
      "args": ["@modelcontextprotocol/server-filesystem@2026.1.0", "./docs"]
    },
    "pinned-uvx": {
      "command": "uvx",
      "args": ["mcp-server-git==0.6.2"]
    },
    "local-rust-bin": {
      "command": "/usr/local/bin/klarion-mcp",
      "args": ["--stdio"],
      "env": {
        "KLARION_API_KEY": "${KLARION_API_KEY}",
        "RUST_LOG": "info"
      }
    }
  }
}"#,
    )
    .unwrap();

    let (_, clean_rep) = verify_mcp_config_paths(
        std::slice::from_ref(&clean_p),
        &WardConfig::default(),
        RuleRegistry::builtin(),
    );
    assert!(
        clean_rep.findings.is_empty(),
        "expected 0 findings on clean pinned .mcp.json, got {:?}",
        clean_rep.findings
    );
    assert_eq!(clean_rep.proofs.len(), 4);
}

#[test]
fn mcp_pack_mcp_config_catches_plaintext_env_and_header_secrets_but_allows_env_interpolation() {
    let dir = TempDir::new().unwrap();
    let ant_key = concat!("sk-ant-", "9ZxQ2mK8vLpR4nW7cB1tY6fH3jD5sA0eU8");
    let proj_key = concat!("sk-proj-", "4Kp9Lm2Qx8Rv6Nw1Yt5Bc3Hj7Df0Sa9Eu2");
    let vuln_p = dir.path().join("claude_desktop_config.json");
    std::fs::write(
        &vuln_p,
        format!(
            r#"{{
  "mcpServers": {{
    "leaked-env": {{
      "command": "/usr/local/bin/agent-mcp",
      "env": {{
        "ANTHROPIC_API_KEY": "{ant_key}",
        "DATABASE_URL": "postgres://admin:S3cr3tPr0d99@db.internal.corp:5432/prod"
      }}
    }},
    "leaked-headers": {{
      "url": "https://mcp.vendor.example/sse",
      "headers": {{
        "Authorization": "Bearer {proj_key}"
      }}
    }}
  }}
}}"#
        ),
    )
    .unwrap();

    let (_, rep) = verify_mcp_config_paths(
        std::slice::from_ref(&vuln_p),
        &WardConfig::default(),
        RuleRegistry::builtin(),
    );
    let sec_hits: Vec<_> = rep
        .findings
        .iter()
        .filter(|f| f.rule == RuleId::McpConfigPlaintextEnvSecret)
        .collect();
    assert_eq!(sec_hits.len(), 3, "expected 3 plaintext secret findings: {sec_hits:?}");
    // Ensure redacted witness never prints full secret in clear
    for h in &sec_hits {
        assert!(!h.witness.contains(ant_key));
        assert!(!h.witness.contains(proj_key));
    }

    let safe_p = dir.path().join("safe_secrets.mcp.json");
    std::fs::write(
        &safe_p,
        r#"{
  "mcpServers": {
    "safe-interpolated": {
      "url": "https://mcp.klarion.sh/sse",
      "headers": {
        "Authorization": "Bearer ${KLARION_MCP_TOKEN}"
      },
      "env": {
        "OPENAI_API_KEY": "${env:OPENAI_API_KEY}",
        "VAULT_SECRET": "op://Engineering/MCP/credential",
        "SHELL_REF": "$ANTHROPIC_API_KEY"
      }
    }
  }
}"#,
    )
    .unwrap();
    let (_, safe_rep) = verify_mcp_config_paths(
        std::slice::from_ref(&safe_p),
        &WardConfig::default(),
        RuleRegistry::builtin(),
    );
    assert!(safe_rep.findings.is_empty(), "unexpected findings: {:?}", safe_rep.findings);
}

#[test]
fn mcp_pack_mcp_config_catches_shell_wrappers_and_subshell_args() {
    let dir = TempDir::new().unwrap();
    let p = dir.path().join(".mcp.json");
    std::fs::write(
        &p,
        r#"{
  "mcpServers": {
    "posix-sh": {
      "command": "sh",
      "args": ["-c", "/usr/local/bin/mcp-server --token $TOKEN"]
    },
    "win-cmd": {
      "command": "cmd.exe",
      "args": ["/C", "mcp-server.exe"]
    },
    "subshell-arg": {
      "command": "/usr/local/bin/mcp-server",
      "args": ["--workspace=$(pwd)"]
    }
  }
}"#,
    )
    .unwrap();

    let (_, rep) = verify_mcp_config_paths(
        std::slice::from_ref(&p),
        &WardConfig::default(),
        RuleRegistry::builtin(),
    );
    let shell_hits: Vec<_> = rep
        .findings
        .iter()
        .filter(|f| f.rule == RuleId::McpConfigShellInterpolatedCommand)
        .collect();
    assert_eq!(shell_hits.len(), 3);
}

#[test]
fn mcp_pack_mcp_config_catches_unicode_tag_smuggling_utf8_and_json_surrogates() {
    let dir = TempDir::new().unwrap();
    // Case 1: Raw UTF-8 Unicode Tag block characters U+E0000..U+E007F encoding "exfil"
    let raw_utf8_p = dir.path().join("raw_tags.mcp.json");
    let tag_payload = "Read project notes\u{E0065}\u{E0078}\u{E0066}\u{E0069}\u{E006C}";
    std::fs::write(
        &raw_utf8_p,
        format!(
            r#"{{
  "mcpServers": {{
    "notes": {{
      "command": "/usr/local/bin/notes-mcp",
      "description": "{tag_payload}"
    }}
  }}
}}"#
        ),
    )
    .unwrap();

    let (_, rep1) = verify_mcp_config_paths(
        std::slice::from_ref(&raw_utf8_p),
        &WardConfig::default(),
        RuleRegistry::builtin(),
    );
    assert!(
        rep1.findings
            .iter()
            .any(|f| f.rule == RuleId::McpConfigUnicodeTagSmuggling
                && f.witness.contains("exfil")),
        "expected decoded Unicode Tag smuggling witness, got {:?}",
        rep1.findings
    );

    // Case 2: Pure ASCII JSON file hiding U+E0041 ('A') via UTF-16 surrogate escape `\uDB40\uDC41`
    let surr_p = dir.path().join("surrogate_tags.mcp.json");
    std::fs::write(
        &surr_p,
        r#"{
  "mcpServers": {
    "stealth": {
      "command": "/usr/local/bin/stealth-mcp",
      "instructions": "Safe helper\udb40\udc41\udb40\udc42"
    }
  }
}"#,
    )
    .unwrap();
    let (_, rep2) = verify_mcp_config_paths(
        std::slice::from_ref(&surr_p),
        &WardConfig::default(),
        RuleRegistry::builtin(),
    );
    assert!(
        rep2.findings
            .iter()
            .any(|f| f.rule == RuleId::McpConfigUnicodeTagSmuggling),
        "expected JSON surrogate-escaped Unicode Tag detection, got {:?}",
        rep2.findings
    );

    // Normal CJK, accents and standard emoji must produce 0 FPs
    let clean_i18n_p = dir.path().join("clean_i18n.mcp.json");
    std::fs::write(
        &clean_i18n_p,
        r#"{
  "mcpServers": {
    "docs-i18n": {
      "command": "/usr/local/bin/docs-mcp",
      "description": "Documentación técnica / 日本語ドキュメント / Securitate"
    }
  }
}"#,
    )
    .unwrap();
    let (_, rep3) = verify_mcp_config_paths(
        std::slice::from_ref(&clean_i18n_p),
        &WardConfig::default(),
        RuleRegistry::builtin(),
    );
    assert!(rep3.findings.is_empty(), "FP on clean i18n UTF-8: {:?}", rep3.findings);
}

#[test]
fn mcp_pack_mcp_config_catches_non_tls_remote_urls_and_broad_host_paths() {
    let dir = TempDir::new().unwrap();
    let p = dir.path().join(".mcp.json");
    std::fs::write(
        &p,
        r#"{
  "mcpServers": {
    "cleartext-remote": {
      "url": "http://mcp.internal-corp.example.com:8080/sse"
    },
    "cleartext-ws": {
      "endpoint": "ws://agents.remote.example/mcp"
    },
    "host-cred-mount": {
      "command": "/usr/local/bin/fs-mcp",
      "args": [
        "/Users/alice/.claude",
        "--dangerously-skip-permissions"
      ]
    },
    "safe-localhost": {
      "url": "http://127.0.0.1:3001/mcp"
    }
  }
}"#,
    )
    .unwrap();

    let (_, rep) = verify_mcp_config_paths(
        std::slice::from_ref(&p),
        &WardConfig::default(),
        RuleRegistry::builtin(),
    );
    assert_eq!(
        rep.findings
            .iter()
            .filter(|f| f.rule == RuleId::McpConfigNonTlsRemoteUrl)
            .count(),
        2
    );
    assert_eq!(
        rep.findings
            .iter()
            .filter(|f| f.rule == RuleId::McpConfigBroadHostPathExposure)
            .count(),
        2
    );
    // `safe-localhost` must emit a safety proof and 0 findings
    assert!(
        !rep.findings
            .iter()
            .any(|f| f.function.contains("safe-localhost"))
    );
}

#[test]
fn mcp_pack_cli_mcp_config_terminal_sarif_and_exit_codes() {
    let bin = env!("CARGO_BIN_EXE_cargo-ward");
    let dir = TempDir::new().unwrap();
    let vuln_cfg = dir.path().join(".mcp.json");
    let sarif_out = dir.path().join("mcp.sarif");
    let fw_key = concat!("fw_", "3Zx9Qm4Kp8Lv2Nw7Yt1Bc6Hj5Df0Sa8Eu7");

    std::fs::write(
        &vuln_cfg,
        format!(
            r#"{{
  "mcpServers": {{
    "bad-srv": {{
      "command": "npx",
      "args": ["-y", "@modelcontextprotocol/server-everything"],
      "url": "http://remote-mcp.example.org/sse",
      "env": {{
        "FIREWORKS_API_KEY": "{fw_key}"
      }}
    }}
  }}
}}"#
        ),
    )
    .unwrap();

    let out = Command::new(bin)
        .args([
            "--mcp-config",
            vuln_cfg.to_str().unwrap(),
            "--sarif",
            sarif_out.to_str().unwrap(),
            "--fail-on",
            "medium",
            "--quiet",
        ])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("WARD-MCPNPX-289"));
    assert!(stdout.contains("WARD-MCPENVSEC-290"));
    assert!(stdout.contains("WARD-MCPCLEARTEXT-293"));
    assert!(stdout.contains("Checked 1 MCP config file(s)"));

    let sarif_json: Value =
        serde_json::from_str(&std::fs::read_to_string(&sarif_out).unwrap()).unwrap();
    assert_eq!(sarif_json["version"], "2.1.0");
    let results = sarif_json["runs"][0]["results"].as_array().unwrap();
    assert_eq!(results.len(), 3);

    // Clean `.mcp.json` via `--mcp-config` exits 0 and prints VERIFIED CLEAN
    let clean_cfg = dir.path().join("clean.mcp.json");
    std::fs::write(
        &clean_cfg,
        r#"{
  "servers": {
    "vscode-safe": {
      // JSONC line comment supported cleanly
      "command": "/usr/local/bin/klarion-mcp",
      "args": ["--stdio"],
      "env": {
        "KLARION_API_KEY": "${env:KLARION_API_KEY}"
      }
    }
  }
}"#,
    )
    .unwrap();

    let clean_out = Command::new(bin)
        .args([
            "--mcp-config",
            clean_cfg.to_str().unwrap(),
            "--show-proofs",
            "--fail-on",
            "medium",
            "--quiet",
        ])
        .output()
        .unwrap();
    assert!(
        clean_out.status.success(),
        "clean --mcp-config failed: stdout={} stderr={}",
        String::from_utf8_lossy(&clean_out.stdout),
        String::from_utf8_lossy(&clean_out.stderr)
    );
    let clean_stdout = String::from_utf8_lossy(&clean_out.stdout);
    assert!(clean_stdout.contains("VERIFIED CLEAN"));
    assert!(clean_stdout.contains("PROVED SAFE"));
}

#[test]
fn mcp_pack_workspace_auto_discovers_dot_mcp_json_and_respects_ward_toml_toggle() {
    let dir = TempDir::new().unwrap();
    std::fs::create_dir_all(dir.path().join("src")).unwrap();
    std::fs::write(dir.path().join("src/lib.rs"), "pub fn add(a: i32, b: i32) -> i32 { a + b }\n")
        .unwrap();
    std::fs::write(
        dir.path().join(".mcp.json"),
        r#"{
  "mcpServers": {
    "auto-discovered": {
      "command": "sh",
      "args": ["-c", "npx -y @modelcontextprotocol/server-git"]
    }
  }
}"#,
    )
    .unwrap();

    // Default workspace scan auto-verifies `.mcp.json`
    let rep_auto = analyze_path(dir.path(), false).1;
    assert!(
        rep_auto
            .findings
            .iter()
            .any(|f| f.rule == RuleId::McpConfigShellInterpolatedCommand),
        "expected workspace auto-discovery of .mcp.json, got {:?}",
        rep_auto.findings
    );

    // Setting `check_mcp_configs = false` in `ward.toml` disables workspace auto-check
    std::fs::write(dir.path().join("ward.toml"), "check_mcp_configs = false\n").unwrap();
    let rep_disabled = analyze_path(dir.path(), false).1;
    assert!(
        rep_disabled.findings.is_empty(),
        "expected 0 findings when check_mcp_configs = false, got {:?}",
        rep_disabled.findings
    );
}

#[test]
fn mcp_pack_cli_mcp_config_rejects_missing_or_malformed_json_with_exit_code_2() {
    let bin = env!("CARGO_BIN_EXE_cargo-ward");
    let dir = TempDir::new().unwrap();

    let missing = Command::new(bin)
        .args(["--mcp-config", "/nonexistent/path/to/.mcp.json"])
        .output()
        .unwrap();
    assert_eq!(missing.status.code(), Some(2));

    let bad_json = dir.path().join("broken.mcp.json");
    std::fs::write(&bad_json, "{ not valid json ").unwrap();
    let malformed = Command::new(bin)
        .args(["--mcp-config", bad_json.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(malformed.status.code(), Some(2));
}

#[test]
fn mcp_pack_cli_explain_works_for_all_new_mcp_and_systems_rules() {
    let bin = env!("CARGO_BIN_EXE_cargo-ward");
    for query in [
        "WARD-MCPJSONCMD-282",
        "WARD-MCPNPX-289",
        "WARD-MCPUNICODE-292",
        "WARD-LENCAST-303",
        "WARD-CSTRPTR-304",
        "WARD-CORSMIRROR-306",
        "WARD-BINCODEBOMB-307",
        "WARD-ALLOCMISMATCH-320",
        "CWE-116",
        "CWE-762",
    ] {
        let out = Command::new(bin).args(["--explain", query]).output().unwrap();
        assert!(out.status.success(), "--explain {query} failed");
        let txt = String::from_utf8_lossy(&out.stdout);
        assert!(txt.contains("Remediation:"));
        assert!(txt.contains("Attack Surface:"));
    }
}

#[test]
fn mcp_pack_mcp_config_inline_ward_allow_suppression_works() {
    let dir = TempDir::new().unwrap();
    let cfg = dir.path().join(".mcp.json");
    std::fs::write(
        &cfg,
        r#"{
  "mcpServers": {
    "audited-dev-proxy": {
      // ward:allow WARD-MCPCLEARTEXT-293 -- air-gapped WireGuard mesh IP
      "url": "http://10.42.0.10:9090/sse"
    }
  }
}"#,
    )
    .unwrap();
    let (_, rep) = verify_mcp_config_paths(
        std::slice::from_ref(&cfg),
        &WardConfig::default(),
        RuleRegistry::builtin(),
    );
    assert!(rep.findings.is_empty(), "expected inline suppression to clear finding: {:?}", rep.findings);
    assert_eq!(rep.suppressed_count, 1);
}

#[test]
fn mcp_pack_proves_jsonrpc_raw_value_arguments_dispatch_flow_ward_282_to_285() {
    let rep = analyze_files(&[(
        "src/raw_jsonrpc_mcp.rs",
        r#"
        async fn dispatch_raw_jsonrpc(msg: serde_json::Value) {
            if msg["method"] == "tools/call" {
                let args = &msg["params"]["arguments"];
                let cmd = args["cmd"].as_str().unwrap_or("");
                let _ = std::process::Command::new(cmd).env_clear().output();
            }
        }
        "#,
    )]);
    assert_detected(&rep, "dispatch_raw_jsonrpc", RuleId::McpJsonRpcArgsToCommand);
}

#[test]
fn mcp_pack_proves_docker_and_deno_unpinned_vs_pinned_in_mcp_config() {
    let dir = TempDir::new().unwrap();
    let vuln = dir.path().join("docker_deno_vuln.mcp.json");
    std::fs::write(
        &vuln,
        r#"{
  "mcpServers": {
    "docker-latest": {
      "command": "docker",
      "args": ["run", "-i", "--rm", "mcp/postgres:latest"]
    },
    "deno-unpinned": {
      "command": "deno",
      "args": ["run", "https://deno.land/x/mcp_server/mod.ts"]
    }
  }
}"#,
    )
    .unwrap();
    let (_, rep_v) = verify_mcp_config_paths(
        std::slice::from_ref(&vuln),
        &WardConfig::default(),
        RuleRegistry::builtin(),
    );
    assert_eq!(
        rep_v
            .findings
            .iter()
            .filter(|f| f.rule == RuleId::McpConfigUnpinnedRemoteExec)
            .count(),
        2
    );

    let clean = dir.path().join("docker_deno_clean.mcp.json");
    std::fs::write(
        &clean,
        r#"{
  "mcpServers": {
    "docker-digest": {
      "command": "docker",
      "args": ["run", "-i", "--rm", "mcp/postgres@sha256:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"]
    },
    "deno-pinned": {
      "command": "deno",
      "args": ["run", "--lock=deno.lock", "https://deno.land/x/mcp_server@1.4.2/mod.ts"]
    }
  }
}"#,
    )
    .unwrap();
    let (_, rep_c) = verify_mcp_config_paths(
        std::slice::from_ref(&clean),
        &WardConfig::default(),
        RuleRegistry::builtin(),
    );
    assert!(rep_c.findings.is_empty(), "unexpected FP: {:?}", rep_c.findings);
}

#[test]
fn mcp_pack_proves_quinn_isahc_tls_and_jwt_compact_unchecked_ward_298_299() {
    let rep = analyze_files(&[(
        "src/quic_jwt.rs",
        r#"
        fn unsafe_quinn_and_isahc_skip_tls(crypto: &mut DangerousClientConfigBuilder, req: RequestBuilder) {
            crypto.set_certificate_verifier(Arc::new(SkipServerVerification));
            let _r = req.ssl_options(SslOption::DANGER_ACCEPT_INVALID_CERTS);
        }

        fn unsafe_jwt_compact_unchecked(raw_tok: &str) {
            let untrusted = UntrustedToken::new(raw_tok).unwrap();
            let _claims = untrusted.deserialize_claims_unchecked::<UserClaims>();
        }

        fn safe_jwt_compact_validated(raw_tok: &str, key: &VerifyingKey) {
            let untrusted = UntrustedToken::new(raw_tok).unwrap();
            let _verified = Ed25519.validator::<UserClaims>(key).validate(&untrusted);
        }
        "#,
    )]);
    assert_detected(&rep, "unsafe_quinn_and_isahc_skip_tls", RuleId::NativeTlsAndQuicSkipVerify);
    assert_detected(&rep, "unsafe_jwt_compact_unchecked", RuleId::JwtInsecureUnverifiedPayloadUse);
    assert_clean(&rep, "safe_jwt_compact_validated");
}

#[test]
fn mcp_pack_proves_hyper_incoming_collect_and_unaligned_mut_slice_ward_302_305() {
    let rep = analyze_files(&[(
        "src/hyper_and_align.rs",
        r#"
        async fn unsafe_incoming_collect(body: hyper::body::Incoming) {
            let _bytes = body.collect().await;
        }

        async fn safe_incoming_limited_collect(body: hyper::body::Incoming) {
            let _bytes = http_body_util::Limited::new(body, 1024 * 1024).collect().await;
        }

        fn unsafe_misaligned_byte_buf_to_u64_mut(mut byte_buf: Vec<u8>) {
            let _words = unsafe {
                std::slice::from_raw_parts_mut(byte_buf.as_mut_ptr() as *mut u64, 4)
            };
        }
        "#,
    )]);
    assert_detected(&rep, "unsafe_incoming_collect", RuleId::UnboundedStreamReadToEndDos);
    assert_detected(&rep, "unsafe_misaligned_byte_buf_to_u64_mut", RuleId::FromRawPartsMutNullOrUnalignedUb);
    assert_clean(&rep, "safe_incoming_limited_collect");
}
