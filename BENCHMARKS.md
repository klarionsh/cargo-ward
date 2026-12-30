# cargo-ward Ecosystem Benchmarks

`cargo-ward` was stress-tested across **40 major open-source Rust repositories** totaling **8.10 million lines of production Rust code** alongside a **163-test verification suite covering 500+ paired safe vs unsafe scenarios, 55 RustSec/CVE regressions, `.mcp.json` supply-chain configs and a 520-file seeded AST fuzzer** (`tests/ecosystem_safe_unsafe_corpus.rs`, `tests/cve_and_rustsec_regressions.rs`, `tests/mcp_and_agentic_rulepack_tests.rs`, `tests/real_world_fp_regression_tests.rs`, `tests/fp_round2_regressions.rs`, `tests/v082_rulepack_tests.rs`, `tests/v083_rulepack_tests.rs`, `tests/prover_v082_tests.rs`, `tests/syntax_fuzz_and_rust2024_tests.rs`, `tests/cli_and_workflow_tests.rs` and `tests/prover_tests.rs`) plus Klarion's own production Rust monorepo.

Every benchmark below runs a single native release binary (`v0.8.3`) with **320 built-in CWE rules**, **5,732 concrete crate, secret and structural matchers** (`3,107` crate sinks, `1,539` secret and DB-URI patterns, `591` sanitizers/auth and `495` structural), **field-sensitive interprocedural lattice verification**, **zero `cargo build`**, **zero nightly toolchain** and **zero network calls**.

---

## 40-Repository Real-World Ecosystem Benchmark

Measured on Apple Silicon (`cargo-ward` v0.8.3, 320 active CWE rules, default production mode excluding `tests/`, `examples/`, `benches/`, `testbench/`, `*_testing/` and generated `*.pb.rs`):

| Repository | Prod LoC | Files | Functions | Sinks | Proved Safe | Findings | Engine Time | Throughput |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `tokio` | 126,538 | 459 | 4,343 | 472 | 295 | 18 | 82 ms | 1,543,146 LoC/s |
| `tracing` | 53,473 | 103 | 1,737 | 153 | 52 | 1 | 42 ms | 1,273,166 LoC/s |
| `sea-orm` | 127,877 | 453 | 3,625 | 658 | 447 | 15 | 102 ms | 1,253,696 LoC/s |
| `diesel` | 144,615 | 449 | 3,256 | 519 | 337 | 6 | 116 ms | 1,246,681 LoC/s |
| `axum` | 37,330 | 116 | 960 | 51 | 31 | 0 | 31 ms | 1,204,193 LoC/s |
| `rocket` | 64,165 | 254 | 2,142 | 321 | 125 | 3 | 54 ms | 1,188,240 LoC/s |
| `tower-http` | 29,127 | 112 | 955 | 48 | 18 | 0 | 25 ms | 1,165,080 LoC/s |
| `tonic` | 153,193 | 370 | 3,907 | 448 | 249 | 11 | 132 ms | 1,160,553 LoC/s |
| `vector` | 413,733 | 1,282 | 10,774 | 2,928 | 1,420 | 25 | 364 ms | 1,136,629 LoC/s |
| `alloy` | 139,203 | 400 | 6,040 | 349 | 133 | 2 | 126 ms | 1,104,785 LoC/s |
| `poem` | 55,700 | 294 | 2,276 | 192 | 116 | 7 | 52 ms | 1,071,153 LoC/s |
| `actix-web` | 83,206 | 219 | 2,267 | 234 | 104 | 1 | 78 ms | 1,066,743 LoC/s |
| `burn` | 398,164 | 1,331 | 12,856 | 1,715 | 843 | 22 | 381 ms | 1,045,049 LoC/s |
| `tantivy` | 173,833 | 461 | 5,371 | 757 | 498 | 6 | 171 ms | 1,016,567 LoC/s |
| `pingora` | 124,333 | 186 | 3,468 | 588 | 229 | 3 | 125 ms | 994,664 LoC/s |
| `wasmtime` | 626,591 | 1,632 | 24,566 | 4,732 | 2,311 | 256 | 637 ms | 983,659 LoC/s |
| `qdrant` | 517,552 | 1,902 | 17,409 | 5,290 | 3,684 | 56 | 527 ms | 982,072 LoC/s |
| `starship` | 58,954 | 262 | 870 | 494 | 160 | 2 | 61 ms | 966,459 LoC/s |
| `salvo` | 132,285 | 273 | 3,864 | 674 | 360 | 3 | 137 ms | 965,583 LoC/s |
| `surrealdb` | 1,217,651 | 2,249 | 30,970 | 7,637 | 3,598 | 56 | 1,341 ms | 908,017 LoC/s |
| `meilisearch` | 165,844 | 555 | 5,324 | 1,834 | 1,171 | 16 | 188 ms | 882,148 LoC/s |
| `ruff` | 795,372 | 1,884 | 22,100 | 4,297 | 1,878 | 6 | 905 ms | 878,864 LoC/s |
| `rustls` | 55,376 | 106 | 2,009 | 347 | 164 | 2 | 64 ms | 865,250 LoC/s |
| `deno` | 561,722 | 836 | 15,160 | 7,903 | 5,957 | 150 | 656 ms | 856,283 LoC/s |
| `clap` | 42,081 | 118 | 1,620 | 324 | 50 | 0 | 50 ms | 841,620 LoC/s |
| `ripgrep` | 50,430 | 82 | 2,210 | 229 | 134 | 0 | 61 ms | 826,721 LoC/s |
| `nushell` | 438,553 | 1,596 | 14,921 | 3,028 | 1,935 | 4 | 544 ms | 806,163 LoC/s |
| `hyper` | 23,108 | 63 | 734 | 110 | 24 | 0 | 29 ms | 796,827 LoC/s |
| `uv` | 316,731 | 659 | 7,762 | 4,990 | 3,120 | 13 | 408 ms | 776,301 LoC/s |
| `sqlx` | 66,684 | 364 | 2,783 | 360 | 248 | 17 | 87 ms | 766,482 LoC/s |
| `reqwest` | 20,602 | 40 | 1,005 | 60 | 20 | 3 | 27 ms | 763,037 LoC/s |
| `helix` | 98,529 | 217 | 3,163 | 1,268 | 601 | 0 | 132 ms | 746,431 LoC/s |
| `rust-sdk` (`rmcp`) | 71,238 | 79 | 1,929 | 299 | 52 | 6 | 98 ms | 726,918 LoC/s |
| `alacritty` | 33,118 | 85 | 1,183 | 437 | 145 | 0 | 48 ms | 689,958 LoC/s |
| `serde` | 26,430 | 58 | 998 | 150 | 83 | 0 | 44 ms | 600,681 LoC/s |
| `mdBook` | 13,566 | 60 | 339 | 607 | 479 | 5 | 27 ms | 502,444 LoC/s |
| `candle` | 166,051 | 423 | 6,518 | 1,524 | 1,128 | 3 | 334 ms | 497,158 LoC/s |
| `zip2` | 28,017 | 49 | 736 | 514 | 440 | 1 | 61 ms | 459,295 LoC/s |
| `tar-rs` | 5,416 | 9 | 277 | 55 | 46 | 0 | 14 ms | 386,857 LoC/s |
| `zellij` | 439,949 | 622 | 14,792 | 5,536 | 2,751 | 44 | 1,163 ms | 378,288 LoC/s |
| **Total (40 repos)** | **8,096,340** | **20,712** | **247,219** | **62,132** | **35,436** | **763** | **9,524 ms** | **850,098 LoC/s** |

### Key Takeaways

- **8.10M LoC verified across 320 CWE rules in 9.52 seconds:** Fourteen flagship repositories clear **1M+ LoC/s**, led by `tokio` (`1.54M LoC/s`, `82 ms`), `tracing` (`1.27M LoC/s`, `42 ms`), `sea-orm` (`1.25M LoC/s`, `102 ms`), `diesel` (`1.25M LoC/s`, `116 ms`), `axum` (`1.20M LoC/s`, `31 ms`), `rocket` (`1.19M LoC/s`, `54 ms`), `tower-http` (`1.17M LoC/s`, `25 ms`), `tonic` (`1.16M LoC/s`, `132 ms`), `vector` (`1.14M LoC/s`, `364 ms`), `alloy` (`1.10M LoC/s`, `126 ms`), `poem` (`1.07M LoC/s`, `52 ms`), `actix-web` (`1.07M LoC/s`, `78 ms`), `burn` (`1.05M LoC/s`, `381 ms`) and `tantivy` (`1.02M LoC/s`, `171 ms`). Even `surrealdb` (1.22M LoC, 30,970 functions) verifies in `1.34 s`, `ruff` (795k LoC) in `905 ms`, `deno` (561k LoC) in `656 ms`, `wasmtime` (626k LoC) in `637 ms`, `qdrant` (517k LoC) in `527 ms` and `uv` (316k LoC) in `408 ms`.
- **Zero false positives on 9 major production crates across all 320 rules:** `alacritty`, `axum`, `clap`, `helix`, `hyper`, `ripgrep`, `serde`, `tar-rs` and `tower-http` all report `0` findings, while `actix-web` (83k LoC), `tracing` (53k LoC) and `zip2` (28k LoC) each report a single finding. Overall finding density is `0.094` per kLoC (under 1 finding per 10,600 lines of Rust).
- **99.99% parse coverage without compiling:** `20,712` production `.rs` files parsed cleanly with only 2 intentional template/doc snippets (`mdBook/guide/src/format/example.rs` and `sea-orm/build-tools/back-async.rs`) skipped gracefully without halting analysis.
- **35,436 mathematical safety proofs emitted:** Every literal SQL statement, bounded allocation, fixed relative redirect, sanitized path, interprocedural sanitizer return proof, redacted `Debug` credential wrapper and auth-dominated route emits an inspectable safety certificate via `--show-proofs`.

---

## Notable Real-World Findings Surfaced

Because `cargo-ward` verifies security invariants without executing code, it surfaces concrete hygiene, soundness and protocol boundary findings across mature codebases (some intentional by crate contract, others actionable hardening opportunities):

| Repository | Rule | Location | Observation |
| :--- | :--- | :--- | :--- |
| `modelcontextprotocol/rust-sdk` | `WARD-MCPRPCSIZE-288` | `crates/rmcp/src/transport/async_rw.rs:742` | MCP stdio transport calls unbounded `BufReadExt::read_line` on incoming JSON-RPC frames without `.take(...)` size cap. |
| `modelcontextprotocol/rust-sdk` | `WARD-DEBUGSECRET-050` | `crates/rmcp/src/transport/auth.rs` | `OAuthClientConfig`, `AuthorizationRequest` and `ClientRegistrationResponse` derive `Debug` on raw `client_secret: Option<String>`. |
| `modelcontextprotocol/rust-sdk` | `WARD-CRYPTO-006` | `crates/rmcp/src/model/skill.rs:108` | `SkillResource::verify` compares `digest != self.digest` with short-circuit `!=` instead of `subtle::ConstantTimeEq`. |
| `alloy-rs/alloy` | `WARD-KEYFILEWRITE-251` | `crates/signer-local/src/mnemonic.rs:235` | `MnemonicBuilder::build_random_with` writes plaintext mnemonic seed material to disk without enforcing `0o600` permissions. |
| `alloy-rs/alloy` | `WARD-DEBUGSECRET-050` | `crates/genesis/src/lib.rs:246` | `GenesisAccount` derives `Debug` on `private_key: Option<B256>`. |
| `qdrant/qdrant` | `WARD-TONICMAXSIZE-262` | `src/tonic/mod.rs:200` | Tonic gRPC server and shard clients configure `.max_decoding_message_size(usize::MAX)`. |
| `qdrant/qdrant` | `WARD-JWTAUDISS-245` | `src/common/auth/jwt_parser.rs:23` | `JwtParser::new` sets `validation.validate_aud = false`, skipping audience verification. |
| `surrealdb/surrealdb` | `WARD-JWTAUDISS-245` | `surrealdb/core/src/iam/jwks.rs:216` | JWT validation sets `val.validate_aud = false` during JWKS and key verification. |
| `denoland/deno` | `WARD-RSAPKCS1V15-249` | `ext/node_crypto/lib.rs:462` | Node-compat RSA decrypt/encrypt path exposes `Pkcs1v15Encrypt` (Bleichenbacher/Marvin timing oracle). |
| `denoland/deno` | `WARD-ZEROIZEKEY-244` | `ext/crypto/node_interop.rs:33` | `NodeKeyMaterial` stores raw key bytes (`data: Vec<u8>`) without `Zeroize` / `ZeroizeOnDrop`. |
| `cloudflare/pingora` | `WARD-RUSTLSTLS-247` | `pingora-core/src/connectors/tls/boringssl_openssl/mod.rs:120` | Connector builder permits deprecated TLS 1.0 (`SslVersion::TLS1`) as minimum protocol version. |
| `astral-sh/uv` | `WARD-DEBUGSECRET-050` | `crates/uv-cli/src/lib.rs:7343` | `PublishArgs` derives `Debug` on `password: Option<String>`. |
| `astral-sh/uv` | `WARD-CHMOD-044` | `crates/uv-fs/src/named_temp_file.rs:36` | Sets `Permissions::from_mode(0o666)` on temporary file helper. |
| `zip-rs/zip2` | `WARD-DEBUGSECRET-050` | `src/read/mod.rs:319` | Single finding across 28k LoC: `ZipReadOptions` derives `Debug` on `password`. |
| `salvo-rs/salvo` | `WARD-ZEROIZE-096` | `crates/csrf/src/aes_gcm_cipher.rs:16` | `AesGcmCipher` and `CcpCipher` store raw `aead_key: [u8; 32]` without `ZeroizeOnDrop`. |
| `huggingface/candle` | `WARD-RAWALIGN-138` | `candle-onnx/src/eval.rs:199` | Casts byte buffer `t.raw_data.as_ptr() as *const i32` directly into `slice::from_raw_parts`. |
| `SeaQL/sea-orm` | `WARD-CARGOPATCH-239` | `sea-orm-cli/Cargo.toml:155` | `[patch.crates-io]` overrides `sea-query` and `sea-query-sqlx` using an unpinned `branch = "master"` git reference. |
| `launchbadge/sqlx` | `WARD-FFIPANIC-039` | `sqlx-sqlite/src/connection/collation.rs:134` | `panic!()` inside `extern "C"` callback without `std::panic::catch_unwind`. |
| `tokio-rs/tokio` | `WARD-DROPABORT-134` | `src/runtime/io/driver/uring.rs:148` | `panic!()` / `.unwrap()` inside `Drop::drop` without `!std::thread::panicking()` guard. |
| `diesel-rs/diesel` | `WARD-TOCTOU-064` | `diesel_cli/src/database.rs:442` | Check-then-use `.exists()` before filesystem mutation in CLI utilities. |
| `bytecodealliance/wasmtime` | `WARD-FFIPANIC-039` | `crates/c-api/src/*.rs` | `extern "C"` FFI entrypoints calling `.unwrap()` / `.expect()` (relying on `panic = "abort"` at embedder link time). |

---

## Safe vs Unsafe Adversarial Corpus & Prover Test Suites

Beyond real-world repository scans, `cargo-ward` ships with **163 automated tests across 11 integration test suites** covering **500+ paired vulnerable and hardened Rust scenarios**, **55 RustSec & CVE regression suites**, `.mcp.json` and `claude_desktop_config.json` supply-chain configs, a **520-file seeded AST fuzzer** and end-to-end CLI/SARIF/baseline/git-diff workflows:

| Test Suite | Scope | True-Positive Recall | Safe-Pattern False Positives |
| :--- | :--- | ---: | ---: |
| `mcp_and_agentic_rulepack_tests` (24 suites) | All 39 new CWE rules (`WARD-282` to `WARD-320`): MCP JSON-RPC `tools/call` args to `Command`/FS/SSRF/SQL, hardcoded AI/agent platform keys, dynamic prompt template format injection, unbounded JSON-RPC frames, `.mcp.json` and `claude_desktop_config.json` supply-chain verifier (`--mcp-config` + workspace auto-discovery), Unicode Tag `U+E0000..U+E007F` prompt smuggling, MCP `sampling`/OAuth passthrough/subprocess env, `ureq`/`lettre`/`quinn`/`isahc` TLS skip-verify, unverified JWT claims, fast password hashes, temp-dir TOCTOU, stream OOM, `u64` truncation, FFI `CStr`/`from_raw_parts_mut`/allocator mismatch, CORS `mirror_request`, `bincode`/XML/YAML bombs, HKDF `info`, TLS 1.3 0-RTT, AWS STS/IMDSv1, K8s CLI secrets, Tonic cleartext and `X-Forwarded-Host` poisoning | 100% | 0 |
| `cve_and_rustsec_regressions` (55 suites) | 55 real-world RustSec advisories and CVE patterns spanning path/archive traversal, SQLi, SSRF, JWT, TLS, ReDoS, crypto/nonce reuse, async deadlocks, AI/MCP/ONNX supply chain, `Pin`/`MaybeUninit`/`CString`/raw-slice/transmute FFI soundness, multithreaded `env::set_var` UB and `Cargo.toml` `[patch]` hijacks | 100% | 0 |
| `ecosystem_safe_unsafe_corpus` (16 suites) | Paired vulnerable vs hardened idioms across Tokio, Axum, Actix-web, Tower-HTTP, Hyper, Reqwest, Tonic, SQLx, Diesel, Rusqlite, SeaORM, Rustls, Ring, RustCrypto, Wasmtime, Tar-rs, Zip2, rmcp, Cloud and Supply Chain | 100% | 0 |
| `v083_rulepack_tests` (6 suites) | All 40 new CWE rules (`WARD-242` to `WARD-281`): financial/Web3 & crypto (`f64` money, non-CSPRNG keygen, missing zeroize, JWT `aud`/`iss`, weak Argon2/scrypt/PBKDF2, rustls ALPN/min-TLS, ECDSA nonce reuse, RSA PKCS#1 v1.5, unchecked balance overflow, plaintext key file perms), Wasm/embedded/eBPF (fuel/epoch, WASI root preopen, linear memory limits, MMIO, inline asm, `extern static mut`, eBPF map lookup, `no_std` ISR panic), cloud-native (async-graphql depth/introspection, Tonic max size/reflection, K8s RBAC/hostPath, S3 presigned expiry, AWS TLS, SQLx pool, regex/glob), deep Rust memory/atomics (Relaxed lock sync, `ManuallyDrop`, `Box`/`Arc::from_raw`, `from_utf8_unchecked`, `NonZero`/`unreachable_unchecked`, `copy_nonoverlapping`, `mem::forget` guards, `RefCell` across `.await`) and 2026 AI agents (tool code exec, vector DB filter injection, unvalidated model weight downloads, cross-tenant agent memory) | 100% | 0 |
| `v082_rulepack_tests` (7 suites) | All 41 CWE rules (`WARD-201` to `WARD-241`): SeaORM, Rocket, Salvo, Poem, Redis Lua, MongoDB, Kafka, Tera/Handlebars/MiniJinja/Askama SSTI, Rig/MCP/RAG, `Pin::new_unchecked`, `slice::from_raw_parts`, `CString::from_raw`, lifetime transmutes, `Cargo.toml` `[patch]` hijacks and multithreaded `env::set_var` | 100% | 0 |
| `syntax_fuzz_and_rust2024_tests` (11 suites) | Rust 2024 syntax (`r#ident`, `async ||`, `let...else`, `let` chains, `#[unsafe(no_mangle)]`, `c"..."`), Unicode identifiers & inline format captures, 520-file deterministic seeded AST fuzzer (0 panics, bit-for-bit reproducible), 2,200-function stress file, 1,500-deep nested AST recursion & delimiter guards, symlink loops, oversized files and malformed UTF-8 | 100% | 0 |
| `fp_round2_regressions` (6 suites) | Round-2 precision hardening from the 40-repo audit plus `Cargo.toml` `panic = "abort"` vs `panic = "unwind"` `WARD-FFIPANIC-039` semantics: `WARD-CRYPTO-006` operand taint, positional `return_param_mask` interprocedural filtering, `DefaultBodyLimit::disable` + `RequestBodyLimitLayer`, NaN-guarded `partial_cmp` in FFI, fixed-slice `try_into` and `PathAndQuery`/`Uuid` type refinement | 100% | 0 |
| `prover_v082_tests` (6 suites) | Field-sensitive struct/tuple lattice, multi-hop (2 to 8 hop) interprocedural taint and cross-function sanitizer return proofs, `Arc<Mutex<T>>` lock-guard aliasing, `tokio::spawn` taint propagation, anchored regex & `matches!()` guards, `--explain` diagnostics and rich SARIF 2.1.0 | 100% | 0 |
| `real_world_fp_regression_tests` (4 suites, 48 paired scenarios) | `CString` shadow & length-delimited FFI, `Pin` sub-field replace, range-guarded enum transmute, NLL shadowed `&mut` reborrow, ZST `MaybeUninit`, `Arc::new_uninit_slice` `*mut` init, opaque `*mut c_void` & `Sync`-bounded guards, full-AST MiniJinja callbacks, `splitn().next().unwrap()`, match-arm `.len()` guards, `str::find()` char boundaries, `Err(e)` isolation, `.map_err()` error-closure isolation, paired `for` tuple separation, external-crate lookup isolation, `v_html5escape` format intersection, Actix typed auth extractors and redacted `impl Debug` | 100% | 0 |
| `cli_and_workflow_tests` (11 suites) | `--diff`, `--baseline` line-shift resilience, `--explain`, `--list-rules`, `--stats`, `--show-proofs`, `--cert` / `--verify-cert` Ed25519 tamper detection, `--format sarif|json|github|markdown`, `ward.toml` custom rulepacks, `--fail-on` exit codes and malformed-UTF-8/Rust resilience | 100% | 0 |
| `prover_tests` (17 suites) | Core CFG dominator proofs, interprocedural chains and full `WARD-001` to `WARD-200` verification coverage | 100% | 0 |

---

## Production Dogfood (`Klarion-Guard` SaaS Monorepo & Self-Check)

| Target | Files | Functions | Routes | Sinks | Proved Safe | Findings | Engine Time |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `klarion-guard/saas/crates` (320 rules) | 40 | 988 | 127 | 646 | 484 (86 auth-dominated routes) | 0 | 162 ms |
| `cargo-ward` (self-check, 320 rules) | 15 | 509 | 0 | 266 | 129 | 0 | 260 ms |

---

## Reproduce Locally

Run the bundled 40-repository benchmark harness against your own machine:

```bash
cargo install --path . --force
./scripts/bench_ecosystem.sh
```

Or run the full 163-test verification suite (covering all 320 CWE rules, 5,732 concrete matchers and 500+ safe vs unsafe scenarios):

```bash
cargo test --locked
```
