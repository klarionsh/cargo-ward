# cargo-ward Ecosystem Benchmarks

`cargo-ward` was stress-tested across **40 major open-source Rust repositories** totaling **8.10 million lines of production Rust code** alongside a **136-test verification suite covering 450+ paired safe vs unsafe scenarios, 55 RustSec/CVE regressions and a 520-file seeded AST fuzzer** (`tests/ecosystem_safe_unsafe_corpus.rs`, `tests/cve_and_rustsec_regressions.rs`, `tests/real_world_fp_regression_tests.rs`, `tests/fp_round2_regressions.rs`, `tests/v082_rulepack_tests.rs`, `tests/v083_rulepack_tests.rs`, `tests/prover_v082_tests.rs`, `tests/syntax_fuzz_and_rust2024_tests.rs`, `tests/cli_and_workflow_tests.rs` and `tests/prover_tests.rs`) plus Klarion's own production Rust monorepo.

Every benchmark below runs a single native release binary with **281 built-in CWE rules**, **5,186 concrete crate, secret and structural matchers** (`2,817` crate sinks, `1,402` secret patterns, `532` sanitizers/auth and `435` structural), **field-sensitive interprocedural lattice verification**, **zero `cargo build`**, **zero nightly toolchain** and **zero network calls**.

---

## 40-Repository Real-World Ecosystem Benchmark

Measured on Apple Silicon (`cargo-ward`, 281 active CWE rules, default production mode excluding `tests/`, `examples/`, `benches/`, `testbench/`, `*_testing/` and generated `*.pb.rs`):

| Repository | Prod LoC | Files | Functions | Sinks | Proved Safe | Findings | Engine Time | Throughput |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `tokio` | 126,538 | 459 | 4,343 | 439 | 262 | 18 | 86 ms | 1,471,372 LoC/s |
| `tracing` | 53,473 | 103 | 1,737 | 138 | 37 | 1 | 44 ms | 1,215,295 LoC/s |
| `diesel` | 144,615 | 449 | 3,256 | 496 | 316 | 4 | 123 ms | 1,175,731 LoC/s |
| `sea-orm` | 127,877 | 453 | 3,625 | 658 | 447 | 15 | 113 ms | 1,131,654 LoC/s |
| `rocket` | 64,165 | 254 | 2,142 | 318 | 123 | 2 | 59 ms | 1,087,542 LoC/s |
| `tonic` | 153,193 | 370 | 3,907 | 430 | 231 | 11 | 141 ms | 1,086,475 LoC/s |
| `axum` | 37,330 | 116 | 960 | 51 | 31 | 0 | 35 ms | 1,066,571 LoC/s |
| `tower-http` | 29,127 | 112 | 955 | 48 | 18 | 0 | 28 ms | 1,040,250 LoC/s |
| `vector` | 413,733 | 1,282 | 10,774 | 2,898 | 1,396 | 19 | 403 ms | 1,026,632 LoC/s |
| `alloy` | 139,203 | 400 | 6,040 | 348 | 132 | 2 | 137 ms | 1,016,080 LoC/s |
| `poem` | 55,700 | 294 | 2,276 | 182 | 107 | 6 | 58 ms | 960,344 LoC/s |
| `actix-web` | 83,206 | 219 | 2,267 | 234 | 104 | 1 | 87 ms | 956,390 LoC/s |
| `burn` | 398,164 | 1,331 | 12,856 | 1,715 | 843 | 22 | 425 ms | 936,856 LoC/s |
| `tantivy` | 173,833 | 461 | 5,371 | 742 | 484 | 5 | 187 ms | 929,588 LoC/s |
| `wasmtime` | 626,591 | 1,632 | 24,566 | 4,571 | 2,158 | 248 | 695 ms | 901,569 LoC/s |
| `pingora` | 124,333 | 186 | 3,468 | 566 | 207 | 3 | 139 ms | 894,482 LoC/s |
| `starship` | 58,954 | 262 | 870 | 494 | 160 | 2 | 66 ms | 893,242 LoC/s |
| `salvo` | 132,285 | 273 | 3,864 | 666 | 352 | 3 | 151 ms | 876,059 LoC/s |
| `clap` | 42,081 | 118 | 1,620 | 324 | 50 | 0 | 50 ms | 841,620 LoC/s |
| `qdrant` | 517,552 | 1,902 | 17,409 | 5,271 | 3,665 | 56 | 619 ms | 836,109 LoC/s |
| `surrealdb` | 1,217,651 | 2,249 | 30,970 | 7,474 | 3,442 | 49 | 1,485 ms | 819,967 LoC/s |
| `deno` | 561,722 | 836 | 15,160 | 7,582 | 5,639 | 147 | 703 ms | 799,035 LoC/s |
| `hyper` | 23,108 | 63 | 734 | 104 | 18 | 0 | 29 ms | 796,827 LoC/s |
| `ruff` | 795,372 | 1,884 | 22,100 | 4,275 | 1,856 | 6 | 1,011 ms | 786,718 LoC/s |
| `meilisearch` | 165,844 | 555 | 5,324 | 1,828 | 1,165 | 16 | 211 ms | 785,990 LoC/s |
| `nushell` | 438,553 | 1,596 | 14,921 | 3,011 | 1,919 | 3 | 571 ms | 768,043 LoC/s |
| `reqwest` | 20,602 | 40 | 1,005 | 58 | 18 | 3 | 27 ms | 763,037 LoC/s |
| `rustls` | 55,376 | 106 | 2,009 | 339 | 157 | 1 | 73 ms | 758,575 LoC/s |
| `helix` | 98,529 | 217 | 3,163 | 1,270 | 603 | 0 | 137 ms | 719,189 LoC/s |
| `sqlx` | 66,684 | 364 | 2,783 | 354 | 246 | 13 | 94 ms | 709,404 LoC/s |
| `uv` | 316,731 | 659 | 7,762 | 5,306 | 3,437 | 12 | 448 ms | 706,988 LoC/s |
| `ripgrep` | 50,430 | 82 | 2,210 | 229 | 134 | 0 | 74 ms | 681,486 LoC/s |
| `alacritty` | 33,118 | 85 | 1,183 | 422 | 130 | 0 | 51 ms | 649,372 LoC/s |
| `serde` | 26,430 | 58 | 998 | 150 | 83 | 0 | 41 ms | 644,634 LoC/s |
| `rust-sdk` (`rmcp`) | 71,238 | 79 | 1,929 | 291 | 47 | 4 | 119 ms | 598,638 LoC/s |
| `mdBook` | 13,566 | 60 | 339 | 607 | 479 | 5 | 29 ms | 467,793 LoC/s |
| `candle` | 166,051 | 423 | 6,518 | 1,371 | 975 | 3 | 362 ms | 458,704 LoC/s |
| `zip2` | 28,017 | 49 | 736 | 508 | 434 | 1 | 67 ms | 418,164 LoC/s |
| `tar-rs` | 5,416 | 9 | 277 | 55 | 46 | 0 | 15 ms | 361,066 LoC/s |
| `zellij` | 439,949 | 622 | 14,792 | 5,482 | 2,709 | 32 | 1,300 ms | 338,422 LoC/s |
| **Total (40 repos)** | **8,096,340** | **20,712** | **247,219** | **61,305** | **34,660** | **713** | **10,493 ms** | **771,594 LoC/s** |

### Key Takeaways

- **8.10M LoC verified across 281 CWE rules in 10.49 seconds:** Ten flagship repositories clear **1M+ LoC/s**, led by `tokio` (`1.47M LoC/s`, `86 ms`), `tracing` (`1.22M LoC/s`, `44 ms`), `diesel` (`1.18M LoC/s`, `123 ms`), `sea-orm` (`1.13M LoC/s`, `113 ms`), `rocket` (`1.09M LoC/s`, `59 ms`), `tonic` (`1.09M LoC/s`, `141 ms`), `axum` (`1.07M LoC/s`, `35 ms`), `tower-http` (`1.04M LoC/s`, `28 ms`), `vector` (`1.03M LoC/s`, `403 ms`) and `alloy` (`1.02M LoC/s`, `137 ms`). Even `surrealdb` (1.22M LoC, 30,970 functions) verifies in `1.49 s`, `ruff` (795k LoC) in `1.01 s`, `deno` (561k LoC) in `703 ms`, `wasmtime` (626k LoC) in `695 ms`, `qdrant` (517k LoC) in `619 ms` and `uv` (316k LoC) in `448 ms`.
- **Zero false positives on 9 major production crates across all 281 rules:** `alacritty`, `axum`, `clap`, `helix`, `hyper`, `ripgrep`, `serde`, `tar-rs` and `tower-http` all report `0` findings, while `actix-web` (83k LoC), `rustls` (55k LoC), `tracing` (53k LoC) and `zip2` (28k LoC) each report a single finding. Overall finding density is `0.088` per kLoC (under 1 finding per 11,300 lines of Rust).
- **99.99% parse coverage without compiling:** `20,712` production `.rs` files parsed cleanly with only 2 intentional template/doc snippets (`mdBook/guide/src/format/example.rs` and `sea-orm/build-tools/back-async.rs`) skipped gracefully without halting analysis.
- **34,660 mathematical safety proofs emitted:** Every literal SQL statement, bounded allocation, fixed relative redirect, sanitized path, interprocedural sanitizer return proof, redacted `Debug` credential wrapper and auth-dominated route emits an inspectable safety certificate via `--show-proofs`.

---

## Notable Real-World Findings Surfaced

Because `cargo-ward` verifies security invariants without executing code, it surfaces concrete hygiene, soundness and protocol boundary findings across mature codebases (some intentional by crate contract, others actionable hardening opportunities):

| Repository | Rule | Location | Observation |
| :--- | :--- | :--- | :--- |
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

Beyond real-world repository scans, `cargo-ward` ships with **136 automated tests across 10 integration test suites** covering **450+ paired vulnerable and hardened Rust scenarios**, **55 RustSec & CVE regression suites**, a **520-file seeded AST fuzzer** and end-to-end CLI/SARIF/baseline/git-diff workflows:

| Test Suite | Scope | True-Positive Recall | Safe-Pattern False Positives |
| :--- | :--- | ---: | ---: |
| `cve_and_rustsec_regressions` (55 suites) | 55 real-world RustSec advisories and CVE patterns spanning path/archive traversal, SQLi, SSRF, JWT, TLS, ReDoS, crypto/nonce reuse, async deadlocks, AI/MCP/ONNX supply chain, `Pin`/`MaybeUninit`/`CString`/raw-slice/transmute FFI soundness, multithreaded `env::set_var` UB and `Cargo.toml` `[patch]` hijacks | 100% | 0 |
| `ecosystem_safe_unsafe_corpus` (16 suites) | Paired vulnerable vs hardened idioms across Tokio, Axum, Actix-web, Tower-HTTP, Hyper, Reqwest, Tonic, SQLx, Diesel, Rusqlite, SeaORM, Rustls, Ring, RustCrypto, Wasmtime, Tar-rs, Zip2, rmcp, Cloud and Supply Chain | 100% | 0 |
| `v083_rulepack_tests` (6 suites) | All 40 new CWE rules (`WARD-242` to `WARD-281`): financial/Web3 & crypto (`f64` money, non-CSPRNG keygen, missing zeroize, JWT `aud`/`iss`, weak Argon2/scrypt/PBKDF2, rustls ALPN/min-TLS, ECDSA nonce reuse, RSA PKCS#1 v1.5, unchecked balance overflow, plaintext key file perms), Wasm/embedded/eBPF (fuel/epoch, WASI root preopen, linear memory limits, MMIO, inline asm, `extern static mut`, eBPF map lookup, `no_std` ISR panic), cloud-native (async-graphql depth/introspection, Tonic max size/reflection, K8s RBAC/hostPath, S3 presigned expiry, AWS TLS, SQLx pool, regex/glob), deep Rust memory/atomics (Relaxed lock sync, `ManuallyDrop`, `Box`/`Arc::from_raw`, `from_utf8_unchecked`, `NonZero`/`unreachable_unchecked`, `copy_nonoverlapping`, `mem::forget` guards, `RefCell` across `.await`) and 2026 AI agents (tool code exec, vector DB filter injection, unvalidated model weight downloads, cross-tenant agent memory) | 100% | 0 |
| `v082_rulepack_tests` (7 suites) | All 41 CWE rules (`WARD-201` to `WARD-241`): SeaORM, Rocket, Salvo, Poem, Redis Lua, MongoDB, Kafka, Tera/Handlebars/MiniJinja/Askama SSTI, Rig/MCP/RAG, `Pin::new_unchecked`, `slice::from_raw_parts`, `CString::from_raw`, lifetime transmutes, `Cargo.toml` `[patch]` hijacks and multithreaded `env::set_var` | 100% | 0 |
| `syntax_fuzz_and_rust2024_tests` (11 suites) | Rust 2024 syntax (`r#ident`, `async ||`, `let...else`, `let` chains, `#[unsafe(no_mangle)]`, `c"..."`), Unicode identifiers & inline format captures, 520-file deterministic seeded AST fuzzer (0 panics, bit-for-bit reproducible), 2,200-function stress file, 1,500-deep nested AST recursion & delimiter guards, symlink loops, oversized files and malformed UTF-8 | 100% | 0 |
| `fp_round2_regressions` (3 suites) | Round-2 precision hardening from the 40-repo audit: `WARD-CRYPTO-006` operand taint, positional `return_param_mask` interprocedural filtering, `DefaultBodyLimit::disable` + `RequestBodyLimitLayer`, NaN-guarded `partial_cmp` in FFI, fixed-slice `try_into` and `PathAndQuery`/`Uuid` type refinement | 100% | 0 |
| `prover_v082_tests` (6 suites) | Field-sensitive struct/tuple lattice, multi-hop (2 to 8 hop) interprocedural taint and cross-function sanitizer return proofs, `Arc<Mutex<T>>` lock-guard aliasing, `tokio::spawn` taint propagation, anchored regex & `matches!()` guards, `--explain` diagnostics and rich SARIF 2.1.0 | 100% | 0 |
| `real_world_fp_regression_tests` (4 suites, 48 paired scenarios) | `CString` shadow & length-delimited FFI, `Pin` sub-field replace, range-guarded enum transmute, NLL shadowed `&mut` reborrow, ZST `MaybeUninit`, `Arc::new_uninit_slice` `*mut` init, opaque `*mut c_void` & `Sync`-bounded guards, full-AST MiniJinja callbacks, `splitn().next().unwrap()`, match-arm `.len()` guards, `str::find()` char boundaries, `Err(e)` isolation, `.map_err()` error-closure isolation, paired `for` tuple separation, external-crate lookup isolation, `v_html5escape` format intersection, Actix typed auth extractors and redacted `impl Debug` | 100% | 0 |
| `cli_and_workflow_tests` (11 suites) | `--diff`, `--baseline` line-shift resilience, `--explain`, `--list-rules`, `--stats`, `--show-proofs`, `--cert` / `--verify-cert` Ed25519 tamper detection, `--format sarif|json|github|markdown`, `ward.toml` custom rulepacks, `--fail-on` exit codes and malformed-UTF-8/Rust resilience | 100% | 0 |
| `prover_tests` (17 suites) | Core CFG dominator proofs, interprocedural chains and full `WARD-001` to `WARD-200` verification coverage | 100% | 0 |

---

## Production Dogfood (`Klarion-Guard` SaaS Monorepo & Self-Check)

| Target | Files | Functions | Routes | Sinks | Proved Safe | Findings | Engine Time |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `klarion-guard/saas/crates` (281 rules) | 40 | 961 | 127 | 638 | 481 (86 auth-dominated routes) | 0 | 154 ms |
| `cargo-ward` (self-check, 281 rules) | 14 | 458 | 0 | 253 | 124 | 0 | 259 ms |

---

## Reproduce Locally

Run the bundled 40-repository benchmark harness against your own machine:

```bash
cargo install --path . --force
./scripts/bench_ecosystem.sh
```

Or run the full 136-test verification suite (covering all 281 CWE rules, 5,186 concrete matchers and 450+ safe vs unsafe scenarios):

```bash
cargo test --locked
```
