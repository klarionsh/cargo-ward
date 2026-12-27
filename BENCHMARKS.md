# cargo-ward Ecosystem Benchmarks

`cargo-ward` was stress-tested across **30 major open-source Rust repositories** totaling **4.70 million lines of production Rust code** alongside a **91-test verification suite covering 330+ paired safe vs unsafe scenarios and 30 RustSec/CVE regressions** (`tests/ecosystem_safe_unsafe_corpus.rs`, `tests/cve_and_rustsec_regressions.rs`, `tests/real_world_fp_regression_tests.rs`, `tests/v082_rulepack_tests.rs`, `tests/prover_v082_tests.rs`, `tests/cli_and_workflow_tests.rs` and `tests/prover_tests.rs`) and Klarion's own production Rust monorepo.

Every benchmark below runs a single native release binary with **241 built-in CWE rules**, **4,296 concrete crate, secret and structural matchers** (`2,185` crate sinks, `1,294` secret patterns, `436` sanitizers/auth and `381` structural), **field-sensitive interprocedural lattice verification**, **zero `cargo build`**, **zero nightly toolchain** and **zero network calls**.

---

## 30-Repository Real-World Ecosystem Benchmark

Measured on Apple Silicon (`cargo-ward`, 241 active CWE rules, default production mode excluding `tests/`, `examples/`, `benches/`, `testbench/`, `*_testing/` and generated `*.pb.rs`):

| Repository | Prod LoC | Files | Functions | Sinks | Proved Safe | Findings | Engine Time | Throughput |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `tonic` | 153,193 | 370 | 3,907 | 420 | 222 | 7 | 250 ms | 612,772 LoC/s |
| `tokio` | 126,538 | 459 | 4,343 | 404 | 221 | 19 | 208 ms | 608,355 LoC/s |
| `tracing` | 53,473 | 103 | 1,737 | 136 | 35 | 1 | 98 ms | 545,642 LoC/s |
| `axum` | 37,330 | 116 | 960 | 51 | 31 | 0 | 69 ms | 541,014 LoC/s |
| `rocket` | 64,165 | 254 | 2,142 | 312 | 114 | 3 | 129 ms | 497,403 LoC/s |
| `alloy` | 139,203 | 400 | 6,040 | 348 | 133 | 1 | 281 ms | 495,384 LoC/s |
| `sea-orm` | 127,877 | 453 | 3,625 | 657 | 447 | 14 | 260 ms | 491,834 LoC/s |
| `poem` | 55,700 | 294 | 2,276 | 185 | 106 | 9 | 116 ms | 480,172 LoC/s |
| `tower-http` | 29,127 | 112 | 955 | 52 | 22 | 0 | 61 ms | 477,491 LoC/s |
| `diesel` | 144,615 | 449 | 3,256 | 485 | 305 | 4 | 315 ms | 459,095 LoC/s |
| `hyper` | 23,108 | 63 | 734 | 104 | 18 | 0 | 55 ms | 420,145 LoC/s |
| `reqwest` | 20,602 | 40 | 1,005 | 63 | 22 | 3 | 53 ms | 388,716 LoC/s |
| `ripgrep` | 50,430 | 82 | 2,210 | 231 | 136 | 0 | 130 ms | 387,923 LoC/s |
| `qdrant` | 517,552 | 1,902 | 17,409 | 5,105 | 3,495 | 42 | 1,423 ms | 363,704 LoC/s |
| `actix-web` | 83,206 | 219 | 2,267 | 232 | 100 | 1 | 233 ms | 357,107 LoC/s |
| `salvo` | 132,285 | 273 | 3,864 | 662 | 345 | 3 | 401 ms | 329,887 LoC/s |
| `wasmtime` | 626,591 | 1,632 | 24,566 | 4,313 | 1,913 | 230 | 1,955 ms | 320,506 LoC/s |
| `sqlx` | 66,684 | 364 | 2,783 | 346 | 235 | 13 | 219 ms | 304,493 LoC/s |
| `rust-sdk` (`rmcp`) | 71,238 | 79 | 1,929 | 305 | 52 | 5 | 237 ms | 300,582 LoC/s |
| `clap` | 42,081 | 118 | 1,620 | 332 | 58 | 0 | 147 ms | 286,265 LoC/s |
| `rustls` | 55,376 | 106 | 2,009 | 336 | 151 | 4 | 198 ms | 279,676 LoC/s |
| `meilisearch` | 165,844 | 555 | 5,324 | 1,830 | 1,153 | 24 | 610 ms | 271,875 LoC/s |
| `serde` | 26,430 | 58 | 998 | 148 | 81 | 0 | 106 ms | 249,339 LoC/s |
| `deno` | 561,722 | 836 | 15,160 | 7,382 | 5,385 | 139 | 2,656 ms | 211,491 LoC/s |
| `zip2` | 28,017 | 49 | 736 | 443 | 368 | 1 | 151 ms | 185,543 LoC/s |
| `ruff` | 798,281 | 1,894 | 22,216 | 3,864 | 1,403 | 11 | 4,477 ms | 178,307 LoC/s |
| `tar-rs` | 5,416 | 9 | 277 | 65 | 56 | 0 | 31 ms | 174,709 LoC/s |
| `candle` | 166,051 | 423 | 6,518 | 1,271 | 875 | 3 | 1,085 ms | 153,042 LoC/s |
| `mdBook` | 13,566 | 60 | 339 | 589 | 461 | 5 | 104 ms | 130,442 LoC/s |
| `uv` | 316,731 | 659 | 7,762 | 4,700 | 2,773 | 14 | 7,378 ms | 42,929 LoC/s |
| **Total (30 repos)** | **4,702,432** | **12,431** | **148,967** | **35,371** | **20,716** | **556** | **23,436 ms** | **200,649 LoC/s** |

### Key Takeaways

- **4.70M LoC verified across 241 CWE rules in 23.4 seconds:** `tokio` (126k LoC) verifies in `208 ms` (`608k LoC/s`), `tonic` (153k LoC) in `250 ms` (`612k LoC/s`), `diesel` (144k LoC) in `315 ms`, `meilisearch` (165k LoC) in `610 ms`, `qdrant` (517k LoC) in `1.42 s`, `wasmtime` (626k LoC, 24,566 functions) in `1.96 s` and `deno` (561k LoC) in `2.66 s`.
- **Zero false positives on 7 major production crates across all 241 rules:** `axum`, `clap`, `hyper`, `ripgrep`, `serde`, `tar-rs` and `tower-http` all report `0` findings, while `actix-web` (83k LoC), `alloy` (139k LoC), `tracing` (53k LoC) and `zip2` (28k LoC) each report a single finding.
- **99.98% parse coverage without compiling:** 12,431 production `.rs` files parsed cleanly with only 2 intentional template/doc snippets (`mdBook/guide/src/format/example.rs` and `sea-orm/build-tools/back-async.rs`) skipped gracefully without halting analysis.
- **20,716 mathematical safety proofs emitted:** Every literal SQL statement, bounded allocation, fixed relative redirect, sanitized path, interprocedural sanitizer return proof, redacted `Debug` credential wrapper and auth-dominated route emits an inspectable safety certificate via `--show-proofs`.

---

## Notable Real-World Findings Surfaced

Because `cargo-ward` verifies security invariants without executing code, it surfaces concrete hygiene, soundness and protocol boundary findings across mature codebases (some intentional by crate contract, others actionable hardening opportunities):

| Repository | Rule | Location | Observation |
| :--- | :--- | :--- | :--- |
| `modelcontextprotocol/rust-sdk` | `WARD-DEBUGSECRET-050` | `crates/rmcp/src/transport/auth.rs` | `OAuthClientConfig`, `AuthorizationRequest` and `ClientRegistrationResponse` derive `Debug` on raw `client_secret: Option<String>`. |
| `modelcontextprotocol/rust-sdk` | `WARD-CRYPTO-006` | `crates/rmcp/src/model/skill.rs:108` | `SkillResource::verify` compares `digest != self.digest` with short-circuit `!=` instead of `subtle::ConstantTimeEq`. |
| `astral-sh/uv` | `WARD-DEBUGSECRET-050` | `crates/uv-cli/src/lib.rs:7343` | `PublishArgs` derives `Debug` on `password: Option<String>`. |
| `astral-sh/uv` | `WARD-CHMOD-044` | `crates/uv-fs/src/named_temp_file.rs:36` | Sets `Permissions::from_mode(0o666)` on temporary file helper. |
| `zip-rs/zip2` | `WARD-DEBUGSECRET-050` | `src/read/mod.rs:319` | Single finding across 28k LoC: `ZipReadOptions` derives `Debug` on `password`. |
| `alloy-rs/alloy` | `WARD-DEBUGSECRET-050` | `crates/genesis/src/lib.rs:246` | Single finding across 139k LoC: `GenesisAccount` derives `Debug` on `private_key: Option<B256>`. |
| `salvo-rs/salvo` | `WARD-ZEROIZE-096` | `crates/csrf/src/aes_gcm_cipher.rs:16` | `AesGcmCipher` and `CcpCipher` store raw `aead_key: [u8; 32]` without `ZeroizeOnDrop`. |
| `huggingface/candle` | `WARD-RAWALIGN-138` | `candle-onnx/src/eval.rs:199` | Casts byte buffer `t.raw_data.as_ptr() as *const i32` directly into `slice::from_raw_parts`. |
| `SeaQL/sea-orm` | `WARD-CARGOPATCH-239` | `sea-orm-cli/Cargo.toml:155` | `[patch.crates-io]` overrides `sea-query` and `sea-query-sqlx` using an unpinned `branch = "master"` git reference. |
| `launchbadge/sqlx` | `WARD-FFIPANIC-039` | `sqlx-sqlite/src/connection/collation.rs:134` | `panic!()` inside `extern "C"` callback without `std::panic::catch_unwind`. |
| `launchbadge/sqlx` | `WARD-HASH-016` / `WARD-RSAOAEP-140` | `sqlx-mysql/src/connection/auth.rs` | Legacy wire-protocol SHA-1 / RSA-OAEP-SHA1 authentication paths accurately flagged for audit visibility. |
| `tokio-rs/tokio` | `WARD-DROPABORT-134` | `src/runtime/io/driver/uring.rs:148` | `panic!()` / `.unwrap()` inside `Drop::drop` without `!std::thread::panicking()` guard. |
| `diesel-rs/diesel` | `WARD-TOCTOU-064` | `diesel_cli/src/database.rs:442` | Check-then-use `.exists()` before filesystem mutation in CLI utilities. |
| `bytecodealliance/wasmtime` | `WARD-FFIPANIC-039` | `crates/c-api/src/*.rs` | `extern "C"` FFI entrypoints calling `.unwrap()` / `.expect()` (relying on `panic = "abort"` at embedder link time). |

---

## Safe vs Unsafe Adversarial Corpus & Prover Test Suites

Beyond real-world repository scans, `cargo-ward` ships with **91 automated tests across 7 integration test suites** covering **330+ paired vulnerable and hardened Rust scenarios**, **30 RustSec & CVE regression suites** and end-to-end CLI/SARIF/baseline/git-diff workflows:

| Test Suite | Scope | True-Positive Recall | Safe-Pattern False Positives |
| :--- | :--- | ---: | ---: |
| `ecosystem_safe_unsafe_corpus` (16 suites) | Paired vulnerable vs hardened idioms across Tokio, Axum, Actix-web, Tower-HTTP, Hyper, Reqwest, Tonic, SQLx, Diesel, Rusqlite, SeaORM, Rustls, Ring, RustCrypto, Wasmtime, Tar-rs, Zip2, rmcp, Cloud and Supply Chain | 100% | 0 |
| `cve_and_rustsec_regressions` (30 suites) | 30 real-world RustSec advisories and CVE patterns (`CVE-2018-1002203`, `CVE-2015-9235`, `CVE-2016-10555`, `CVE-2022-24713`, `CVE-2017-1000117`, `CVE-2021-32714`, `RUSTSEC-2021-0092`, `RUSTSEC-2020-0038`, `RUSTSEC-2021-0128`, `RUSTSEC-2020-0006`, `RUSTSEC-2020-0005`, `RUSTSEC-2020-0048`, `RUSTSEC-2020-0060`, `RUSTSEC-2021-0076` and more) | 100% | 0 |
| `v082_rulepack_tests` (7 suites) | All 41 new CWE rules (`WARD-201` to `WARD-241`): SeaORM, Rocket, Salvo, Poem, Redis Lua, MongoDB, Kafka, Tera/Handlebars/MiniJinja/Askama SSTI, Rig/MCP/RAG, `Pin::new_unchecked`, `slice::from_raw_parts`, `CString::from_raw`, lifetime transmutes, `Cargo.toml` `[patch]` hijacks and multithreaded `env::set_var` | 100% | 0 |
| `prover_v082_tests` (6 suites) | Field-sensitive struct/tuple lattice, multi-hop (2 to 8 hop) interprocedural taint and cross-function sanitizer return proofs, `Arc<Mutex<T>>` lock-guard aliasing, `tokio::spawn` taint propagation, anchored regex & `matches!()` guards, `--explain` diagnostics and rich SARIF 2.1.0 | 100% | 0 |
| `real_world_fp_regression_tests` (4 suites, 48 paired scenarios) | `CString` shadow & length-delimited FFI, `Pin` sub-field replace, range-guarded enum transmute, NLL shadowed `&mut` reborrow, ZST `MaybeUninit`, `Arc::new_uninit_slice` `*mut` init, opaque `*mut c_void` & `Sync`-bounded guards, full-AST MiniJinja callbacks, `splitn().next().unwrap()`, match-arm `.len()` guards, `str::find()` char boundaries, `Err(e)` isolation, `.map_err()` error-closure isolation, paired `for` tuple separation, external-crate lookup isolation, `v_html5escape` format intersection, Actix typed auth extractors and redacted `impl Debug` | 100% | 0 |
| `cli_and_workflow_tests` (11 suites) | `--diff`, `--baseline` line-shift resilience, `--explain`, `--list-rules`, `--stats`, `--show-proofs`, `--cert` / `--verify-cert` Ed25519 tamper detection, `--format sarif|json|github|markdown`, `ward.toml` custom rulepacks, `--fail-on` exit codes and malformed-UTF-8/Rust resilience | 100% | 0 |
| `prover_tests` (17 suites) | Core CFG dominator proofs, interprocedural chains and full `WARD-001` to `WARD-200` verification coverage | 100% | 0 |

---

## Production Dogfood (`Klarion-Guard` SaaS Monorepo & Self-Check)

| Target | Files | Functions | Routes | Sinks | Proved Safe | Findings | Engine Time |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `klarion-guard/saas/crates` | 40 | 875 | 125 | 552 | 445 (87 auth-dominated routes) | 0 | 119 ms |
| `cargo-ward` (self-check, 241 rules) | 14 | 312 | 0 | 179 | 81 | 0 | 315 ms |

---

## Reproduce Locally

Run the bundled 30-repository benchmark harness against your own machine:

```bash
cargo install --path . --force
./scripts/bench_ecosystem.sh
```

Or run the full 91-test verification suite (covering all 241 CWE rules, 4,296 concrete matchers and 330+ safe vs unsafe scenarios):

```bash
cargo test --locked
```
