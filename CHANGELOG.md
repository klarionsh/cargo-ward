# Changelog

All notable changes to **cargo-ward** follow [Semantic Versioning](https://semver.org/) and [Conventional Commits](https://www.conventionalcommits.org/).

## [0.9.0](https://github.com/klarionsh/cargo-ward/compare/v0.8.3...v0.9.0) (2027-01-01)


### Features

* declarative rule registry + 55 CWE rules (404 crate & secret matchers) for v0.3.0 ([99cdf95](https://github.com/klarionsh/cargo-ward/commit/99cdf95b238d66289ebdc6e3f69160e65e1fc275))
* **engine:** expand to 241 CWE rules, 4,296 matchers, field-sensitive interproc prover and 30-repo benchmarks ([f67ad05](https://github.com/klarionsh/cargo-ward/commit/f67ad051f1293ec9cd203899c8170d5364c04720))
* expand cargo-ward to 22 CWE rules (TLS, JWT, XSS, weak crypto, PRNG, Zip Slip, cookies, ReDoS, log leaks, header injection) + --list-rules and --ignore-rule ([d11e2e0](https://github.com/klarionsh/cargo-ward/commit/d11e2e019a245051f1822374b7bf27ea9bcbe08e))
* initial release of cargo-ward v0.1.0 deterministic Rust security verifier ([1994ef1](https://github.com/klarionsh/cargo-ward/commit/1994ef172c3b9df662a3da6bc517ae59651684c8))
* **rules:** expand cargo-ward to 281 CWE rules and 5150+ matchers across crypto, Wasm, K8s, gRPC, GraphQL, atomics and AI agents ([0ebc322](https://github.com/klarionsh/cargo-ward/commit/0ebc3228aae58bc1826fccf13401dd7454f3b65e))
* smart O(1) JSON rule registry, ward.toml, inline suppressions, --explain and 70 CWE rules (924 matchers) for v0.4.0 ([cc215c3](https://github.com/klarionsh/cargo-ward/commit/cc215c3c521f31d9c746347c341e52d29ba53110))
* **v0.5.0:** scale to 102 CWE rules and 1,615 matchers (AI/MCP, deep unsafe/FFI, web/crypto packs) ([34c4fd5](https://github.com/klarionsh/cargo-ward/commit/34c4fd5c9bfb4081b7d6cd1e4c08c57e9cf02d2e))
* **v0.6.0:** multi-core parallel engine, 93% FP reduction on top Rust crates, --diff, --baseline, github/markdown formats ([fe6fda9](https://github.com/klarionsh/cargo-ward/commit/fe6fda9f1fdbbbad4d95a6b1dbf5c00605e99cae))
* **v0.7.0:** scale to 155 CWE rules and 2,673 matchers (Cloud/K8s/gRPC/GraphQL, Tokio/Async DoS, Crypto/WASM/Agentic packs) ([b4500fc](https://github.com/klarionsh/cargo-ward/commit/b4500fc56fbd8b75e1bbaf37d0f040a3dc682b09))
* **v0.8.0:** 200 CWE rules, 3,659 matchers, 120+ safe/unsafe ecosystem corpus and 20-repo benchmark (1.97M LoC in 3.1s) ([a07ce20](https://github.com/klarionsh/cargo-ward/commit/a07ce20f3b91d0f5178eefb4ebf60e5c7ca03d6d))


### Bug Fixes

* **clippy:** simplify bool return guards for latest stable rustc ([596e3a1](https://github.com/klarionsh/cargo-ward/commit/596e3a13164e9a6f05c478738e6c6bbc3205cd38))
* **ffi,cert:** support lazy bool::then null guard for WARD-CSTRPTR-304 ([#3](https://github.com/klarionsh/cargo-ward/issues/3)) and migrate --cert to ECDSA P-384 (v0.8.4) ([75ac899](https://github.com/klarionsh/cargo-ward/commit/75ac899afd08dca8b6b0ebdef751adeb2bf71ff9))
* **frontend:** add AST/delimiter depth caps, Unicode inline format capture, RefCell/atomic FP tightenings and 40-repo 8.10M LoC benchmarks ([bfd0180](https://github.com/klarionsh/cargo-ward/commit/bfd0180cbc927c18bda01aa09e928a33e4a71a3b))
* **prover:** tighten WARD-CRYPTO-006 operand taint, eliminate Round 2 real-world FPs and expand to 40-repo benchmark ([61c5ab5](https://github.com/klarionsh/cargo-ward/commit/61c5ab5f5b674e288ea6e87a69d83a0f1c61fc3d))


### Performance Improvements

* **prover:** lazy CFG/post-dominators, parallel verification and zero-alloc lattice fast paths ([4597a49](https://github.com/klarionsh/cargo-ward/commit/4597a496e5d9c140d4fdfc4ddcc977464e808327))


### Documentation

* add Klarion dark/light SVG lockups, pipeline diagram and dogfood benchmarks ([47d088d](https://github.com/klarionsh/cargo-ward/commit/47d088d1b5cca56602a9b36f7ad0d1e876cc92a8))
* add live crates.io version and downloads badges ([d77fe1e](https://github.com/klarionsh/cargo-ward/commit/d77fe1e4fd101179d94790a790f36442ec849b32))

## [0.8.3](https://github.com/klarionsh/cargo-ward/releases/tag/v0.8.3) (2026-12-30)

### Bug Fixes
- Fixed `WARD-FFIPANIC-039` (`CWE-248`) to parse `Cargo.toml` `[profile.*]` `panic = "abort"`, stop treating `std::panic::catch_unwind` as a valid FFI panic guard when `panic = "abort"` makes `catch_unwind` a no-op and update advisory/remediation guidance to distinguish `panic = "unwind"` from `panic = "abort"` alongside Rust 1.81+ FFI abort semantics ([#1](https://github.com/klarionsh/cargo-ward/issues/1))

## [0.8.2](https://github.com/klarionsh/cargo-ward/releases/tag/v0.8.2) (2026-12-28)

### Features
- Expanded built-in coverage from 281 to **320 CWE rules** (`WARD-001`..`WARD-320`) and **5,732 concrete matchers** (`3,107` crate sinks, `1,539` secret and DB-URI patterns, `591` sanitizers/auth guards and `495` structural matchers)
- Added pure-Rust `.mcp.json` and `claude_desktop_config.json` static supply-chain verifier (`--mcp-config <path>` plus automatic workspace `.mcp.json` discovery) catching unpinned `npx -y`/`uvx`/`bunx` execution, plaintext `env`/`headers` secrets, `sh -c`/`cmd /c` shell wrappers, invisible Unicode Tag (`U+E0000..U+E007F`) prompt smuggling, non-TLS remote MCP URLs and broad host credential mounts with terminal and SARIF 2.1.0 output
- Added AI Agent and MCP JSON-RPC `tools/call` taint verification (`WARD-282`..`WARD-288`, `WARD-295`..`WARD-297`), systems/FFI/crypto/async/cloud rules (`WARD-298`..`WARD-320`), 1-cycle `u128` ASCII bitmask sanitizer pre-filtering and 160 integration tests across 11 suites

## [0.8.1](https://github.com/klarionsh/cargo-ward/releases/tag/v0.8.1) (2026-12-26)

### CI & Release Automation
- Upgraded CI to Node 24-native GitHub Actions (`actions/checkout@v7`), `Swatinem/rust-cache@v2`, strict `cargo clippy --all-targets --locked -- -D warnings` and `--fail-on medium` self-verification
- Added automated cross-platform binary release workflow (Linux x86_64, macOS arm64/x86_64, Windows x86_64 + `SHA256SUMS.txt`)
- Added `release-please` automated SemVer workflow (`fix:` -> patch `0.8.2`), `VERSIONING.md` and `scripts/bump-version.sh`

## [0.8.0](https://github.com/klarionsh/cargo-ward/releases/tag/v0.8.0) (2026-12-26)

### Features
- Scaled to **200 built-in CWE rules** (`WARD-001`..`WARD-200`) and **3,659 concrete matchers** across 11 security domains
- Added 120+ paired safe vs unsafe ecosystem test corpus (`tests/ecosystem_safe_unsafe_corpus.rs`) verifying 100% TP recall and 0% FP rate
- Benchmarked across 20 flagship Rust repositories (1.97M production LoC in 3.13s, 1.01M LoC/s on Tokio) with reproducible `BENCHMARKS.md` and `scripts/bench_ecosystem.sh`

## [0.7.0](https://github.com/klarionsh/cargo-ward/releases/tag/v0.7.0) (2026-12-26)

### Features
- Upgraded `TaintMask` to `u64` and scaled to 155 CWE rules and 2,673 concrete matchers (Cloud/K8s/Docker/S3/gRPC/GraphQL, Tokio async DoS, Wasmtime/WASI, deep crypto and proc-macro supply chain)

## [0.6.0](https://github.com/klarionsh/cargo-ward/releases/tag/v0.6.0) (2026-12-26)

### Features & Performance
- Multi-core parallel parsing, AST-to-IR lowering and CFG/lattice solving via `std::thread::scope` (4x speedup, zero new dependencies)
- Interprocedural resolution hardening cutting false positives by 93% across 15 top Rust repositories
- Added `--diff <GIT_REF>`, line-shift-resilient `--baseline` / `--write-baseline`, `--format terminal|json|markdown|github`, `--stats` and inline rustc-style source excerpts

## [0.5.0](https://github.com/klarionsh/cargo-ward/releases/tag/v0.5.0) (2026-12-26)

### Features
- Scaled to 102 CWE rules and 1,615 concrete matchers (AI/MCP security, deep unsafe/FFI soundness and auth/crypto/web depth)

## [0.4.0](https://github.com/klarionsh/cargo-ward/releases/tag/v0.4.0) (2026-12-22)

### Features
- Smart O(1) modular JSON rule registry (`rules/*.json`), `ward.toml`, custom `--rules` packs and inline `// ward:allow` suppressions (70 CWE rules, 923 matchers)

## [0.1.0 - 0.3.0] (2026-12-22)

- Initial release of `cargo-ward`: `syn` CFG frontend, Lengauer-Tarjan dominator tree, Kildall taint solver, SARIF 2.1.0, Ed25519 proof certificates and `--emit-klarion-policy`
