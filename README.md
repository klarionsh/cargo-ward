<p align="left">
  <a href="https://klarion.sh/docs#cargo-ward">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/klarionsh/cargo-ward/main/assets/ward-banner-dark.svg" />
      <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/klarionsh/cargo-ward/main/assets/ward-banner-light.svg" />
      <img src="https://raw.githubusercontent.com/klarionsh/cargo-ward/main/assets/ward-banner-dark.svg" alt="Klarion cargo-ward" width="100%" />
    </picture>
  </a>
</p>

<p align="left">
  <a href="https://crates.io/crates/cargo-ward">
    <img src="https://img.shields.io/crates/v/cargo-ward?style=flat-square&color=18191b" alt="crates.io" />
  </a>
  <a href="https://crates.io/crates/cargo-ward">
    <img src="https://img.shields.io/crates/d/cargo-ward?style=flat-square&color=18191b" alt="downloads" />
  </a>
  <a href="https://github.com/klarionsh/cargo-ward/actions/workflows/ci.yml">
    <img src="https://img.shields.io/github/actions/workflow/status/klarionsh/cargo-ward/ci.yml?branch=main&style=flat-square&label=CI&color=18191b" alt="CI" />
  </a>
  <a href="https://github.com/klarionsh/cargo-ward/blob/main/LICENSE-MIT">
    <img src="https://img.shields.io/badge/license-MIT%20%2F%20Apache--2.0-18191b?style=flat-square" alt="License" />
  </a>
  <a href="https://github.com/klarionsh/cargo-ward">
    <img src="https://img.shields.io/badge/rust-1.80%2B-18191b?style=flat-square" alt="Rust 1.80+" />
  </a>
  <a href="https://github.com/klarionsh/cargo-ward">
    <img src="https://img.shields.io/badge/telemetry-zero%20%7C%20100%25%20offline-18191b?style=flat-square" alt="100% Offline" />
  </a>
  <a href="https://klarion.sh/sandbox">
    <img src="https://img.shields.io/badge/runtime-Klarion%20Guard-059669?style=flat-square" alt="Klarion Guard" />
  </a>
</p>

<p align="left">
  <a href="#install">Install</a> ·
  <a href="#usage">Usage</a> ·
  <a href="#verification-model">Verification Model</a> ·
  <a href="#properties-verified-320-cwe-rules--5732-concrete-crate--secret-matchers">320 CWE Rules (5,732 Matchers)</a> ·
  <a href="#40-repository-ecosystem-benchmark">40-Repo Benchmark (8.10M LoC)</a> ·
  <a href="BENCHMARKS.md">Full Benchmarks</a> ·
  <a href="#smart-rule-registry-wardtoml--custom-rulepacks">Smart Registry</a> ·
  <a href="#github-actions">GitHub Action</a> ·
  <a href="https://klarion.sh/sandbox">Live Runtime Sandbox</a>
</p>

---

`rustc` proves memory safety and type safety, not security trust boundaries. Dynamic SQL queries, `PathBuf::join` absolute-path overwrites, SSRF sinks, missing route authentication, non-constant-time secret comparisons, permissive CORS, unbounded `bincode`/`yaml`/`pickle` deserialization, Tokio `Mutex` deadlocks across `.await` and UTF-8 slice panics on untrusted input all compile cleanly.

**`cargo-ward`** parses Rust workspaces directly in parallel across CPU cores via `syn`, constructs per-function CSR control-flow graphs and lazy Lengauer-Tarjan dominator/post-dominator trees, computes multi-hop field-sensitive interprocedural call-graph summaries, solves path-sensitive monotone dataflow equations to fixed point and reports proved unsafe witness paths with rustc-style inline source excerpts alongside proved safe invariants at **850k to 1.54M+ LoC/sec**.

- **Zero build & zero execution:** parses Rust source files directly in parallel without `cargo build` or nightly toolchains
- **100% offline & deterministic:** zero network calls, zero LLM tokens, identical proof output on every run
- **320 built-in CWE rules & 5,732 concrete matchers:** covering SQLi, SeaORM, Redis, MongoDB, Kafka, SSTI, SSRF, XSS, unsafe/FFI/atomics soundness, Tokio async DoS, Rustls/RustCrypto/Web3 crypto, Wasmtime/eBPF/embedded, K8s/AWS/gRPC/GraphQL, AI/MCP agents, `.mcp.json` configs and Cargo supply chain
- **PR-ready CI workflows:** `--diff main` git-diff mode, line-shift-resilient `--baseline`, native GitHub Code Scanning `--format sarif` (SARIF 2.1.0), `--explain <RULE|CWE>`, `--format terminal|json|markdown|github` and ECDSA P-384 Merkle proof certificates
- **Static-to-runtime bridge:** exports discovered Axum and Actix routes directly into a fail-open Observe-mode [Klarion Guard](https://klarion.sh) policy

---

## Install

```bash
# From crates.io
cargo install cargo-ward

# Or directly from GitHub
cargo install --git https://github.com/klarionsh/cargo-ward
```

## Usage

```bash
# Verify the current Cargo workspace (including any .mcp.json or mcp.json files)
cargo ward

# Statistically and deterministically verify a standalone .mcp.json or claude_desktop_config.json
cargo ward --mcp-config .mcp.json
cargo ward --mcp-config ./claude_desktop_config.json --sarif mcp.sarif

# Show coverage breakdown across all 11 domains (320 CWE rules, 5,732 matchers)
cargo ward --stats

# List all 320 built-in CWE rules and 5,732 concrete crate/secret matchers
cargo ward --list-rules

# Explain any rule code or CWE with safe Rust idioms, proof-guard hints and registered crate sinks
cargo ward --explain WARD-SQLI-001
cargo ward --explain CWE-89

# Only report findings on files touched relative to main (ideal for PR gates)
cargo ward --diff main --fail-on high

# Save a line-shift-resilient baseline and fail only on newly introduced findings
cargo ward --write-baseline .ward-baseline.json
cargo ward --baseline .ward-baseline.json --fail-on medium

# Render PR Markdown summary, GitHub Actions annotations, JSON or SARIF 2.1.0
cargo ward --format markdown
cargo ward --format github
cargo ward --format sarif > ward.sarif
cargo ward --sarif ward.sarif --fail-on high --ignore-rule WARD-PANIC-007

# Scaffold a workspace ward.toml or load external JSON rulepacks
cargo ward --init-config
cargo ward --rules ./security/company-rules.json

# Verify a specific directory and display mathematically proved-safe invariants
cargo ward ./crates --show-proofs

# Issue and verify an ECDSA P-384 Merkle proof certificate
cargo ward --cert ward.cert.json
cargo ward --verify-cert ward.cert.json

# Generate a ready-to-import Observe-mode Klarion Guard policy for discovered HTTP routes
cargo ward --emit-klarion-policy klarion-policy.json
```

## Example Output

```text
PROVED UNSAFE [WARD-SQLI-001 / CWE-89] SQL injection via untrusted dynamic query
  --> src/handlers/users.rs:42:13 (in search_handler)
   42 |     let _ = sqlx::raw_sql(&format!("SELECT * FROM users WHERE name = '{}'", q.name));
      |             ^
   1 | source  HTTP extractor `Query<SearchParams>` (src/handlers/users.rs:38:22)
   2 | call    passes tainted `p` as param `email` into `run_raw_lookup()` (src/handlers/users.rs:42:13)
   3 | sink    interprocedural sink `sqlx::raw_sql` inside `run_raw_lookup` (src/db/users.rs:19:17)
  witness: p = "' OR 1=1 --" reaches dynamic SQL sink `sqlx::raw_sql` without parameterized `.bind()`
  fix:     Use compile-time checked or parameterized queries (`sqlx::query("SELECT ... WHERE id = $1").bind(val)`), never `format!()` into SQL.

Checked 40 Rust files (961 functions, 127 routes, 638 sinks) in 154ms · 0 network calls
```

---

## Verification Model

<p align="left">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/klarionsh/cargo-ward/main/assets/pipeline-dark.svg" />
    <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/klarionsh/cargo-ward/main/assets/pipeline-light.svg" />
    <img src="https://raw.githubusercontent.com/klarionsh/cargo-ward/main/assets/pipeline-dark.svg" alt="cargo-ward four-stage verification pipeline" width="100%" />
  </picture>
</p>

`cargo-ward` lowers Rust source files into a language-agnostic control-flow and dataflow IR and runs three deterministic passes:

1. **Interprocedural Call-Graph Summary Fixpoint:** computes multi-hop (2 to 8 hop), field-aware, signature-checked parameter-to-sink summaries (`param_i.field -> sink`) alongside cross-function sanitizer return proofs, auth and CSRF helper summaries across the workspace.
2. **CFG & Lengauer-Tarjan Dominator/Post-Dominator Analysis:** builds a directed control-flow graph per function with branch-sensitive guard refinement edges (`if !is_safe(&p) { return Err(...); }`, anchored regexes, `matches!()` literal allowlists, match-arm `.len()` guards and Axum `.route_layer(...)` / `.nest(...)` middleware auth dominance).
3. **Field-Sensitive Alias-Aware Topological Worklist Solver:** propagates a field-qualified may-analysis taint lattice (`union` at joins, including `Arc<Mutex<T>>` lock-guard back-propagation) and a must-analysis auth/CSRF dominance lattice (`intersection` at joins) until convergence.

### Properties Verified (320 CWE Rules · 5,732 Concrete Crate & Secret Matchers)

`cargo-ward` ships with **320 built-in CWE security rules** compiled from modular JSON rulepacks under [`rules/`](rules/) into O(1) indexed lookup tables covering **3,107 Rust ecosystem crate sinks & weak crypto primitives**, **1,539 live provider secret & DB-URI patterns** (with Shannon entropy filtering), **591 built-in sanitizers/auth guards** and **495 structural/CFG/FFI/async/AI/MCP/cloud/supply-chain matchers** across 11 domains (`cargo ward --stats`):

| Domain | Rules | Critical | High | Medium | Highlights |
| :--- | ---: | ---: | ---: | ---: | :--- |
| **Unsafe & FFI** | 61 | 39 | 20 | 2 | Double-free, `Box`/`Arc::from_raw`, `libc::malloc` allocator mismatch, `CStr::from_ptr` & `from_raw_parts_mut` null/align hazards, `u64 as usize` alloc truncation, `with_exposed_provenance` int-to-ptr, `ManuallyDrop`, `copy_nonoverlapping`, `from_utf8_unchecked`, Relaxed atomic locks, MMIO, eBPF map deref, `extern "C"` panics |
| **AI & MCP** | 44 | 19 | 23 | 2 | MCP JSON-RPC `tools/call` args to `Command`/FS/SSRF/SQL, `.mcp.json` supply-chain verifier (`npx -y`/`uvx` unpinned exec, plaintext `env` secrets, `sh -c` wrappers, Unicode Tag `U+E0000..U+E007F` smuggling, non-TLS remote URLs), MCP `sampling` & token passthrough, unbounded stdio JSON-RPC reads, prompt template injection, hardcoded AI platform keys |
| **Crypto & TLS** | 39 | 12 | 26 | 1 | Timing side channels, `ureq`/`lettre`/`quinn`/`isahc` TLS skip-verify, TLS 1.3 0-RTT early-data replay, HKDF `info` domain-separation collisions, fast unsalted password digests, `f64` money & unchecked balance overflow, non-CSPRNG keygen, missing `Zeroize`, ECDSA nonce reuse, RSA PKCS#1 v1.5, weak Argon2/scrypt/PBKDF2 |
| **Async & DoS** | 37 | 0 | 19 | 18 | Unbounded stream `read_to_end` & `BodyExt::collect`, `spawn_blocking` handler loops, silent security audit channel drops, `Mutex`/`RwLock`/`RefCell` across `.await`, `mem::forget` lock guards, Wasmtime fuel/epoch & linear memory limits, `async-graphql` depth/complexity, Tonic `max_decoding_message_size`, SQLx pool limits |
| **Injection** | 34 | 10 | 20 | 4 | SQLi, SeaORM raw queries, Redis Lua/command injection, MongoDB `$where`/BSON, vector DB filter injection, Tera/Handlebars/MiniJinja/Askama SSTI, CMD/arg injection, Rhai/Lua/JS/WASM script, LDAP, XPath, XML, GraphQL, SVG, Markdown XSS, CRLF |
| **Web & Network** | 27 | 3 | 12 | 12 | CORS `mirror_request` & credentialed wildcard reflection, Tonic cleartext remote gRPC endpoints, HTTP/2 unbounded concurrent streams, `X-Forwarded-Host` URL poisoning, SSRF, IPv4-only SSRF bypass, WebSocket connect & Origin, insecure proxy IP extractors, DNS lookup, HTTP smuggling, CSP, HSTS, open redirects |
| **Auth & Session** | 26 | 5 | 20 | 1 | Route auth dominance (Axum/Actix/Rocket/Salvo/Poem), unverified base64/unchecked JWT payload claims, JWT `aud`/`iss`, alg confusion & `kid`, Tonic gRPC auth & unauthenticated reflection, `async-graphql` introspection in prod, cookie CSRF, raw `CookieJar` flags, session fixation, auth rate limits, OAuth state/PKCE, IDOR |
| **FS & Deser** | 22 | 4 | 16 | 2 | `bincode` length-prefix OOM bombs, XML/YAML entity & alias expansion bombs, non-atomic `temp_dir().join` TOCTOU, `PathBuf::join`, WASI root preopen escape, path NUL byte, Zip/Tar Slip, tar symlink escape, zip/gzip bombs, `rkyv`, `serde_pickle`, `memmap2`, world-readable key perms |
| **Cloud & Infra** | 11 | 6 | 3 | 2 | AWS STS `assume_role` missing `ExternalId`, direct AWS IMDSv1 fetches, Kubernetes secrets in container CLI `args`, Cloud IMDS (`169.254.169.254`), Kubernetes RBAC wildcards & `host_path`/privileged pods, Docker `docker.sock` mount, AWS S3 `PublicRead` & presigned URL expiry, AWS SDK TLS bypass |
| **Supply Chain** | 10 | 6 | 3 | 1 | `build.rs` network/shell download & env/SSH exfil, `#[proc_macro]` compile-time exec, unpinned/wildcard/`http://` `Cargo.toml` deps, `[patch]`/`[replace]` hijacks, workspace-escaping paths, insecure `[profile.release]` |
| **Secrets & PII** | 9 | 2 | 4 | 3 | 1,539 provider secret prefixes & DB URI patterns, `#[derive(Debug)]` secret structs, cleartext secret & PII (`ssn`, `credit_card`, `iban`) logging, query secrets |

<details>
<summary><strong>Core Injection, Auth, Web & Secrets (WARD-001 to WARD-022)</strong></summary>

| Code | CWE | Severity | Property |
| :--- | :--- | :--- | :--- |
| `WARD-SQLI-001` | CWE-89 | `Critical` | Untrusted dynamic SQL flowing into `sqlx`, `diesel`, `sea_orm`, `rusqlite`, `mysql_async`, `libsql`, `duckdb`, `execute_batch`, `simple_query` |
| `WARD-PATH-002` | CWE-22 | `High` | Untrusted paths reaching `PathBuf::join`/`push` (absolute-path overwrite) or `std::fs`/`tokio::fs`/`async_fs` without dominating containment guard |
| `WARD-CMD-003` | CWE-78 | `Critical` | Untrusted input reaching `std`/`tokio`/`async_process::Command::new`, `duct::cmd`, `subprocess::Exec::shell` or shell `-c`/`/C` |
| `WARD-SSRF-004` | CWE-918 | `Critical` | Untrusted URLs reaching `reqwest`, `ureq`, `surf`, `isahc`, `tonic::Endpoint`, `tokio_tungstenite`, `TcpStream` or `UdpSocket` |
| `WARD-REDIR-005` | CWE-601 | `High` | Untrusted redirect targets reaching `Redirect::to`/`permanent`/`temporary` without relative-path guard or fixed relative prefix |
| `WARD-CRYPTO-006` | CWE-208 | `High` | Short-circuit `==` / `!=` on cryptographic secret, HMAC, signature or token hash values instead of `subtle::ConstantTimeEq` |
| `WARD-PANIC-007` | CWE-248 | `Medium` | Untrusted handler input reaching raw slice indexing `&s[..n]` or `.unwrap()`/`.expect()` without dominating bounds check |
| `WARD-UNSAFE-008` | CWE-119 | `Critical` | Untrusted input reaching `unsafe` operations (`from_raw_parts`, `get_unchecked`, `transmute`, `set_len`, `copy_nonoverlapping`) without bounds proof |
| `WARD-AUTH-009` | CWE-862 | `High` | Mutating HTTP routes (`POST`/`PUT`/`PATCH`/`DELETE`) in Axum/Actix not dominated by an auth extractor, middleware layer or session check |
| `WARD-SECRET-010` | CWE-798 | `Critical` | **343 verified secret patterns & 125 secret keywords** (AWS, GCP, Stripe, GitHub, GitLab, OpenAI, Anthropic, HuggingFace, Slack, Discord, SendGrid, Twilio, Supabase, Vault, PEMs) |
| `WARD-CORS-011` | CWE-942 | `High` | `CorsLayer::permissive()`, `actix_cors::Cors::permissive()` or wildcard origin (`Any`) combined with `allow_credentials(true)` |
| `WARD-DESER-012` | CWE-502 | `High` | Unbounded `bincode`, `rmp_serde`, `ciborium`, `serde_cbor`, `serde_yaml`, `ron` deserialization on untrusted input |
| `WARD-TLS-013` | CWE-295 | `Critical` | TLS certificate or hostname verification disabled (`danger_accept_invalid_certs(true)`, `NoCertificateVerification`) |
| `WARD-JWT-014` | CWE-347 | `Critical` | JWT signature validation disabled (`insecure_decode`, `insecure_disable_signature_validation()`, `Algorithm::None`) |
| `WARD-XSS-015` | CWE-79 | `High` | Unescaped untrusted input flowing into `axum::response::Html`, `maud::PreEscaped` or `text/html` response bodies |
| `WARD-HASH-016` | CWE-328 | `High` | Broken cryptographic hashes (`MD5`, `MD4`, `SHA-1`, `RIPEMD-160`) invoked outside tests |
| `WARD-RAND-017` | CWE-338 | `High` | Non-CSPRNG (`SmallRng`, `fastrand`, `oorandom`) or constant `seed_from_u64` in token/session/nonce/key contexts |
| `WARD-ZIP-018` | CWE-22 | `High` | Archive extraction path traversal (Zip Slip / Tar Slip) joining `ZipFile::name()` or `Entry::path()` without `enclosed_name()` |
| `WARD-COOKIE-019` | CWE-614 | `High` | Insecure cookie builder flags (`.http_only(false)` or `.secure(false)`) |
| `WARD-REGEX-020` | CWE-1333 | `Medium` | Untrusted dynamic `Regex::new` / `fancy_regex::Regex::new` / `pcre2` ReDoS without `regex::escape` or `size_limit` |
| `WARD-LOG-021` | CWE-532 | `High` | Cleartext secret, token or password interpolated directly into `info!`, `warn!`, `error!`, `debug!`, `println!` logs |
| `WARD-HEADER-022` | CWE-113 | `High` | Untrusted input formatted into `Content-Disposition` filename, `Set-Cookie` or raw HTTP response headers |

</details>

<details>
<summary><strong>Deep Rust Unsafe/FFI, Async Tokio DoS, Crypto, Supply Chain & AI/MCP Pack (WARD-023 to WARD-070)</strong></summary>

| Code | CWE | Severity | Property |
| :--- | :--- | :--- | :--- |
| `WARD-NOSQL-023` | CWE-943 | `High` | Dynamic `redis::cmd(&tainted)` or NoSQL operator injection |
| `WARD-SSTI-024` | CWE-1336 | `Critical` | Server-side template injection (`Tera::one_off`, `Handlebars::render_template`, `add_raw_template`, `add_template`) |
| `WARD-SCRIPT-025` | CWE-94 | `Critical` | Dynamic script, WASM or shared-library execution (`mlua`, `rhai::Engine::eval`, `wasmtime::Module::new`, `libloading::Library::new`) |
| `WARD-LDAP-026` | CWE-90 | `High` | Unescaped untrusted filter in `ldap.search(...)` |
| `WARD-EMAIL-027` | CWE-93 | `High` | Untrusted input in SMTP/email subjects (`lettre::Message::builder().subject(...)`) |
| `WARD-JWTEXP-028` | CWE-613 | `High` | JWT lifetime checks disabled (`validation.validate_exp = false` / `validate_nbf = false`) |
| `WARD-AUTHBYPASS-029` | CWE-288 | `Critical` | Environment-variable auth bypass backdoor (`SKIP_AUTH`, `DISABLE_AUTH`, `AUTH_BYPASS`) |
| `WARD-CIPHER-030` | CWE-327 | `High` | Broken cipher or insecure mode (`DES`, `RC4`, `Blowfish`, `AES-ECB`, `RSA PKCS#1 v1.5` encryption) |
| `WARD-STATICIV-031` | CWE-329 | `High` | Hardcoded static IV or AEAD nonce (`Nonce::from_slice(b"...")`) |
| `WARD-WEAKKEY-032` | CWE-326 | `High` | Weak RSA asymmetric key length (`RsaPrivateKey::new` < 2048 bits) |
| `WARD-WEAKKDF-033` | CWE-916 | `High` | Weak password hashing (`bcrypt` cost < 10 or fast unsalted `Sha256::digest`/`blake3::hash` on passwords) |
| `WARD-HARDKEY-034` | CWE-321 | `Critical` | Hardcoded cryptographic signing/encryption key (`EncodingKey::from_secret(b"...")`, `Hmac::new_from_slice(b"...")`) |
| `WARD-CLEARTEXT-035` | CWE-319 | `High` | Cleartext `http://` (non-localhost) transmission with `.bearer_auth()` or `.basic_auth()` |
| `WARD-OLDTLS-036` | CWE-757 | `High` | Deprecated TLS 1.0 / 1.1 protocol version permitted |
| `WARD-UNINIT-037` | CWE-908 | `Critical` | Uninitialized memory UB (`std::mem::uninitialized()`) |
| `WARD-CSTRUAF-038` | CWE-416 | `Critical` | Immediate FFI use-after-free via temporary `CString::new(...).unwrap().as_ptr()` drop |
| `WARD-FFIPANIC-039` | CWE-248 | `Critical` | Uncaught `.unwrap()` / `.expect()` / `panic!()` inside `extern "C"` (process abort on Rust 1.81+ / pre-1.81 UB; flags ineffective `catch_unwind` when `Cargo.toml` sets `panic = "abort"`) |
| `WARD-STATICMUT-040` | CWE-758 | `High` | Mutable global `static mut` risking data races and UB |
| `WARD-RKYV-041` | CWE-502 | `Critical` | Unchecked zero-copy deserialization (`rkyv::from_bytes_unchecked`, `archived_root`, `access_unchecked`) |
| `WARD-ZIPBOMB-042` | CWE-409 | `High` | Unbounded decompression (`GzDecoder`/`ZlibDecoder`/`zstd::Decoder` -> `read_to_end` without `.take()`) |
| `WARD-TEMPFILE-043` | CWE-377 | `Medium` | Predictable `/tmp/` file write instead of `tempfile::NamedTempFile` |
| `WARD-CHMOD-044` | CWE-732 | `High` | World-writable filesystem permissions (`Permissions::from_mode(0o777)` / `0o666`) |
| `WARD-BODYLIMIT-045` | CWE-770 | `High` | HTTP body limit disabled (`DefaultBodyLimit::disable()` or `to_bytes(..., usize::MAX)`) |
| `WARD-OOMALLOC-046` | CWE-770 | `High` | Unbounded heap allocation (`Vec::with_capacity(tainted)` without dominating upper bound or `.min()`) |
| `WARD-LEAK-047` | CWE-401 | `High` | Permanent heap memory leak (`Box::leak`, `Vec::leak`, `mem::forget`) inside HTTP handlers |
| `WARD-ASYNCBLOCK-048` | CWE-400 | `Medium` | Blocking `std::thread::sleep` or `reqwest::blocking` inside `async fn` |
| `WARD-MUTEXAWAIT-049` | CWE-833 | `High` | Holding `std::sync::MutexGuard` across `.await` in `async fn` (Tokio deadlock) |
| `WARD-DEBUGSECRET-050` | CWE-532 | `High` | `#[derive(Debug)]` on structs with unredacted `password`, `private_key`, `api_secret` or `jwt_secret` fields |
| `WARD-DBURI-051` | CWE-259 | `Critical` | Hardcoded password inside `postgres://`, `mysql://`, `mongodb+srv://`, `redis://` or `amqp://` URI |
| `WARD-ERRLEAK-052` | CWE-209 | `Medium` | Raw `{:?}` internal error details returned in HTTP `(StatusCode::..., format!("{:?}", err))` responses |
| `WARD-MCPCMD-053` | CWE-77 | `Critical` | Untrusted AI/MCP `#[tool]` argument flowing into OS command, filesystem or SSRF sink |
| `WARD-PROMPTINJ-054` | CWE-74 | `High` | Untrusted HTTP input dynamically interpolated into `system_prompt` |
| `WARD-BUILDRS-055` | CWE-506 | `Critical` | Suspicious outbound network or `curl`/`wget` download inside `build.rs` at compile time |
| `WARD-EXPR-056` | CWE-917 | `High` | Expression / filter language injection (`cel_interpreter`, `jmespath`, `jsonpath`) |
| `WARD-CSV-057` | CWE-1236 | `Medium` | CSV formula injection (`=`, `+`, `-`, `@`) via `csv::Writer::write_record` |
| `WARD-XXE-058` | CWE-611 | `High` | Unsafe XML parsing (`libxml`, `roxmltree`) risking XXE or entity expansion |
| `WARD-UPLOAD-059` | CWE-434 | `High` | Unvalidated multipart upload filename used directly in storage path |
| `WARD-ARG-060` | CWE-88 | `High` | OS command argument injection (`git`, `tar`, `rsync`, `ssh`, `curl`, `find` without `--`) |
| `WARD-HOST-061` | CWE-644 | `Medium` | Untrusted HTTP `Host` header interpolated into absolute reset/callback URLs |
| `WARD-WSORIG-062` | CWE-346 | `High` | `WebSocketUpgrade` handler missing `Origin` header validation (CSWSH) |
| `WARD-NOTIMEOUT-063` | CWE-400 | `Medium` | Outbound `reqwest::Client::new()` constructed without explicit request timeout |
| `WARD-TOCTOU-064` | CWE-367 | `Medium` | Filesystem TOCTOU race (`if path.exists()` before `write`/`create`/`remove_file`) |
| `WARD-RAWDEREF-065` | CWE-824 | `Critical` | Raw pointer dereference inside `unsafe` without dominating `.is_null()` check |
| `WARD-UNSAFESEND-066` | CWE-362 | `High` | Manual `unsafe impl Send` / `Sync` bypassing compiler thread-safety proofs |
| `WARD-DIVZERO-067` | CWE-369 | `Medium` | Untrusted integer divisor (`/` or `%`) in handler without `!= 0` guard or `checked_div` |
| `WARD-LOCKPOISON-068` | CWE-662 | `Medium` | `std::sync::Mutex::lock().unwrap()` inside request handlers risking cascading lock-poison DoS |
| `WARD-QUERYSECRET-069` | CWE-598 | `High` | Sensitive credential (`password`, `api_key`, `access_token`) accepted via URL `Query<...>` |
| `WARD-CARGOTOML-070` | CWE-829 | `High` | `Cargo.toml` unpinned `git` dependency (missing `rev`/`tag`) or wildcard `"*"` version |

</details>

<details>
<summary><strong>AI/MCP Security, Deep Unsafe/FFI Soundness & Web/Auth/Crypto Depth (WARD-071 to WARD-102)</strong></summary>

| Code | CWE | Severity | Property |
| :--- | :--- | :--- | :--- |
| `WARD-MCPAUTH-071` | CWE-862 | `Critical` | Exposed `/mcp` or `/mcp/sse` endpoint lacks dominating authentication middleware or token check |
| `WARD-LLMEXEC-072` | CWE-94 | `Critical` | Untrusted LLM or agent output executed in shell, script engine (`rhai`, `mlua`, `boa`, `deno_core`) or dynamic library |
| `WARD-AGENTLOOP-073` | CWE-400 | `High` | Unbounded async AI agent or tool `loop` without maximum step/turn cap |
| `WARD-LLMENVLEAK-074` | CWE-200 | `High` | MCP or AI tool handler enumerates process environment secrets (`env::vars()`) |
| `WARD-LLMXSS-075` | CWE-79 | `High` | LLM or agent output rendered into raw `Html`/`PreEscaped`/`text/html` without `ammonia::clean` or HTML escaping |
| `WARD-MODELDESER-076` | CWE-502 | `Critical` | Untrusted ML model weights (`ort`, `tch`, `candle`, `safetensors`, `llama_cpp`, `xgboost`) loaded without digest verification |
| `WARD-MCPFS-077` | CWE-22 | `Critical` | MCP filesystem tool reads or writes paths without workspace canonical containment |
| `WARD-RAGSSRF-078` | CWE-918 | `Critical` | AI agent or RAG URL fetcher performs outbound HTTP without SSRF egress validation |
| `WARD-DOUBLEFREE-079` | CWE-415 | `Critical` | Duplicate raw pointer ownership reclamation (`Box::from_raw`, `Vec::from_raw_parts`, `CString::from_raw`, `libc::free`) |
| `WARD-TRANSMUTE-080` | CWE-704 | `Critical` | `mem::transmute` casting `&T` to `&mut T` (aliasing UB) or transmuting tainted input |
| `WARD-NULTERM-081` | CWE-170 | `High` | Non-NUL-terminated Rust `&str`/`String` passed via `.as_ptr() as *const c_char` without `CString` |
| `WARD-SIZEOFREF-082` | CWE-131 | `High` | `size_of::<&T>()`, `size_of::<*const T>()` or `size_of_val(&&x)` computing pointer width instead of pointee size |
| `WARD-OOBWRITE-083` | CWE-787 | `Critical` | Untrusted offset or length reaching unsafe write (`ptr::write*`, `ptr::copy*`, `slice::from_raw_parts_mut`, `get_unchecked_mut`, `set_len`, `libc::memcpy`) |
| `WARD-OOBREAD-084` | CWE-125 | `High` | Untrusted offset or length reaching unsafe read (`ptr::read*`, `slice::from_raw_parts`, `CStr::from_ptr`, `libc::strlen`) |
| `WARD-INTOVERFLOW-085` | CWE-190 | `High` | Unchecked `*` or `+` arithmetic on untrusted size flowing into `with_capacity`, `Layout::from_size_align` or `set_len` |
| `WARD-TRUNCATION-086` | CWE-681 | `High` | Lossy narrowing integer cast (`as u32`/`u16`/`u8`/`i32`) on untrusted size before allocation or unsafe memory op |
| `WARD-UNCHECKEDUTF8-087` | CWE-704 | `Critical` | `from_utf8_unchecked` or `String::from_utf8_unchecked` called on untrusted bytes |
| `WARD-ASSUMEINIT-088` | CWE-908 | `Critical` | `MaybeUninit::uninit().assume_init()` invoked without a dominating `.write()` initialization |
| `WARD-WEBHOOKSIG-089` | CWE-345 | `Critical` | Mutating inbound `/webhook` or `/hooks/` route lacks cryptographic HMAC or signature verification |
| `WARD-XFFSPOOF-090` | CWE-290 | `High` | Authorization or IP allowlist trusts spoofable `X-Forwarded-For` or `X-Real-IP` header |
| `WARD-CSRF-091` | CWE-352 | `High` | Cookie-authenticated mutating route lacks CSRF token or `Origin`/`Sec-Fetch-Site` check |
| `WARD-MASSASSIGN-092` | CWE-915 | `High` | Non-admin handler binds untrusted `Json`/`Form` privilege field (`role`, `is_admin`, `permissions`, `credits`) directly into persistence |
| `WARD-IDOR-093` | CWE-639 | `High` | Direct `UPDATE`/`DELETE ... WHERE id =` in non-admin `Path<...>` handler lacks tenant or owner scoping predicate |
| `WARD-HMACIGNORE-094` | CWE-347 | `Critical` | Cryptographic signature or HMAC verification return value (`verify_slice`, `verify_strict`, `verify_hmac`) discarded |
| `WARD-NONCEREUSE-095` | CWE-323 | `Critical` | AEAD `.encrypt()` reuses a constant/zeroed nonce or passes the same nonce variable twice |
| `WARD-ZEROIZE-096` | CWE-244 | `High` | Struct holding raw private or master key bytes lacks `#[derive(Zeroize, ZeroizeOnDrop)]` or `Zeroizing<...>` |
| `WARD-XMLINJ-097` | CWE-91 | `High` | Untrusted input interpolated into XML document via `format!()` without XML entity escaping |
| `WARD-XPATH-098` | CWE-643 | `High` | Untrusted input flowing into `sxd_xpath`, `libxml::xpath`, `xee_xpath` or `xrust::xpath` expressions |
| `WARD-SYMLINK-099` | CWE-59 | `High` | Filesystem write, delete or chmod follows untrusted path without `symlink_metadata`, `is_symlink` or `canonicalize` |
| `WARD-BACKTRACE-100` | CWE-215 | `Medium` | `Backtrace::capture()`, `force_capture()` or `.backtrace()` accessed inside HTTP handler |
| `WARD-UNBOUNDEDCHAN-101` | CWE-400 | `Medium` | Unbounded MPSC channel (`unbounded_channel`, `flume::unbounded`, `crossbeam_channel::unbounded`) created inside HTTP handler |
| `WARD-BUILDRSSECRET-102` | CWE-200 | `Critical` | `build.rs` enumerates `env::vars()`, reads secret env vars or accesses `~/.ssh` / `~/.aws` credential files |

</details>

<details>
<summary><strong>Cloud/K8s/gRPC/GraphQL, Tokio Concurrency, WASM & Deep Crypto Pack (WARD-103 to WARD-155)</strong></summary>

| Range | Coverage |
| :--- | :--- |
| `WARD-103` to `WARD-120` | Unauthenticated Tonic gRPC (`WARD-GRPCAUTH-103`), GraphQL missing depth limit & introspection, Cloud IMDS (`169.254.169.254`), K8s privileged pods, Docker `docker.sock`, S3 `PublicRead`, hardcoded AWS creds, OAuth missing state/PKCE, OIDC nonce bypass, SSRF redirects, untrusted HTTP proxy, OpenSSL `SslVerifyMode::NONE`, `SameSite::None` insecure cookies, HSTS `max-age=0`, unsafe CSP, unauthenticated debug/pprof endpoints and missing auth rate limiting (`WARD-RATELIMIT-120`) |
| `WARD-121` to `WARD-138` | Blocking `std::fs` in async handlers, unbounded `tokio::spawn` loops, non-cancel-safe `tokio::select!` (`read_line`/`write_all`), `RwLock` self-deadlock & across `.await`, weak `Ordering::Relaxed` locks, untrusted `tokio::time::sleep` DoS, `Regex::new` in loops, `vec![x; tainted]` DoS, `FxHashMap` hash flooding, `split_at` panic, unsigned underflow, swallowed `.ok()` verify errors, `Drop::drop` panics, `process::exit` in handlers, invalid `mem::zeroed` and unaligned pointer casts/slices |
| `WARD-139` to `WARD-155` | Weak RNG in signing, RSA-OAEP SHA-1, weak PBKDF2/Argon2 params, hardcoded KDF salt, JWT `HS*`+`RS*` algorithm confusion, custom `verify_server_cert` bypass, Wasmtime unbounded execution (missing fuel/epoch), WASI host root mount, MCP dynamic tool description poisoning, unvalidated MCP tool dispatch, RAG prompt injection, unbounded LLM `max_tokens`, autonomous destructive agent tools, `#[proc_macro]` compile-time exec, `http://` & escaping `Cargo.toml` deps and dynamic SQL `FROM`/`ORDER BY`/`JOIN` formatting |

</details>

<details>
<summary><strong>Protocol, Memory Soundness, Archive, AuthZ, PII & Release Profile Pack (WARD-156 to WARD-200)</strong></summary>

| Range | Coverage |
| :--- | :--- |
| `WARD-156` to `WARD-172` | Untrusted WebSocket connect (`tokio_tungstenite`), untrusted DNS lookup (`lookup_host`/`hickory_resolver`), raw HTTP CL+TE smuggling, CRLF response splitting, disabled `X-Frame-Options`/CSP `frame-ancestors *`, `post_message("*")`, GraphQL dynamic query format, audit log forging, ANSI terminal escape injection, unsanitized Markdown HTML (`pulldown_cmark`/`comrak`), untrusted `<svg>` markup, dynamic SQL `WHERE` & unescaped `LIKE '%{}%'`, manual JSON string formatting, `serde_yaml` bombs, backtracking ReDoS literals (`fancy_regex`/`pcre2`) and IPv4-only SSRF guards missing IPv6 (`::1`, `::ffff:`) |
| `WARD-173` to `WARD-184` | Tainted raw pointer `.offset()`/`.add()`, dangling stack pointer returns, aliasing `&mut *ptr` in same block, integer-to-enum `mem::transmute`, tainted `Vec::from_raw_parts`, `Box::into_raw` leaks in handlers, unbounded C copies (`libc::strcpy`/`strcat`/`sprintf`/`gets`), zero-sized global allocation UB, `ptr::read`/`ptr::replace` on uninit `MaybeUninit`, `mem::transmute` to `fn()` pointers, `Pin::get_unchecked_mut()` + `mem::swap` and `AtomicPtr::load(Ordering::Relaxed)` deref |
| `WARD-185` to `WARD-200` | Tar unpack without `entry_type()` symlink/hardlink rejection, zip `io::copy` without `.take()` size cap, C FFI path NUL-byte injection, world-readable private key file permissions, `memmap2::Mmap` on untrusted files, `serde_pickle` deserialization, Actix `show_files_listing()`, short crypto keys (< 16 bytes), stream cipher zero/static nonce (`ChaCha20`/`CTR`), weak curves/DH (`P-192`/`MODP-1024`), skipped TLS hostname verification, missing session ID regeneration on login, unverified JWT `decode_header` (`kid`) trust, `setuid(0)` / unchecked privilege drops, cleartext PII (`ssn`/`credit_card`/`iban`) in logs and `[profile.release]` with `debug-assertions = true` or `opt-level = 0` |

</details>

<details>
<summary><strong>SeaORM, Redis/MongoDB/Kafka, SSTI, AI/MCP & Deep FFI Expansion Pack (WARD-201 to WARD-241)</strong></summary>

| Range | Coverage |
| :--- | :--- |
| `WARD-201` to `WARD-208` | SeaORM dynamic `Statement::from_string` / `Expr::cust` SQLi, Rocket/Salvo/Poem/Warp route auth dominance, insecure proxy IP extractors (`InsecureClientIp`), unbounded web body limits, unbounded multipart upload loops and raw `CookieJar` session cookies missing `HttpOnly`/`Secure` |
| `WARD-209` to `WARD-218` | Redis Lua `Script::new` / dynamic `cmd` injection, MongoDB `$where` JS & BSON operator injection, Kafka plaintext/disabled-TLS and unauthenticated remote brokers, Cleartext AMQP/NATS/Redis URIs and unvalidated `sqlx`/ORM migrations |
| `WARD-219` to `WARD-228` | Tera/Handlebars/MiniJinja/TinyTemplate disabled auto-escaping, Handlebars triple-stache `{{{ }}}` & Askama `|safe` XSS, MCP stdio/URI/SSE `Origin` security, Rig unbounded `.multi_turn()` loops, unscoped RAG vector search (`qdrant`/`pinecone`/`lancedb`) and untrusted LLM SQL execution |
| `WARD-229` to `WARD-241` | `MaybeUninit` slice/array `assume_init` UB, `Pin::new_unchecked` stack move UB, `slice::from_raw_parts` null/unchecked FFI ptr UB, `CString::from_raw` foreign/borrowed ptr UB, lifetime-to-`'static` / raw-ptr-to-ref / widening `transmute_copy` UB, unsynchronized `unsafe impl Send/Sync` (`Rc`/`RefCell`/`*mut`), `build.rs` shell downloads, `Cargo.toml` `[patch]`/`[replace]` hijacks, hardcoded AI SDK API key literals and multithreaded `std::env::set_var` UB |

</details>

<details>
<summary><strong>Financial/Web3 Crypto, Wasm/eBPF/Embedded, Cloud-Native, Deep Atomics & 2026 AI Agents (WARD-242 to WARD-281)</strong></summary>

| Range | Coverage |
| :--- | :--- |
| `WARD-242` to `WARD-251` | Floating-point (`f32`/`f64`) monetary arithmetic, non-CSPRNG key/nonce generation, missing `Zeroize`/`ZeroizeOnDrop` on key structs, JWT missing `aud`/`iss` validation, weak Argon2/scrypt/PBKDF2 parameters, `rustls` insecure ALPN or minimum TLS protocol, predictable/reused ECDSA/Schnorr nonces, RSA PKCS#1 v1.5 Bleichenbacher/Marvin padding (`RUSTSEC-2023-0071`), unchecked financial overflow and plaintext private key file writes without `0o600` |
| `WARD-252` to `WARD-259` | Wasmtime/Wasmer missing fuel or epoch interruption, WASI root/sensitive host directory preopen escape, unbounded WASM linear memory without `ResourceLimiter`, unsafe MMIO volatile unbounded offsets, untrusted input in `asm!`/`global_asm!`, concurrent `extern static mut` aliasing UB, unchecked eBPF map lookup pointer deref and `no_std` interrupt handler panics |
| `WARD-260` to `WARD-269` | `async-graphql` missing `.limit_depth()`/`.limit_complexity()`, unguarded GraphiQL/Playground introspection in production, Tonic missing or excessive `.max_decoding_message_size(...)`, unauthenticated `tonic_reflection`, Kubernetes RBAC wildcard/`cluster-admin` privileges, Kubernetes `host_path`/`host_network`/`host_pid` pods, excessive AWS S3 presigned URL expiry (> 24h), AWS SDK cleartext/TLS-disabled endpoints, unbounded SQLx connection pools and unbounded regex/glob inputs |
| `WARD-270` to `WARD-277` | `Ordering::Relaxed` atomic lock synchronization bugs, `ManuallyDrop` double-drop or handler leaks, `Box::from_raw`/`Arc::from_raw` on borrowed pointers, untrusted `str::from_utf8_unchecked`, tainted `NonZero::new_unchecked` / `unreachable_unchecked`, overlapping `ptr::copy_nonoverlapping` UB, `mem::forget` mutex guard deadlocks and `RefCell` borrows held across `.await` |
| `WARD-278` to `WARD-281` | AI agent tool arbitrary script/code execution (`rhai`, `mlua`, `boa`, `deno_core`, `wasmtime`), vector DB metadata filter injection (`qdrant`, `lancedb`, `milvus`, `pinecone`, `pgvector`), unvalidated HTTPS ML model weight downloads missing SHA-256/BLAKE3 verification and cross-tenant shared global AI agent conversation memory leaks |

</details>

<details>
<summary><strong>AI Agent, MCP JSON-RPC & .mcp.json Supply Chain + Systems, Crypto, FFI & Cloud Pack (WARD-282 to WARD-320)</strong></summary>

| Range | Coverage |
| :--- | :--- |
| `WARD-282` to `WARD-288` | Unsanitized MCP JSON-RPC `tools/call` arguments flowing into `Command::new` (`tokio::process::Command`), `std::fs` path traversal, `reqwest` SSRF or dynamic SQL sinks, hardcoded AI and agent platform keys (`sk-ant-`, `sk-proj-`, `sk-or-v1-`, `xai-`, `vck_`, `gsk_`, `fw_`, `klr_`), dynamic prompt template format-string injection and unbounded stdio or SSE JSON-RPC frame deserialization |
| `WARD-289` to `WARD-297` | Built-in `.mcp.json` and `claude_desktop_config.json` static verifier (`--mcp-config`) catching unpinned `npx -y`, `uvx` and `bunx` remote packages, plaintext `env` and `headers` credentials, shell-wrapped `sh -c` and `cmd /c` commands, invisible Unicode Tag (`U+E0000..U+E007F`) and bidi prompt smuggling, non-TLS remote `http://` and `ws://` MCP URLs, broad host credential directory exposure, unapproved MCP `sampling/createMessage` prompts, MCP `Authorization` token passthrough and child tool subprocesses missing `.env_clear()` |
| `WARD-298` to `WARD-308` | Disabled TLS, QUIC and SMTP verification (`ureq`, `lettre`, `quinn`, `isahc`), unverified base64 or unchecked JWT payload claims, fast unsalted password digests (`MD5`, `SHA-1`, `SHA-256`, `BLAKE3`), non-atomic `env::temp_dir().join(...)` TOCTOU writes, unbounded `read_to_end` and `BodyExt::collect` stream OOM DoS, narrowing `u64 as usize` and `as u32` length casts before allocation, `CStr::from_ptr` and `slice::from_raw_parts_mut` null or alignment UB, CORS `mirror_request` with credentials and `bincode`/XML/YAML deserialization bombs |
| `WARD-309` to `WARD-320` | HKDF `info` domain-separation collisions, TLS 1.3 0-RTT early-data replay, unbounded `spawn_blocking` handler loops, silent security audit channel drops, AWS STS `assume_role` missing `ExternalId`, direct AWS IMDSv1 fetches, Kubernetes container CLI secret args, cleartext remote Tonic gRPC endpoints, HTTP/2 unbounded concurrent streams, `X-Forwarded-Host` URL poisoning, untrusted integer-to-pointer casts (`with_exposed_provenance`) and C `libc::malloc` freed via Rust `Box::from_raw` or `Vec::from_raw_parts` |

</details>

Run `cargo ward --stats` for domain coverage, `cargo ward --list-rules` for all 320 rules or `cargo ward --explain CWE-89` for full rule documentation, safe Rust idioms and proof-guard hints.

---

## 40-Repository Ecosystem Benchmark

`cargo-ward` verifies **8.10 million lines of production Rust** across 40 flagship open-source repositories with **320 CWE rules** and **field-sensitive interprocedural lattice analysis** in **9.52 seconds** (`850k+ LoC/s` aggregate, up to **1.54M LoC/s** on Tokio), emitting **35,436 mathematical safety proofs** with **zero false positives** across `alacritty`, `axum`, `clap`, `helix`, `hyper`, `ripgrep`, `serde`, `tar-rs`, `tower-http` and Klarion's own production monorepo:

| Repository | Prod LoC | Files | Functions | Proved Safe | Findings | Engine Time | Throughput |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `tokio` | 126,538 | 459 | 4,343 | 295 | 18 | 82 ms | 1,543,146 LoC/s |
| `tracing` | 53,473 | 103 | 1,737 | 52 | 1 | 42 ms | 1,273,166 LoC/s |
| `sea-orm` | 127,877 | 453 | 3,625 | 447 | 15 | 102 ms | 1,253,696 LoC/s |
| `diesel` | 144,615 | 449 | 3,256 | 337 | 6 | 116 ms | 1,246,681 LoC/s |
| `axum` | 37,330 | 116 | 960 | 31 | 0 | 31 ms | 1,204,193 LoC/s |
| `rocket` | 64,165 | 254 | 2,142 | 125 | 3 | 54 ms | 1,188,240 LoC/s |
| `tower-http` | 29,127 | 112 | 955 | 18 | 0 | 25 ms | 1,165,080 LoC/s |
| `tonic` | 153,193 | 370 | 3,907 | 249 | 11 | 132 ms | 1,160,553 LoC/s |
| `vector` | 413,733 | 1,282 | 10,774 | 1,420 | 25 | 364 ms | 1,136,629 LoC/s |
| `alloy` | 139,203 | 400 | 6,040 | 133 | 2 | 126 ms | 1,104,785 LoC/s |
| `poem` | 55,700 | 294 | 2,276 | 116 | 7 | 52 ms | 1,071,153 LoC/s |
| `actix-web` | 83,206 | 219 | 2,267 | 104 | 1 | 78 ms | 1,066,743 LoC/s |
| `burn` | 398,164 | 1,331 | 12,856 | 843 | 22 | 381 ms | 1,045,049 LoC/s |
| `tantivy` | 173,833 | 461 | 5,371 | 498 | 6 | 171 ms | 1,016,567 LoC/s |
| `wasmtime` | 626,591 | 1,632 | 24,566 | 2,311 | 256 | 637 ms | 983,659 LoC/s |
| `qdrant` | 517,552 | 1,902 | 17,409 | 3,684 | 56 | 527 ms | 982,072 LoC/s |
| `surrealdb` | 1,217,651 | 2,249 | 30,970 | 3,598 | 56 | 1,341 ms | 908,017 LoC/s |
| `ruff` | 795,372 | 1,884 | 22,100 | 1,878 | 6 | 905 ms | 878,864 LoC/s |
| `deno` | 561,722 | 836 | 15,160 | 5,957 | 150 | 656 ms | 856,283 LoC/s |
| `ripgrep` | 50,430 | 82 | 2,210 | 134 | 0 | 61 ms | 826,721 LoC/s |
| **All 40 Repos** | **8,096,340** | **20,712** | **247,219** | **35,436** | **763** | **9,524 ms** | **850,098 LoC/s** |

See the full 40-repository table, real-world findings highlights, 55 RustSec/CVE regressions and 500+ scenario safe vs unsafe test corpus results in **[BENCHMARKS.md](BENCHMARKS.md)** or reproduce locally via `./scripts/bench_ecosystem.sh`.

---

## Smart Rule Registry (`ward.toml` & Custom Rulepacks)

All built-in rulepacks live in [`rules/`](rules/) (`sinks.json`, `methods.json`, `crypto_and_configs.json`, `secrets.json`, `sanitizers.json`) and are compiled directly into the binary with zero runtime disk I/O. Teams can extend `cargo-ward` without recompiling:

1. **Workspace Config (`ward.toml`):** Run `cargo ward --init-config` to configure `exclude_paths`, `ignore_rules`, `extra_rulepacks`, `custom_auth_extractors`, `custom_auth_functions` and `custom_sanitizers`.
2. **Custom JSON Rulepacks (`--rules`):** Pass `--rules ./security/company-rules.json` (or a directory of `.json` files) to register internal sinks, secret prefixes and sanitizers.
3. **Inline Code-Review Suppressions:** Annotate intentional exceptions with `// ward:allow WARD-XXX-NNN -- reason` on the same or preceding line.

---

## Dogfood Benchmark

Measured on Klarion's own production Rust monorepo (`klarion-guard/saas/crates`) on Apple Silicon with `cargo-ward` (320 active CWE rules):

| Metric | Result | Notes |
| :--- | :--- | :--- |
| **Workspace analyzed** | `40 files · 988 functions` | `127` HTTP routes, `646` security-relevant sinks |
| **End-to-end runtime** | `162 ms` | Multi-core native binary, `0` network calls, no nightly `rustc` |
| **Real finding caught (v0.1)** | `1` timing side channel | Non-constant-time token check in `MemoryStore::resolve_api_token` (fixed with `subtle::ConstantTimeEq`) |
| **Verified invariants** | `484 proved safe` | `86` auth-dominated routes (including `/mcp` and Stripe webhook), `0` false positives across 320 rules |
| **Runtime policy export** | `127 routes` | Auto-exported via `--emit-klarion-policy` in Observe mode |

Read the full technical writeup at **[klarion.sh/blog/introducing-cargo-ward-static-security-verifier-for-rust](https://klarion.sh/blog/introducing-cargo-ward-static-security-verifier-for-rust)**.

---

## GitHub Actions

Drop `cargo-ward` into any Rust repository with native GitHub Security tab integration:

```yaml
- uses: klarionsh/cargo-ward@v0.8.3 # x-release-please-version
  with:
    path: '.'
    fail-on: 'high'
    sarif: 'ward.sarif'

- uses: github/codeql-action/upload-sarif@v3
  if: always()
  with:
    sarif_file: 'ward.sarif'
```

---

## Static Proofs + Runtime Defense

<p align="left">
  <a href="https://klarion.sh">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/klarionsh/.github/main/assets/klarion-banner-dark.svg" />
      <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/klarionsh/.github/main/assets/klarion-banner-light.svg" />
      <img src="https://raw.githubusercontent.com/klarionsh/.github/main/assets/klarion-banner-dark.svg" alt="Klarion Guard" width="82%" />
    </picture>
  </a>
</p>

Static verification closes structural vulnerabilities in your own code before merge, but static analysis cannot stop runtime attacks once your service is live: autonomous AI pentest agents probing OpenAPI schemas, credential stuffing over residential proxies, stealth browser automation, header prompt injection or zero-days in third-party dependencies.

Export every statically discovered Axum or Actix route into a fail-open **Observe-mode** [Klarion Guard](https://klarion.sh) policy in one command:

```bash
cargo ward --emit-klarion-policy klarion-policy.json
```

| Resource | Link |
| :--- | :--- |
| **Live Runtime Sandbox** | Test Klarion Guard's sub-6 microsecond engine with zero signup: [klarion.sh/sandbox](https://klarion.sh/sandbox) |
| **Documentation & SDKs** | Drop-in Axum middleware (`cargo add klarion-axum`), 4 global regions or air-gapped VPC: [klarion.sh/docs](https://klarion.sh/docs#cargo-ward) |
| **Klarion Open Source** | All public clients, proxy sidecars and wire protocol specs: [github.com/klarionsh](https://github.com/klarionsh) |

*(Pass `--quiet` or set `WARD_NO_HINT=1` in CI to suppress the runtime-boundary footer.)*

---

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE). Security disclosures: [security@klarion.sh](mailto:security@klarion.sh).
