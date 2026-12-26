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
  <a href="#properties-verified">102 CWE Rules (1,615 Matchers)</a> ·
  <a href="#smart-rule-registry-wardtoml--custom-rulepacks">Smart Registry</a> ·
  <a href="#dogfood-benchmark">Benchmark</a> ·
  <a href="#github-actions">GitHub Action</a> ·
  <a href="https://klarion.sh/blog/introducing-cargo-ward-static-security-verifier-for-rust">Release Notes</a> ·
  <a href="https://klarion.sh/sandbox">Live Runtime Sandbox</a>
</p>

---

`rustc` proves memory safety and type safety, not security trust boundaries. Dynamic SQL queries, `PathBuf::join` absolute-path overwrites, SSRF sinks, missing route authentication, non-constant-time secret comparisons, permissive CORS, unbounded `bincode` deserialization and UTF-8 slice panics on untrusted input all compile cleanly.

**`cargo-ward`** parses Rust workspaces directly via `syn`, constructs per-function control-flow graphs and Lengauer-Tarjan dominator trees, computes interprocedural call-graph summaries, solves path-sensitive monotone dataflow equations to fixed point and reports proved unsafe witness paths alongside proved safe invariants in milliseconds.

- **Zero build & zero execution:** parses Rust source files directly without `cargo build` or nightly toolchains
- **100% offline & deterministic:** zero network calls, zero LLM tokens, identical proof output on every run
- **Interprocedural taint tracking:** traces `handler -> helper -> sink` across crates and modules
- **Audit-ready CI output:** native GitHub Code Scanning SARIF 2.1.0, reusable GitHub Action and Ed25519 Merkle proof certificates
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
# Verify the current Cargo workspace
cargo ward

# List all 102 built-in CWE rules and 1,615 concrete crate/secret matchers
cargo ward --list-rules

# Explain any rule code or CWE with registered crate sinks and remediation
cargo ward --explain WARD-SQLI-001

# Scaffold a workspace ward.toml (custom sanitizers, auth helpers, rulepacks, excludes)
cargo ward --init-config

# Load additional custom JSON rulepacks without recompiling
cargo ward --rules ./security/company-rules.json

# Verify a specific directory and display proved-safe invariants
cargo ward ./crates --show-proofs

# Export GitHub SARIF 2.1.0 for CI code scanning (suppressing an optional rule)
cargo ward --sarif ward.sarif --fail-on high --ignore-rule WARD-PANIC-007

# Issue and verify an Ed25519 Merkle proof certificate
cargo ward --cert ward.cert.json
cargo ward --verify-cert ward.cert.json

# Generate a ready-to-import Observe-mode Klarion Guard policy for discovered HTTP routes
cargo ward --emit-klarion-policy klarion-policy.json
```

## Example Output

```text
PROVED UNSAFE [WARD-SQLI-001 / CWE-89] SQL injection via untrusted dynamic query
  --> src/handlers/users.rs:42:13 (in search_handler)
   1 | source  HTTP extractor `Query<SearchParams>` (src/handlers/users.rs:38:22)
   2 | call    passes tainted `p` as param `email` into `run_raw_lookup()` (src/handlers/users.rs:42:13)
   3 | sink    interprocedural sink `sqlx::raw_sql` inside `run_raw_lookup` (src/db/users.rs:19:17)
  witness: p = "' OR 1=1 --" reaches dynamic SQL sink `sqlx::raw_sql` without parameterized `.bind()`
  fix:     Use compile-time checked or parameterized queries (`sqlx::query("SELECT ... WHERE id = $1").bind(val)`), never `format!()` into SQL.

Checked 42 Rust files (814 functions, 119 routes, 300 sinks) in 252ms · 0 network calls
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

1. **Interprocedural Call-Graph Summary Fixpoint:** computes cross-function parameter-to-sink summaries (`param_i -> sink`) alongside sanitizer, auth and CSRF helper summaries across the workspace.
2. **CFG & Lengauer-Tarjan Dominator Analysis:** builds a directed control-flow graph per function with branch-sensitive guard refinement edges (`if !is_safe(&p) { return Err(...); }` refines `p` on the continuation edge, and Axum `.route_layer(...)` / `.nest(...)` trees propagate middleware auth dominance).
3. **Kildall Worklist Fixed-Point Solver:** propagates a may-analysis taint lattice (`union` at joins) and a must-analysis auth/CSRF dominance lattice (`intersection` at joins) until convergence.

### Properties Verified (102 CWE Rules · 1,615 Concrete Crate & Secret Matchers)

`cargo-ward` ships with **102 built-in CWE security rules** compiled from modular JSON rulepacks under [`rules/`](rules/) into O(1) indexed lookup tables covering **820 Rust ecosystem crate sinks & weak crypto primitives**, **508 live provider secret & DB-URI patterns** (with Shannon entropy filtering), **131 built-in sanitizers/auth guards** and **156 structural/CFG/FFI/async/AI/supply-chain matchers** across 10 domains:

<details open>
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

<details open>
<summary><strong>Deep Rust Unsafe/FFI, Async Tokio DoS, Crypto, Supply Chain & AI/MCP Pack (WARD-023 to WARD-055)</strong></summary>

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
| `WARD-FFIPANIC-039` | CWE-248 | `Critical` | Uncaught `.unwrap()` / `.expect()` / `panic!()` inside `extern "C"` without `std::panic::catch_unwind` |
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

<details open>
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

Run `cargo ward --list-rules` to inspect all 102 rules and 1,615 matchers, or `cargo ward --explain WARD-SQLI-001` for full rule documentation.

---

## Smart Rule Registry (`ward.toml` & Custom Rulepacks)

All built-in rulepacks live in [`rules/`](rules/) (`sinks.json`, `methods.json`, `crypto_and_configs.json`, `secrets.json`, `sanitizers.json`) and are compiled directly into the binary with zero runtime disk I/O. Teams can extend `cargo-ward` without recompiling:

1. **Workspace Config (`ward.toml`):** Run `cargo ward --init-config` to configure `exclude_paths`, `ignore_rules`, `extra_rulepacks`, `custom_auth_extractors`, `custom_auth_functions` and `custom_sanitizers`.
2. **Custom JSON Rulepacks (`--rules`):** Pass `--rules ./security/company-rules.json` (or a directory of `.json` files) to register internal sinks, secret prefixes and sanitizers.
3. **Inline Code-Review Suppressions:** Annotate intentional exceptions with `// ward:allow WARD-XXX-NNN -- reason` on the same or preceding line.

---

## Dogfood Benchmark

Measured on Klarion's own production Rust monorepo (`klarion-guard/saas/crates`) on Apple Silicon with `cargo-ward v0.5.0`:

| Metric | Result | Notes |
| :--- | :--- | :--- |
| **Workspace analyzed** | `43 files · 880 functions` | `125` HTTP routes, `515` security-relevant sinks |
| **End-to-end runtime** | `218 ms` | Single native binary, `0` network calls, no nightly `rustc` |
| **Real finding caught (v0.1)** | `1` timing side channel | Non-constant-time token check in `MemoryStore::resolve_api_token` (fixed with `subtle::ConstantTimeEq`) |
| **Verified invariants** | `408 proved safe` | `87` auth-dominated routes (including `/mcp` and Stripe webhook), `0` false positives |
| **Runtime policy export** | `104+ routes` | Auto-exported via `--emit-klarion-policy` in Observe mode |

Read the full technical writeup at **[klarion.sh/blog/introducing-cargo-ward-static-security-verifier-for-rust](https://klarion.sh/blog/introducing-cargo-ward-static-security-verifier-for-rust)**.

---

## GitHub Actions

Drop `cargo-ward` into any Rust repository with native GitHub Security tab integration:

```yaml
- uses: klarionsh/cargo-ward@v0.1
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
