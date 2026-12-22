# cargo-ward

Deterministic taint, dominator-tree auth and panic-safety verifier for Rust codebases. Built and maintained by [Klarion](https://klarion.sh).

`rustc` proves memory safety and type safety, not security trust boundaries. Dynamic SQL queries, `PathBuf::join` absolute-path overwrites, SSRF sinks, missing route authentication, non-constant-time secret comparisons, permissive CORS, unbounded `bincode` deserialization and UTF-8 slice panics on untrusted input all compile cleanly. `cargo-ward` parses Rust workspaces directly via `syn`, constructs per-function control-flow graphs and Lengauer-Tarjan dominator trees, computes interprocedural call-graph summaries, solves path-sensitive monotone dataflow equations to fixed point and reports proved unsafe witness paths alongside proved safe invariants in milliseconds.

- Zero code execution and zero `cargo build` required
- Zero network calls, zero telemetry, 100% offline
- Cross-function interprocedural taint tracing (`handler -> helper -> sink`)
- Native GitHub Code Scanning SARIF 2.1.0 output and reusable GitHub Action
- Optional Ed25519 verification certificates binding workspace file Merkle hashes

## Install

```bash
cargo install cargo-ward
```

## Usage

```bash
# Verify the current Cargo workspace
cargo ward

# Verify a specific directory and display proved-safe invariants
cargo ward ./crates --show-proofs

# Export GitHub SARIF 2.1.0 for CI code scanning
cargo ward --sarif ward.sarif --fail-on high

# Issue and verify an Ed25519 proof certificate
cargo ward --cert ward.cert.json
cargo ward --verify-cert ward.cert.json

# Generate a ready-to-import Observe-mode Klarion Guard runtime policy for all discovered HTTP routes
cargo ward --emit-klarion-policy klarion-policy.json
```

## GitHub Actions

```yaml
- uses: Klarion-Technologies-INC/cargo-ward@v0.1
  with:
    path: '.'
    fail-on: 'high'
    sarif: 'ward.sarif'
- uses: github/codeql-action/upload-sarif@v3
  if: always()
  with:
    sarif_file: 'ward.sarif'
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

Checked 42 Rust files (814 functions, 119 routes, 301 sinks) in 230ms · 0 network calls
```

## Verification Model

`cargo-ward` lowers Rust source files into a language-agnostic control-flow and dataflow IR and runs three deterministic passes:

1. **Interprocedural Call-Graph Summary Fixpoint:** Computes cross-function parameter-to-sink summaries (`param_i -> sink`) alongside sanitizer, auth and CSRF helper summaries across the workspace.
2. **CFG & Lengauer-Tarjan Dominator Analysis:** Builds a directed control-flow graph per function with branch-sensitive guard refinement edges (`if !is_safe(&p) { return Err(...); }` refines `p` on the continuation edge, and Axum `.route_layer(...)` / `.nest(...)` trees propagate middleware auth dominance).
3. **Kildall Worklist Fixed-Point Solver:** Propagates a may-analysis taint lattice (`union` at joins) and a must-analysis auth/CSRF dominance lattice (`intersection` at joins) until convergence.

### Properties Verified

| Code | CWE | Property |
| :--- | :--- | :--- |
| `WARD-SQLI-001` | CWE-89 | Untrusted dynamic SQL flowing into `sqlx::raw_sql`, `query`, `diesel::sql_query`, `execute_batch` or `simple_query` (intraprocedural and interprocedural) |
| `WARD-PATH-002` | CWE-22 | Untrusted paths reaching `PathBuf::join`/`push` (absolute-path overwrite) or `std::fs`/`tokio::fs` without dominating containment guard |
| `WARD-CMD-003` | CWE-78 | Untrusted input reaching `Command::new` or shell-mode (`sh -c` / `cmd /C`) process arguments |
| `WARD-SSRF-004` | CWE-918 | Untrusted URLs reaching `reqwest` or `TcpStream`/`UdpSocket::connect` without dominating public-IP egress validation |
| `WARD-REDIR-005` | CWE-601 | Untrusted redirect targets reaching `Redirect::to`/`permanent`/`temporary` without relative-path guard or fixed relative literal prefix |
| `WARD-CRYPTO-006` | CWE-208 | Short-circuit `==` / `!=` on cryptographic secret, HMAC, signature or token hash values instead of `subtle::ConstantTimeEq` |
| `WARD-PANIC-007` | CWE-248 | Untrusted handler input reaching raw slice indexing `&s[..n]` or `.unwrap()`/`.expect()` without dominating bounds check |
| `WARD-UNSAFE-008` | CWE-119 | Untrusted input reaching `unsafe` operations (`from_raw_parts`, `get_unchecked`, `transmute`, `set_len`, `copy_nonoverlapping`) without dominating bounds check |
| `WARD-AUTH-009` | CWE-862 | Mutating HTTP routes (`POST`/`PUT`/`PATCH`/`DELETE`) in Axum/Actix not dominated by an auth extractor, middleware layer or session check |
| `WARD-SECRET-010` | CWE-798 | Hardcoded live cloud, payment or VCS secret keys outside `#[cfg(test)]` |
| `WARD-CORS-011` | CWE-942 | `CorsLayer::permissive()` or wildcard origin (`Any`) combined with `allow_credentials(true)` |
| `WARD-DESER-012` | CWE-502 | Unbounded `bincode::deserialize` on untrusted request bytes without an explicit allocation limit |

## Static Proofs + Runtime Defense ([Klarion Guard](https://klarion.sh))

Static verification closes structural vulnerabilities in your own code before deploy, but static analysis cannot stop runtime attacks once your service is live: autonomous AI pentest agents probing OpenAPI schemas, credential stuffing over residential proxies, stealth browser automation, header prompt injection or zero-days in third-party dependencies.

When `cargo ward` verifies a Rust web service, you can export every discovered HTTP route into a ready-to-import, fail-open **Observe-mode** [Klarion Guard](https://klarion.sh) policy in one command:

```bash
cargo ward --emit-klarion-policy klarion-policy.json
```

- Test Klarion Guard's sub-5 microsecond runtime engine live with zero signup: **[klarion.sh/sandbox](https://klarion.sh/sandbox)**
- Drop-in Axum middleware, 4 global regions or 100% air-gapped offline VPC binary: **[klarion.sh/docs](https://klarion.sh/docs)**

*(Pass `--quiet` or set `WARD_NO_HINT=1` in CI to suppress the runtime-boundary footer.)*

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).
