#!/usr/bin/env bash
# Reproducible multi-repository benchmark harness for cargo-ward.
# Clones (shallow) 40 major open-source Rust repositories into /tmp/cargo-ward-bench
# and prints a Markdown benchmark table of LoC, files, functions, sinks, proofs, findings and latency.
set -euo pipefail

BENCH_DIR="${1:-/tmp/cargo-ward-bench}"
WARD_BIN="${WARD_BIN:-cargo-ward}"

mkdir -p "$BENCH_DIR"

REPOS=(
  "tokio|https://github.com/tokio-rs/tokio.git"
  "axum|https://github.com/tokio-rs/axum.git"
  "hyper|https://github.com/hyperium/hyper.git"
  "reqwest|https://github.com/seanmonstar/reqwest.git"
  "actix-web|https://github.com/actix/actix-web.git"
  "sqlx|https://github.com/launchbadge/sqlx.git"
  "rustls|https://github.com/rustls/rustls.git"
  "ripgrep|https://github.com/BurntSushi/ripgrep.git"
  "serde|https://github.com/serde-rs/serde.git"
  "diesel|https://github.com/diesel-rs/diesel.git"
  "tower-http|https://github.com/tower-rs/tower-http.git"
  "rust-sdk|https://github.com/modelcontextprotocol/rust-sdk.git"
  "clap|https://github.com/clap-rs/clap.git"
  "tar-rs|https://github.com/alexcrichton/tar-rs.git"
  "zip2|https://github.com/zip-rs/zip2.git"
  "tonic|https://github.com/hyperium/tonic.git"
  "tracing|https://github.com/tokio-rs/tracing.git"
  "wasmtime|https://github.com/bytecodealliance/wasmtime.git"
  "uv|https://github.com/astral-sh/uv.git"
  "mdBook|https://github.com/rust-lang/mdBook.git"
  "sea-orm|https://github.com/SeaQL/sea-orm.git"
  "rocket|https://github.com/rwf2/Rocket.git"
  "salvo|https://github.com/salvo-rs/salvo.git"
  "poem|https://github.com/poem-web/poem.git"
  "qdrant|https://github.com/qdrant/qdrant.git"
  "meilisearch|https://github.com/meilisearch/meilisearch.git"
  "candle|https://github.com/huggingface/candle.git"
  "ruff|https://github.com/astral-sh/ruff.git"
  "deno|https://github.com/denoland/deno.git"
  "alloy|https://github.com/alloy-rs/alloy.git"
  "alacritty|https://github.com/alacritty/alacritty.git"
  "burn|https://github.com/tracel-ai/burn.git"
  "helix|https://github.com/helix-editor/helix.git"
  "nushell|https://github.com/nushell/nushell.git"
  "pingora|https://github.com/cloudflare/pingora.git"
  "starship|https://github.com/starship/starship.git"
  "surrealdb|https://github.com/surrealdb/surrealdb.git"
  "tantivy|https://github.com/quickwit-oss/tantivy.git"
  "vector|https://github.com/vectordotdev/vector.git"
  "zellij|https://github.com/zellij-org/zellij.git"
)

echo "Cloning missing repositories into $BENCH_DIR..."
for spec in "${REPOS[@]}"; do
  name="${spec%%|*}"
  url="${spec#*|}"
  if [ ! -d "$BENCH_DIR/$name" ]; then
    git clone --depth 1 --quiet "$url" "$BENCH_DIR/$name" &
  fi
done
wait

python3 - "$BENCH_DIR" "$WARD_BIN" <<'PY'
import json, os, pathlib, subprocess, sys

bench_dir = pathlib.Path(sys.argv[1])
ward_bin = sys.argv[2]
skip_dirs = {
    "target", ".git", "node_modules", ".venv", "dist", "build", "vendor",
    "tests", "test", "benches", "bench", "examples", "example", "fuzz",
    "test-utils", "test_utils", "test_util", "testing", "testbench", "fixtures", "testdata",
    "conformance", "filetests", "bench-api",
}

def count_loc(repo: pathlib.Path) -> int:
    loc = 0
    for root, dirs, files in os.walk(repo):
        dirs[:] = [
            d for d in dirs
            if d not in skip_dirs and not d.endswith((
                "-test", "-tests", "_test", "_tests", "-test-util", "_test_util",
                "-test-framework", "-benchmark", "_testing", "-testing",
            ))
        ]
        for fn in files:
            if (
                fn.endswith(".rs")
                and not fn.endswith(("_test.rs", "_tests.rs", "_fixture.rs", "_fixtures.rs", ".pb.rs"))
                and fn not in ("tests.rs", "test.rs", "test_helpers.rs", "test_utils.rs", "test_fixture.rs", "insta_snapshot.rs")
            ):
                p = os.path.join(root, fn)
                if os.path.getsize(p) <= 8 * 1024 * 1024:
                    with open(p, "rb") as fh:
                        loc += fh.read().count(b"\n")
    return loc

print("| Repository | Prod LoC | Files | Functions | Sinks | Proved Safe | Findings | Time (ms) | Throughput |")
print("| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")

tot_loc = tot_files = tot_fns = tot_sinks = tot_proofs = tot_find = tot_ms = 0
repo_dirs = sorted(p for p in bench_dir.iterdir() if p.is_dir())
for repo in repo_dirs:
    loc = count_loc(repo)
    res = subprocess.run([ward_bin, str(repo), "--format", "json"], capture_output=True, text=True)
    data = json.loads(res.stdout)
    f_cnt = data["files_parsed"]
    fn_cnt = data["functions_analyzed"]
    s_cnt = data["sinks_checked"]
    p_cnt = len(data.get("proofs", []))
    find_cnt = len(data.get("findings", []))
    ms = data["elapsed_ms"]
    lps = int(loc / max(ms / 1000.0, 0.001))
    tot_loc += loc
    tot_files += f_cnt
    tot_fns += fn_cnt
    tot_sinks += s_cnt
    tot_proofs += p_cnt
    tot_find += find_cnt
    tot_ms += ms
    print(f"| `{repo.name}` | {loc:,} | {f_cnt:,} | {fn_cnt:,} | {s_cnt:,} | {p_cnt:,} | {find_cnt} | {ms} ms | {lps:,} LoC/s |")

tot_lps = int(tot_loc / max(tot_ms / 1000.0, 0.001))
print(f"| **Total ({len(repo_dirs)} repos)** | **{tot_loc:,}** | **{tot_files:,}** | **{tot_fns:,}** | **{tot_sinks:,}** | **{tot_proofs:,}** | **{tot_find}** | **{tot_ms:,} ms** | **{tot_lps:,} LoC/s** |")
PY
