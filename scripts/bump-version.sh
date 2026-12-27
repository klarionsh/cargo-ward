#!/usr/bin/env bash
# Deterministic SemVer version bump helper for cargo-ward (`Cargo.toml`,
# `Cargo.lock`, `.release-please-manifest.json` and `README.md` action pin).
#
# Usage:
#   ./scripts/bump-version.sh patch
#   ./scripts/bump-version.sh minor
#   ./scripts/bump-version.sh major
#   ./scripts/bump-version.sh auto
#   ./scripts/bump-version.sh 0.8.2
set -euo pipefail

MODE="${1:-patch}"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

python3 - "$MODE" <<'PY'
import json, pathlib, re, subprocess, sys

mode = sys.argv[1]
cargo_toml = pathlib.Path("Cargo.toml")
txt = cargo_toml.read_text()
m = re.search(r'(^version\s*=\s*")(\d+)\.(\d+)\.(\d+)(")', txt, re.M)
if not m:
    sys.exit("Could not find package version in Cargo.toml")

maj, min_, pat = int(m.group(2)), int(m.group(3)), int(m.group(4))
cur = f"{maj}.{min_}.{pat}"

if mode == "auto":
    last_tag = subprocess.run(
        ["git", "describe", "--tags", "--abbrev=0", "--match", "v*"],
        capture_output=True, text=True
    ).stdout.strip()
    log_range = f"{last_tag}..HEAD" if last_tag else "HEAD~10..HEAD"
    subjects = subprocess.run(
        ["git", "log", log_range, "--pretty=%s"],
        capture_output=True, text=True
    ).stdout.splitlines()
    has_feat = any(re.match(r"^feat(\([^)]+\))?!?\s*:", s) for s in subjects)
    mode = "minor" if has_feat else "patch"
    print(f"Auto-detected bump from {log_range}: {mode}")

if mode == "patch":
    nxt = f"{maj}.{min_}.{pat + 1}"
elif mode == "minor":
    nxt = f"{maj}.{min_ + 1}.0"
elif mode == "major":
    nxt = f"{maj + 1}.0.0"
elif re.fullmatch(r"\d+\.\d+\.\d+", mode):
    nxt = mode
else:
    sys.exit(f"Invalid bump mode: {mode} (use patch|minor|major|auto|X.Y.Z)")

print(f"Bumping cargo-ward: {cur} -> {nxt}")

# 1. Cargo.toml
cargo_toml.write_text(txt[:m.start(2)] + nxt + txt[m.end(4):])

# 2. README.md GitHub Action version pin
readme_p = pathlib.Path("README.md")
if readme_p.exists():
    rtxt = readme_p.read_text()
    rtxt = re.sub(r"klarionsh/cargo-ward@v\d+\.\d+\.\d+", f"klarionsh/cargo-ward@v{nxt}", rtxt)
    readme_p.write_text(rtxt)

# 3. .release-please-manifest.json
man_p = pathlib.Path(".release-please-manifest.json")
man = json.loads(man_p.read_text()) if man_p.exists() else {}
man["."] = nxt
man_p.write_text(json.dumps(man, indent=2) + "\n")

print(f"Updated files to {nxt}. Refreshing Cargo.lock...")
PY

cargo check --quiet

NEXT_VER="$(python3 -c 'import json; print(json.load(open(".release-please-manifest.json"))["."])')"
echo ""
echo "Done! Next steps to release v${NEXT_VER}:"
echo "  cargo clippy --all-targets --locked -- -D warnings && cargo test --locked"
echo "  git add Cargo.toml Cargo.lock README.md .release-please-manifest.json CHANGELOG.md"
echo "  git commit -m \"chore(release): v${NEXT_VER}\""
echo "  git tag -a v${NEXT_VER} -m \"cargo-ward v${NEXT_VER}\""
echo "  git push origin main --tags"
echo "  cargo publish"
