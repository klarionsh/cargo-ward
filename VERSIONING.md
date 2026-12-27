# Versioning & Release Policy

`cargo-ward` follows strict **Semantic Versioning (`MAJOR.MINOR.PATCH`)**. Because `0.8.x` is already published on crates.io, future releases advance conservatively by **patch** (`0.8.1 -> 0.8.2 -> 0.8.3`) for fixes, false-positive improvements, rule refinements and CI updates, reserving **minor** bumps (`0.9.0`) for major new engine milestones and `1.0.0` for the stable CLI/IR/JSON contract.

## Conventional Commit -> Version Mapping

| Prefix | Example | Pre-1.0 Bump (`0.8.1 -> ...`) | When to Use |
| :--- | :--- | :--- | :--- |
| `fix:` | `fix(prover): avoid FP on extern C-unwind` | **Patch** (`0.8.2`) | Bug fixes, FP fixes, rule matcher additions, CI fixes |
| `perf:` | `perf(frontend): speed up const path scan` | **Patch** (`0.8.2`) | Engine performance improvements |
| `feat:` | `feat(cli): add workspace SARIF merge` | **Minor** (`0.9.0`) | Major new CLI/engine capability or large rulepack milestone |
| `feat!:` / `BREAKING CHANGE:` | `feat!: change JSON report schema` | **Minor** (`0.9.0`, stays pre-1.0) | Breaking CLI/JSON change before `1.0.0` |
| `docs:` / `chore:` / `ci:` / `refactor:` | `docs: refresh Tokio benchmark numbers` | **No bump** (included in next release) | Docs, tests, internal maintenance |

## Automated Release Flow (`release-please` + Binary Builds)

1. Merge Conventional Commits into `main`.
2. `.github/workflows/release-please.yml` opens and updates a Release PR (`chore(main): release 0.8.2`) updating `Cargo.toml`, `CHANGELOG.md`, `README.md` action pin and `.release-please-manifest.json`.
3. Merging that Release PR automatically creates tag `v0.8.2`, publishes the GitHub Release and invokes `.github/workflows/release.yml` to build and attach prebuilt Linux, macOS (arm64/x64) and Windows archives + `SHA256SUMS.txt`.

> **Org setting required once:** In GitHub Org Settings (`https://github.com/organizations/klarionsh/settings/actions`), enable **Allow GitHub Actions to create and approve pull requests** (or configure a `RELEASE_PLEASE_TOKEN` repo secret).

## Manual Release Helper

```bash
./scripts/bump-version.sh patch   # 0.8.1 -> 0.8.2
./scripts/bump-version.sh minor   # 0.8.1 -> 0.9.0
./scripts/bump-version.sh auto    # infer patch vs minor from commits since last tag
./scripts/bump-version.sh 0.8.5   # set explicit version
```
