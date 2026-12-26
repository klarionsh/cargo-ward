//! Differential git scanning (`--diff`), baseline snapshotting (`--baseline` / `--write-baseline`),
//! and CI output renderers (`--format github` / `--format markdown`).

use crate::ir::Severity;
use crate::prover::{Finding, VerificationReport};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BaselineFile {
    pub schema: String,
    pub tool: String,
    pub version: String,
    pub fingerprints: Vec<String>,
}

/// Deterministic, line-shift-resilient finding fingerprint:
/// `SHA-256(code | rel_path | function | normalized_detail)`.
pub fn finding_fingerprint(f: &Finding, root: &Path) -> String {
    let rel = f
        .span
        .file
        .strip_prefix(root)
        .unwrap_or(&f.span.file)
        .display()
        .to_string()
        .replace('\\', "/");
    let mut h = Sha256::new();
    h.update(f.code.as_bytes());
    h.update(b"|");
    h.update(rel.as_bytes());
    h.update(b"|");
    h.update(f.function.as_bytes());
    h.update(b"|");
    h.update(f.detail.as_bytes());
    hex::encode(h.finalize())[..24].to_string()
}

pub fn build_baseline(report: &VerificationReport, root: &Path) -> BaselineFile {
    let mut fps: Vec<String> = report
        .findings
        .iter()
        .map(|f| finding_fingerprint(f, root))
        .collect();
    fps.sort();
    fps.dedup();
    BaselineFile {
        schema: "klarion.ward.baseline.v1".into(),
        tool: "cargo-ward".into(),
        version: env!("CARGO_PKG_VERSION").into(),
        fingerprints: fps,
    }
}

pub fn apply_baseline(report: &mut VerificationReport, baseline: &BaselineFile, root: &Path) -> usize {
    let set: HashSet<&str> = baseline.fingerprints.iter().map(String::as_str).collect();
    let before = report.findings.len();
    report
        .findings
        .retain(|f| !set.contains(finding_fingerprint(f, root).as_str()));
    let filtered = before - report.findings.len();
    report.suppressed_count += filtered;
    filtered
}

/// Resolves changed file paths relative to `root` against a git ref (e.g. `origin/main` or `HEAD`).
/// Combines committed diff (`git diff --name-only <ref>`) and untracked files (`git ls-files --others`).
pub fn git_changed_files(root: &Path, git_ref: &str) -> Result<HashSet<PathBuf>, String> {
    if git_ref.starts_with('-') {
        return Err(format!("invalid git ref `{git_ref}` (cannot start with `-`)"));
    }
    let mut changed = HashSet::new();

    // Find git repo top-level so paths resolve properly even when scanning a subdirectory
    let top_out = Command::new("git")
        .current_dir(root)
        .args(["rev-parse", "--show-toplevel"])
        .output()
        .map_err(|e| format!("failed to invoke `git`: {e}"))?;
    if !top_out.status.success() {
        return Err(format!(
            "`--diff {}` requires a git repository ({})",
            git_ref,
            String::from_utf8_lossy(&top_out.stderr).trim()
        ));
    }
    let repo_root = PathBuf::from(String::from_utf8_lossy(&top_out.stdout).trim());

    // Diff against `<git_ref>` (includes staged + unstaged working tree changes against the ref)
    let diff_out = Command::new("git")
        .current_dir(&repo_root)
        .args(["diff", "--name-only", "--diff-filter=ACMRTUXB", git_ref, "--"])
        .output()
        .map_err(|e| format!("git diff failed: {e}"))?;
    if !diff_out.status.success() {
        return Err(format!(
            "git diff against `{git_ref}` failed: {}",
            String::from_utf8_lossy(&diff_out.stderr).trim()
        ));
    }
    for line in String::from_utf8_lossy(&diff_out.stdout).lines() {
        let t = line.trim();
        if !t.is_empty() {
            let abs = repo_root.join(t);
            changed.insert(abs.canonicalize().unwrap_or(abs));
        }
    }

    // Include untracked `.rs` and `Cargo.toml` files
    if let Ok(untracked) = Command::new("git")
        .current_dir(&repo_root)
        .args(["ls-files", "--others", "--exclude-standard"])
        .output()
    {
        if untracked.status.success() {
            for line in String::from_utf8_lossy(&untracked.stdout).lines() {
                let t = line.trim();
                if !t.is_empty() {
                    let abs = repo_root.join(t);
                    changed.insert(abs.canonicalize().unwrap_or(abs));
                }
            }
        }
    }

    Ok(changed)
}

pub fn filter_report_to_files(report: &mut VerificationReport, allowed_files: &HashSet<PathBuf>) -> usize {
    let before = report.findings.len();
    report.findings.retain(|f| {
        let canon = f
            .span
            .file
            .canonicalize()
            .unwrap_or_else(|_| f.span.file.clone());
        allowed_files.contains(&canon) || allowed_files.contains(&f.span.file)
    });
    before - report.findings.len()
}

/// Formats findings as GitHub Actions workflow annotation commands (`::error` / `::warning`).
pub fn render_github_annotations(report: &VerificationReport, root: &Path) -> String {
    let mut out = String::new();
    for f in &report.findings {
        let level = match f.severity {
            Severity::Critical | Severity::High => "error",
            Severity::Medium => "warning",
        };
        let rel = f
            .span
            .file
            .strip_prefix(root)
            .unwrap_or(&f.span.file)
            .display()
            .to_string()
            .replace('\\', "/");
        let msg = format!(
            "{} | Witness: {} | Fix: {}",
            f.detail, f.witness, f.remediation
        )
        .replace('%', "%25")
        .replace('\r', "%0D")
        .replace('\n', "%0A");
        out.push_str(&format!(
            "::{level} file={rel},line={},col={},title={} ({})::{msg}\n",
            f.span.line, f.span.col, f.code, f.cwe
        ));
    }
    out
}

/// Formats verification report as a PR-ready Markdown summary table.
pub fn render_markdown_report(report: &VerificationReport, root: &Path) -> String {
    let (crit, high, med) = report.counts_by_severity();
    let routes_safe = report
        .route_audits
        .iter()
        .filter(|r| r.status == "PROVED_SAFE")
        .count();
    let mut out = String::new();
    out.push_str(&format!("## cargo-ward v{} Verification Report\n\n", report.version));
    if report.findings.is_empty() {
        out.push_str(&format!(
            "**VERIFIED CLEAN:** `0` unsafe paths, `{}` proved-safe invariants (`{}` auth-dominated routes) across `{}` files (`{}` functions, `{}` sinks) in `{}ms`.\n",
            report.proofs.len(),
            routes_safe,
            report.files_parsed,
            report.functions_analyzed,
            report.sinks_checked,
            report.elapsed_ms
        ));
        return out;
    }

    out.push_str(&format!(
        "**{} proved unsafe** (`{}` critical, `{}` high, `{}` medium) · `{}` proved safe · `{}` files (`{}` functions) in `{}ms`\n\n",
        report.findings.len(),
        crit,
        high,
        med,
        report.proofs.len(),
        report.files_parsed,
        report.functions_analyzed,
        report.elapsed_ms
    ));
    out.push_str("| Severity | Rule | CWE | Location | Finding | Remediation |\n");
    out.push_str("| :--- | :--- | :--- | :--- | :--- | :--- |\n");
    for f in &report.findings {
        let loc = f.span.display_rel(root).replace('|', "\\|");
        let title = f.title.replace('|', "\\|");
        let fix = f.remediation.replace('|', "\\|");
        out.push_str(&format!(
            "| `{}` | `{}` | `{}` | `{}` | {} | {} |\n",
            f.severity.as_str(),
            f.code,
            f.cwe,
            loc,
            title,
            fix
        ));
    }
    out
}
