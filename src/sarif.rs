//! SARIF 2.1.0 serializer compatible with GitHub Code Scanning (`github/codeql-action/upload-sarif`).
//!
//! Includes full reporting descriptors (`helpUri`, `precision`, `security-severity`, `tags`,
//! Markdown `help`), deterministic line-shift-resilient `partialFingerprints`, `logicalLocations`
//! and source-to-sink `codeFlows` for rich PR code-scanning annotations.

use crate::baseline::finding_fingerprint;
use crate::ir::Severity;
use crate::prover::{
    cwe_help_uri, proof_guard_hints, rule_precision, security_severity_score, VerificationReport,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;

pub fn to_sarif(report: &VerificationReport, root: &Path) -> Value {
    let mut rules_map: BTreeMap<String, (usize, Value)> = BTreeMap::new();
    let mut rules_ordered: Vec<Value> = Vec::new();
    let mut results = Vec::with_capacity(report.findings.len());

    for f in &report.findings {
        let level = match f.severity {
            Severity::Critical | Severity::High => "error",
            Severity::Medium => "warning",
        };
        let sec_sev = security_severity_score(f.severity);
        let precision = rule_precision(f.rule);
        let help_uri = cwe_help_uri(&f.cwe);
        let cwe_tag = format!("external/cwe/{}", f.cwe.to_ascii_lowercase());
        let domain_tag: String = f
            .rule
            .domain()
            .to_ascii_lowercase()
            .replace(" & ", "-")
            .replace(' ', "-");

        let rule_index = if let Some((idx, _)) = rules_map.get(&f.code) {
            *idx
        } else {
            let idx = rules_ordered.len();
            let hints = proof_guard_hints(f.rule);
            let hints_md = hints
                .iter()
                .map(|h| format!("- {h}"))
                .collect::<Vec<_>>()
                .join("\n");
            let help_md = format!(
                "**{}** (`{}` / `{}`)\n\n**Remediation:** {}\n\n**Proof guard hints:**\n{}",
                f.title, f.code, f.cwe, f.remediation, hints_md
            );
            let rule_obj = json!({
                "id": f.code,
                "name": f.code,
                "shortDescription": { "text": f.title },
                "fullDescription": { "text": f.remediation },
                "helpUri": help_uri,
                "help": {
                    "text": f.remediation,
                    "markdown": help_md
                },
                "defaultConfiguration": {
                    "level": level
                },
                "properties": {
                    "cwe": f.cwe,
                    "precision": precision,
                    "problem.severity": level,
                    "security-severity": sec_sev,
                    "tags": [
                        "security",
                        "rust",
                        cwe_tag,
                        domain_tag
                    ]
                }
            });
            rules_ordered.push(rule_obj.clone());
            rules_map.insert(f.code.clone(), (idx, rule_obj));
            idx
        };

        let rel_uri = f
            .span
            .file
            .strip_prefix(root)
            .unwrap_or(&f.span.file)
            .display()
            .to_string()
            .replace('\\', "/");

        let fp = finding_fingerprint(f, root);
        let mut result_obj = json!({
            "ruleId": f.code,
            "ruleIndex": rule_index,
            "level": level,
            "message": {
                "text": format!("{} Witness: {}", f.detail, f.witness)
            },
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": { "uri": rel_uri },
                    "region": {
                        "startLine": f.span.line.max(1),
                        "startColumn": f.span.col.max(1)
                    }
                },
                "logicalLocations": [{
                    "fullyQualifiedName": f.function,
                    "kind": "function"
                }]
            }],
            "partialFingerprints": {
                "primaryLocationLineHash": fp,
                "wardFindingFingerprint/v1": fp
            }
        });

        if !f.trace.is_empty() {
            let flow_locs: Vec<Value> = f
                .trace
                .iter()
                .map(|step| {
                    let step_uri = step
                        .span
                        .file
                        .strip_prefix(root)
                        .unwrap_or(&step.span.file)
                        .display()
                        .to_string()
                        .replace('\\', "/");
                    json!({
                        "location": {
                            "physicalLocation": {
                                "artifactLocation": { "uri": step_uri },
                                "region": {
                                    "startLine": step.span.line.max(1),
                                    "startColumn": step.span.col.max(1)
                                }
                            },
                            "message": {
                                "text": format!("[{}] {}", step.kind, step.detail)
                            }
                        }
                    })
                })
                .collect();
            result_obj["codeFlows"] = json!([{
                "threadFlows": [{
                    "locations": flow_locs
                }]
            }]);
        }

        results.push(result_obj);
    }

    json!({
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "cargo-ward",
                    "version": report.version,
                    "semanticVersion": report.version,
                    "informationUri": "https://github.com/klarionsh/cargo-ward",
                    "rules": rules_ordered
                }
            },
            "results": results
        }]
    })
}
