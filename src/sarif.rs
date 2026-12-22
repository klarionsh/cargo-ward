//! SARIF 2.1.0 serializer compatible with GitHub Code Scanning (`github/codeql-action/upload-sarif`).

use crate::ir::Severity;
use crate::prover::VerificationReport;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;

pub fn to_sarif(report: &VerificationReport, root: &Path) -> Value {
    let mut rules_map: BTreeMap<String, Value> = BTreeMap::new();
    let mut results = Vec::with_capacity(report.findings.len());

    for f in &report.findings {
        rules_map.entry(f.code.clone()).or_insert_with(|| {
            json!({
                "id": f.code,
                "shortDescription": { "text": f.title },
                "help": { "text": f.remediation },
                "properties": {
                    "cwe": f.cwe,
                    "security-severity": match f.severity {
                        Severity::Critical => "9.1",
                        Severity::High => "7.5",
                        Severity::Medium => "5.3",
                    }
                }
            })
        });

        let rel_uri = f
            .span
            .file
            .strip_prefix(root)
            .unwrap_or(&f.span.file)
            .display()
            .to_string()
            .replace('\\', "/");

        let level = match f.severity {
            Severity::Critical | Severity::High => "error",
            Severity::Medium => "warning",
        };

        results.push(json!({
            "ruleId": f.code,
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
                }
            }]
        }));
    }

    let rules: Vec<Value> = rules_map.into_values().collect();
    json!({
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "cargo-ward",
                    "version": report.version,
                    "informationUri": "https://github.com/Klarion-Technologies-INC/cargo-ward",
                    "rules": rules
                }
            },
            "results": results
        }]
    })
}
