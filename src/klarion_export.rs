//! Exports discovered Rust HTTP routes as a ready-to-import Klarion Guard runtime policy
//! (`mode: "observe"`, fail-open defaults, collision-safe route enrollment).

use crate::prover::VerificationReport;
use serde_json::{json, Value};
use std::collections::BTreeMap;

pub fn build_klarion_policy(report: &VerificationReport) -> Value {
    // Group discovered HTTP methods per canonical route path
    let mut by_path: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for r in &report.route_audits {
        if !r.path.starts_with('/') {
            continue;
        }
        let methods = by_path.entry(r.path.clone()).or_default();
        if !methods.contains(&r.method) {
            methods.push(r.method.clone());
        }
    }

    let routes: Vec<Value> = by_path
        .into_iter()
        .map(|(path, methods)| {
            let is_write = methods
                .iter()
                .any(|m| matches!(m.as_str(), "POST" | "PUT" | "PATCH" | "DELETE"));
            let is_auth = path.contains("auth")
                || path.contains("login")
                || path.contains("signin")
                || path.contains("password")
                || path.contains("token");
            json!({
                "path": path,
                "methods": methods,
                "strictMethods": true,
                "perSource": if is_auth { 10 } else if is_write { 20 } else { 60 },
                "perIdentity": if is_auth { 20 } else if is_write { 60 } else { 180 },
                "shared": if is_auth { 120 } else { 600 },
                "requireIdentity": false
            })
        })
        .collect();

    json!({
        "generatedBy": format!("cargo-ward v{}", report.version),
        "mode": "observe",
        "quarantineSeconds": 180,
        "antiAgent": {
            "honeypotLabyrinth": true,
            "killChainDetection": true,
            "shadowMirage": true,
            "exponentialBackoff": true,
            "blockScoreThreshold": 80
        },
        "routes": routes,
        "docs": "https://klarion.sh/docs",
        "sandbox": "https://klarion.sh/sandbox"
    })
}
