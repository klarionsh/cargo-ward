pub mod baseline;
pub mod cert;
pub mod cfg;
pub mod config;
pub mod interproc;
pub mod ir;
pub mod klarion_export;
pub mod lattice;
pub mod mcp_config;
pub mod prover;
pub mod registry;
pub mod rust_frontend;
pub mod sarif;

use crate::config::WardConfig;
use crate::registry::RuleRegistry;
use std::path::Path;
use std::time::Instant;

/// End-to-end verification entrypoint using default built-in registry + `ward.toml` if present.
pub fn analyze_path(root: &Path, include_tests: bool) -> (ir::ProgramIr, prover::VerificationReport) {
    let config = WardConfig::load_from_root(root).unwrap_or_default();
    let reg = RuleRegistry::with_extensions(&config, &[])
        .unwrap_or_else(|_| RuleRegistry::builtin().clone());
    analyze_path_with(root, include_tests, &config, &reg)
}

/// End-to-end verification entrypoint with explicit config and extended `RuleRegistry`.
pub fn analyze_path_with(
    root: &Path,
    include_tests: bool,
    config: &WardConfig,
    registry: &RuleRegistry,
) -> (ir::ProgramIr, prover::VerificationReport) {
    let start = Instant::now();
    let program = rust_frontend::parse_workspace_with_opts(root, config, registry, include_tests);
    let mut report = prover::verify_program_with(&program, 0, include_tests, config, registry);
    report.elapsed_ms = start.elapsed().as_millis();
    (program, report)
}
