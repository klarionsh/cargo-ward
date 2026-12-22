pub mod cert;
pub mod cfg;
pub mod interproc;
pub mod ir;
pub mod klarion_export;
pub mod lattice;
pub mod prover;
pub mod registry;
pub mod rust_frontend;
pub mod sarif;

use std::path::Path;
use std::time::Instant;

pub fn analyze_path(root: &Path, include_tests: bool) -> (ir::ProgramIr, prover::VerificationReport) {
    let started = Instant::now();
    let program = rust_frontend::parse_workspace(root);
    let report = prover::verify_program(&program, started.elapsed().as_millis(), include_tests);
    (program, report)
}
