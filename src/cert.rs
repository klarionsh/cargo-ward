//! Tamper-evident ECDSA P-384 verification proof certificates binding workspace file Merkle roots
//! to proved safety counts and findings.

use crate::ir::ProgramIr;
use crate::prover::VerificationReport;
use p384::ecdsa::{
    signature::{Signer, Verifier},
    Signature, SigningKey, VerifyingKey,
};
use rand::rngs::OsRng;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofCertificatePayload {
    pub schema: String,
    pub tool: String,
    pub version: String,
    pub issued_at_unix: u64,
    pub workspace_merkle_root: String,
    pub files_verified: usize,
    pub functions_analyzed: usize,
    pub sinks_checked: usize,
    pub proved_safe_count: usize,
    pub proved_unsafe_count: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignedProofCertificate {
    pub payload: ProofCertificatePayload,
    pub public_key_hex: String,
    pub signature_hex: String,
}

pub fn compute_workspace_merkle_root(program: &ProgramIr) -> String {
    let mut hasher = Sha256::new();
    hasher.update(b"cargo-ward-merkle-v1:");
    for (rel_path, file_sha256) in &program.file_hashes {
        hasher.update(rel_path.as_bytes());
        hasher.update(b"=");
        hasher.update(file_sha256.as_bytes());
        hasher.update(b"\n");
    }
    hex::encode(hasher.finalize())
}

pub fn issue_certificate(
    program: &ProgramIr,
    report: &VerificationReport,
) -> SignedProofCertificate {
    let signing_key = SigningKey::random(&mut OsRng);
    let verifying_key = VerifyingKey::from(&signing_key);
    let now_unix = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);

    let payload = ProofCertificatePayload {
        schema: "cargo-ward.proof.v2".into(),
        tool: report.tool.clone(),
        version: report.version.clone(),
        issued_at_unix: now_unix,
        workspace_merkle_root: compute_workspace_merkle_root(program),
        files_verified: report.files_parsed,
        functions_analyzed: report.functions_analyzed,
        sinks_checked: report.sinks_checked,
        proved_safe_count: report.proofs.len(),
        proved_unsafe_count: report.findings.len(),
    };

    let canonical = serde_json::to_vec(&payload).expect("certificate payload serializes");
    let sig: Signature = signing_key.sign(&canonical);

    SignedProofCertificate {
        payload,
        public_key_hex: hex::encode(verifying_key.to_encoded_point(true).as_bytes()),
        signature_hex: hex::encode(sig.to_bytes()),
    }
}

pub fn verify_certificate(cert: &SignedProofCertificate) -> Result<(), String> {
    let pk_bytes =
        hex::decode(&cert.public_key_hex).map_err(|e| format!("invalid pubkey hex: {e}"))?;
    let vk = VerifyingKey::from_sec1_bytes(&pk_bytes)
        .map_err(|e| format!("invalid ECDSA P-384 SEC1 public key: {e}"))?;

    let sig_bytes =
        hex::decode(&cert.signature_hex).map_err(|e| format!("invalid sig hex: {e}"))?;
    let sig = Signature::from_slice(&sig_bytes)
        .map_err(|e| format!("invalid ECDSA P-384 signature: {e}"))?;

    let canonical =
        serde_json::to_vec(&cert.payload).map_err(|e| format!("payload serialize error: {e}"))?;
    vk.verify(&canonical, &sig).map_err(|_| {
        "ECDSA P-384 signature verification failed (certificate tampered)".to_string()
    })
}
