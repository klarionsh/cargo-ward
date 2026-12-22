use cargo_ward::cert::{issue_certificate, verify_certificate, SignedProofCertificate};
use cargo_ward::config::WardConfig;
use cargo_ward::ir::{RuleId, Severity};
use cargo_ward::klarion_export::build_klarion_policy;
use cargo_ward::prover::{concrete_witness, remediation_for, VerificationReport};
use cargo_ward::registry::RuleRegistry;
use cargo_ward::sarif::to_sarif;
use clap::{Parser, ValueEnum};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

#[derive(Debug, Clone, Copy, ValueEnum)]
enum FailOn {
    None,
    Critical,
    High,
    Medium,
}

#[derive(Debug, Parser)]
#[command(
    name = "cargo-ward",
    version,
    about = "Deterministic taint, dominator-tree auth and panic-safety verifier for Rust codebases"
)]
struct Cli {
    /// Target workspace or directory to verify (defaults to current directory)
    #[arg(default_value = ".")]
    path: PathBuf,

    /// Emit full JSON report to stdout
    #[arg(long)]
    json: bool,

    /// Write GitHub-compatible SARIF 2.1.0 report to file
    #[arg(long, value_name = "FILE")]
    sarif: Option<PathBuf>,

    /// Write an Ed25519-signed proof certificate binding workspace hashes and verification counts
    #[arg(long, value_name = "FILE")]
    cert: Option<PathBuf>,

    /// Verify an existing Ed25519 proof certificate and exit
    #[arg(long, value_name = "FILE")]
    verify_cert: Option<PathBuf>,

    /// Export discovered HTTP routes and auth-dominance status as JSON
    #[arg(long, value_name = "FILE")]
    export_routes: Option<PathBuf>,

    /// Generate a ready-to-import Klarion Guard runtime policy (Observe mode) for discovered HTTP routes
    #[arg(long, value_name = "FILE")]
    emit_klarion_policy: Option<PathBuf>,

    /// Print proved-safe invariants in addition to findings
    #[arg(long)]
    show_proofs: bool,

    /// Suppress runtime-boundary footer hint (also via WARD_NO_HINT=1)
    #[arg(short, long)]
    quiet: bool,

    /// Include #[cfg(test)] modules and #[test] functions in analysis
    #[arg(long)]
    include_tests: bool,

    /// Print all built-in CWE security rules and matcher counts and exit
    #[arg(long)]
    list_rules: bool,

    /// Explain a specific rule code or CWE (e.g. --explain WARD-CSTRUAF-038) and exit
    #[arg(long, value_name = "CODE")]
    explain: Option<String>,

    /// Load additional custom JSON rulepack file(s) or directory(ies)
    #[arg(long = "rules", value_name = "PATH")]
    extra_rules: Vec<PathBuf>,

    /// Path to a custom ward.toml configuration file (auto-discovers <path>/ward.toml by default)
    #[arg(long, value_name = "FILE")]
    config: Option<PathBuf>,

    /// Write a starter ward.toml configuration file into the target directory and exit
    #[arg(long)]
    init_config: bool,

    /// Suppress specific rule codes (e.g. --ignore-rule WARD-PANIC-007)
    #[arg(long = "ignore-rule", value_name = "CODE")]
    ignore_rules: Vec<String>,

    /// Minimum severity that causes a non-zero exit code
    #[arg(long, value_enum, default_value = "high")]
    fail_on: FailOn,
}

fn main() -> ExitCode {
    // Support both `cargo ward [args]` (where Cargo passes `ward` as argv[1]) and `cargo-ward [args]`
    let mut raw_args: Vec<String> = std::env::args().collect();
    if raw_args.get(1).map(String::as_str) == Some("ward") {
        raw_args.remove(1);
    }
    let cli = Cli::parse_from(raw_args);

    if cli.list_rules {
        let reg = RuleRegistry::builtin();
        let st = reg.stats();
        println!(
            "{:<20} {:<9} {:<9} {:<14} {}",
            "RULE CODE", "CWE", "SEVERITY", "DOMAIN", "DESCRIPTION"
        );
        println!("{}", "-".repeat(108));
        for rule in RuleId::ALL {
            println!(
                "{:<20} {:<9} {:<9} {:<14} {}",
                rule.code(),
                rule.cwe(),
                rule.severity().as_str(),
                rule.domain(),
                rule.title()
            );
        }
        println!(
            "\nTotal built-in CWE rules: {} | Concrete matchers: {} ({} crate sinks, {} secret patterns, {} sanitizers/auth, {} structural)",
            st.cwe_rules,
            st.total_concrete_rules(),
            st.call_sinks + st.method_sinks + st.weak_crypto_primitives,
            st.secret_patterns,
            st.sanitizers_and_auth,
            st.structural_matchers
        );
        return ExitCode::SUCCESS;
    }

    if let Some(ref code) = cli.explain {
        let Some(rule) = RuleId::from_code(code) else {
            eprintln!("error: unknown rule code or CWE `{code}` (run `cargo ward --list-rules`)");
            return ExitCode::from(2);
        };
        let reg = RuleRegistry::builtin();
        let sinks = reg.sinks_for_rule(rule);
        println!("Rule:        {} ({})", rule.code(), rule.cwe());
        println!("Severity:    {}", rule.severity().as_str());
        println!("Domain:      {}", rule.domain());
        println!("Title:       {}", rule.title());
        println!("Witness:     {}", concrete_witness(rule, "input", "sink"));
        println!("Remediation: {}", remediation_for(rule));
        if !sinks.is_empty() {
            println!("Registered crate sinks ({}):", sinks.len());
            for s in sinks.iter().take(25) {
                println!("  - {s}");
            }
            if sinks.len() > 25 {
                println!("  ... and {} more in rules/*.json", sinks.len() - 25);
            }
        }
        return ExitCode::SUCCESS;
    }

    if cli.init_config {
        let target = cli.path.join("ward.toml");
        if target.exists() {
            eprintln!("error: `{}` already exists", target.display());
            return ExitCode::from(2);
        }
        if let Err(e) = std::fs::write(&target, WardConfig::starter_template()) {
            eprintln!("error: failed writing `{}`: {e}", target.display());
            return ExitCode::from(2);
        }
        println!("Created starter configuration -> {}", target.display());
        return ExitCode::SUCCESS;
    }

    if let Some(ref cert_path) = cli.verify_cert {
        let Ok(raw) = std::fs::read_to_string(cert_path) else {
            eprintln!("error: could not read certificate `{}`", cert_path.display());
            return ExitCode::from(2);
        };
        let Ok(cert) = serde_json::from_str::<SignedProofCertificate>(&raw) else {
            eprintln!("error: invalid certificate JSON");
            return ExitCode::from(2);
        };
        match verify_certificate(&cert) {
            Ok(()) => {
                println!(
                    "VERIFIED [Ed25519] merkle={} files={} proved_safe={} proved_unsafe={}",
                    &cert.payload.workspace_merkle_root[..16],
                    cert.payload.files_verified,
                    cert.payload.proved_safe_count,
                    cert.payload.proved_unsafe_count
                );
                return ExitCode::SUCCESS;
            }
            Err(e) => {
                eprintln!("FAILED [Ed25519] {e}");
                return ExitCode::from(1);
            }
        }
    }

    let root = cli.path.canonicalize().unwrap_or_else(|_| cli.path.clone());
    if !root.exists() {
        eprintln!("error: path `{}` does not exist", cli.path.display());
        return ExitCode::from(2);
    }

    let mut config = match cli.config {
        Some(ref cfg_path) => match WardConfig::load_from_file(cfg_path) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::from(2);
            }
        },
        None => match WardConfig::load_from_root(&root) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::from(2);
            }
        },
    };
    config.ignore_rules.extend(cli.ignore_rules.clone());

    let registry = match RuleRegistry::with_extensions(&config, &cli.extra_rules) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };

    let (program, report) = cargo_ward::analyze_path_with(&root, cli.include_tests, &config, &registry);

    if let Some(ref sarif_path) = cli.sarif {
        let sarif = to_sarif(&report, &root);
        if let Err(e) = std::fs::write(
            sarif_path,
            serde_json::to_string_pretty(&sarif).unwrap_or_default(),
        ) {
            eprintln!("error: failed writing SARIF `{}`: {e}", sarif_path.display());
            return ExitCode::from(2);
        }
    }

    if let Some(ref cert_path) = cli.cert {
        let cert = issue_certificate(&program, &report);
        if let Err(e) = std::fs::write(
            cert_path,
            serde_json::to_string_pretty(&cert).unwrap_or_default(),
        ) {
            eprintln!("error: failed writing certificate `{}`: {e}", cert_path.display());
            return ExitCode::from(2);
        }
    }

    if let Some(ref routes_path) = cli.export_routes {
        if let Err(e) = std::fs::write(
            routes_path,
            serde_json::to_string_pretty(&report.route_audits).unwrap_or_default(),
        ) {
            eprintln!("error: failed writing routes `{}`: {e}", routes_path.display());
            return ExitCode::from(2);
        }
    }

    if let Some(ref policy_path) = cli.emit_klarion_policy {
        let policy = build_klarion_policy(&report);
        if let Err(e) = std::fs::write(
            policy_path,
            serde_json::to_string_pretty(&policy).unwrap_or_default(),
        ) {
            eprintln!("error: failed writing Klarion policy `{}`: {e}", policy_path.display());
            return ExitCode::from(2);
        }
        if !cli.json {
            let route_count = policy["routes"].as_array().map(|a| a.len()).unwrap_or(0);
            println!(
                "Wrote Klarion Guard Observe-mode policy ({route_count} routes) -> {}",
                policy_path.display()
            );
        }
    }

    if cli.json {
        println!(
            "{}",
            serde_json::to_string_pretty(&report).unwrap_or_else(|_| "{}".into())
        );
    } else {
        let suppress_hint = cli.quiet
            || cli.emit_klarion_policy.is_some()
            || std::env::var("WARD_NO_HINT").as_deref() == Ok("1");
        print_compiler_report(&report, &root, cli.show_proofs, suppress_hint);
    }

    let should_fail = report.findings.iter().any(|f| match cli.fail_on {
        FailOn::None => false,
        FailOn::Critical => f.severity == Severity::Critical,
        FailOn::High => matches!(f.severity, Severity::Critical | Severity::High),
        FailOn::Medium => true,
    });

    if should_fail {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

fn print_compiler_report(
    report: &VerificationReport,
    root: &Path,
    show_proofs: bool,
    suppress_hint: bool,
) {
    let is_tty = std::env::var_os("NO_COLOR").is_none();
    let (red, yellow, green, cyan, dim, bold, reset) = if is_tty {
        (
            "\x1b[31;1m",
            "\x1b[33;1m",
            "\x1b[32;1m",
            "\x1b[36m",
            "\x1b[2m",
            "\x1b[1m",
            "\x1b[0m",
        )
    } else {
        ("", "", "", "", "", "", "")
    };

    for f in &report.findings {
        let sev_color = match f.severity {
            Severity::Critical | Severity::High => red,
            Severity::Medium => yellow,
        };
        println!(
            "{sev_color}PROVED UNSAFE{reset} {bold}[{} / {}]{reset} {}",
            f.code, f.cwe, f.title
        );
        println!(
            "  {cyan}-->{reset} {} {dim}(in {}){reset}",
            f.span.display_rel(root),
            f.function
        );
        for (i, step) in f.trace.iter().enumerate() {
            println!(
                "  {dim}{:>2} |{reset} {:<7} {} {dim}({}){reset}",
                i + 1,
                step.kind,
                step.detail,
                step.span.display_rel(root)
            );
        }
        println!("  {dim}witness:{reset} {}", f.witness);
        println!("  {dim}fix:    {reset} {}\n", f.remediation);
    }

    if show_proofs && !report.proofs.is_empty() {
        for p in &report.proofs {
            println!(
                "{green}PROVED SAFE{reset}   [{}] {} {dim}--> {} ({}){reset}",
                p.code,
                p.subject,
                p.span.display_rel(root),
                p.proof_basis
            );
        }
        println!();
    }

    let (crit, high, med) = report.counts_by_severity();
    let routes_safe = report
        .route_audits
        .iter()
        .filter(|r| r.status == "PROVED_SAFE")
        .count();
    let routes_unsafe = report
        .route_audits
        .iter()
        .filter(|r| r.status == "PROVED_UNSAFE")
        .count();

    let sup_note = if report.suppressed_count > 0 {
        format!(" | {} suppressed", report.suppressed_count)
    } else {
        String::new()
    };
    if report.findings.is_empty() {
        println!(
            "{green}VERIFIED CLEAN{reset}: 0 unsafe paths, {} proved-safe invariants ({} auth-dominated routes){sup_note}",
            report.proofs.len(),
            routes_safe
        );
    } else {
        println!(
            "{red}SUMMARY{reset}: {} proved unsafe ({} critical, {} high, {} medium) | {} proved safe | routes: {} safe, {} unguarded{sup_note}",
            report.findings.len(),
            crit,
            high,
            med,
            report.proofs.len(),
            routes_safe,
            routes_unsafe
        );
    }
    println!(
        "{dim}Checked {} Rust files ({} functions, {} routes, {} sinks) in {}ms · 0 network calls{reset}",
        report.files_parsed,
        report.functions_analyzed,
        report.routes_analyzed,
        report.sinks_checked,
        report.elapsed_ms
    );

    if !suppress_hint {
        if report.routes_analyzed > 0 {
            println!(
                "{dim}Runtime boundary: {} HTTP routes verified statically; autonomous API probing, credential abuse and dependency zero-days require runtime defense.{reset}",
                report.routes_analyzed
            );
            println!(
                "{dim}  Generate Observe-mode Klarion Guard policy:  cargo ward --emit-klarion-policy klarion-policy.json{reset}"
            );
            println!(
                "{dim}  Live sub-5us engine sandbox (no signup):     https://klarion.sh/sandbox{reset}"
            );
        } else {
            println!(
                "{dim}Static verification by Klarion · Runtime anti-AI hacking defense: https://klarion.sh{reset}"
            );
        }
    }
}
