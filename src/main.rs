use cargo_ward::baseline::{
    apply_baseline, build_baseline, filter_report_to_files, git_changed_files,
    render_github_annotations, render_markdown_report, BaselineFile,
};
use cargo_ward::cert::{issue_certificate, verify_certificate, SignedProofCertificate};
use cargo_ward::config::WardConfig;
use cargo_ward::ir::{RuleId, Severity};
use cargo_ward::klarion_export::build_klarion_policy;
use cargo_ward::mcp_config::{audit_explicit_mcp_target, verify_mcp_config_paths};
use cargo_ward::prover::{
    attack_surface_summary, concrete_witness, cwe_help_uri, proof_guard_hints, remediation_for,
    rule_precision, rules_matching_explain_query, safe_rust_idiom, security_severity_score,
    VerificationReport,
};
use cargo_ward::registry::RuleRegistry;
use cargo_ward::sarif::to_sarif;
use clap::{Parser, ValueEnum};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

#[derive(Debug, Clone, Copy, ValueEnum)]
enum FailOn {
    None,
    Critical,
    High,
    Medium,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
enum OutputFormat {
    Terminal,
    Json,
    Markdown,
    Github,
    Sarif,
}

#[derive(Debug, Parser)]
#[command(
    name = "cargo-ward",
    version,
    about = "Deterministic taint, dominator-tree auth and panic-safety verifier for Rust codebases"
)]
struct Cli {
    /// Target workspace or directory to verify (defaults to current directory when --mcp-config is not passed)
    path: Option<PathBuf>,

    /// Verify specific `.mcp.json` / `mcp.json` / `claude_desktop_config.json` file(s) or directory(ies)
    #[arg(long = "mcp-config", value_name = "PATH")]
    mcp_config: Vec<PathBuf>,

    /// Emit full JSON report to stdout (shorthand for --format json)
    #[arg(long)]
    json: bool,

    /// Output format for stdout diagnostics
    #[arg(long, value_enum, default_value = "terminal")]
    format: OutputFormat,

    /// Only report findings in files changed since <GIT_REF> (e.g. origin/main or HEAD) while keeping full workspace call-graph analysis
    #[arg(long, value_name = "GIT_REF")]
    diff: Option<String>,

    /// Suppress findings present in a previously generated baseline file
    #[arg(long, value_name = "FILE")]
    baseline: Option<PathBuf>,

    /// Write current findings as a line-shift-resilient baseline snapshot file
    #[arg(long, value_name = "FILE")]
    write_baseline: Option<PathBuf>,

    /// Print per-domain rule and matcher coverage statistics and exit
    #[arg(long)]
    stats: bool,

    /// Write GitHub-compatible SARIF 2.1.0 report to file
    #[arg(long, value_name = "FILE")]
    sarif: Option<PathBuf>,

    /// Write an ECDSA P-384 signed proof certificate binding workspace hashes and verification counts
    #[arg(long, value_name = "FILE")]
    cert: Option<PathBuf>,

    /// Verify an existing ECDSA P-384 proof certificate and exit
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

    /// Explain a specific rule code or CWE (e.g. --explain CWE-89 or --explain WARD-SQLI-001) and exit
    #[arg(long, value_name = "CODE_OR_CWE")]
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

    /// Minimum severity that causes a non-zero exit code (defaults to ward.toml `fail_on` or `high`)
    #[arg(long, value_enum)]
    fail_on: Option<FailOn>,
}

fn main() -> ExitCode {
    // Support both `cargo ward [args]` (where Cargo passes `ward` as argv[1]) and `cargo-ward [args]`
    let mut raw_args: Vec<String> = std::env::args().collect();
    if raw_args.get(1).map(String::as_str) == Some("ward") {
        raw_args.remove(1);
    }
    let cli = Cli::parse_from(raw_args);

    if cli.stats {
        let reg = RuleRegistry::builtin();
        let st = reg.stats();
        let mut by_domain: BTreeMap<&'static str, (usize, usize, usize, usize)> = BTreeMap::new();
        for r in RuleId::ALL {
            let e = by_domain.entry(r.domain()).or_insert((0, 0, 0, 0));
            e.0 += 1;
            match r.severity() {
                Severity::Critical => e.1 += 1,
                Severity::High => e.2 += 1,
                Severity::Medium => e.3 += 1,
            }
        }
        println!("cargo-ward v{} Coverage Summary", env!("CARGO_PKG_VERSION"));
        println!("{:<18} {:>6} {:>9} {:>6} {:>7}", "DOMAIN", "RULES", "CRITICAL", "HIGH", "MEDIUM");
        println!("{}", "-".repeat(52));
        for (dom, (tot, c, h, m)) in &by_domain {
            println!("{:<18} {:>6} {:>9} {:>6} {:>7}", dom, tot, c, h, m);
        }
        println!("{}", "-".repeat(52));
        println!(
            "Total CWE rules: {} | Concrete matchers: {} ({} crate sinks, {} secret patterns, {} sanitizers/auth, {} structural)",
            st.cwe_rules,
            st.total_concrete_rules(),
            st.call_sinks + st.method_sinks + st.weak_crypto_primitives,
            st.secret_patterns,
            st.sanitizers_and_auth,
            st.structural_matchers
        );
        return ExitCode::SUCCESS;
    }

    if cli.list_rules {
        let reg = RuleRegistry::builtin();
        let st = reg.stats();
        println!(
            "{:<20} {:<9} {:<9} {:<14} DESCRIPTION",
            "RULE CODE", "CWE", "SEVERITY", "DOMAIN"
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
        let matched = rules_matching_explain_query(code);
        let Some(&rule) = matched.first() else {
            eprintln!("error: unknown rule code or CWE `{code}` (run `cargo ward --list-rules`)");
            return ExitCode::from(2);
        };
        let reg = RuleRegistry::builtin();
        let sinks = reg.sinks_for_rule(rule);
        println!("Rule:           {} ({})", rule.code(), rule.cwe());
        println!("Reference:      {}", cwe_help_uri(rule.cwe()));
        println!(
            "Severity:       {} (security-severity {}, precision {})",
            rule.severity().as_str(),
            security_severity_score(rule.severity()),
            rule_precision(rule)
        );
        println!("Domain:         {}", rule.domain());
        println!("Title:          {}", rule.title());
        println!("\nAttack Surface:");
        println!("  {}", attack_surface_summary(rule));
        println!("  Witness: {}", concrete_witness(rule, "input", "sink"));
        println!("\nRemediation:");
        println!("  {}", remediation_for(rule));
        println!("\nSafe Rust Idiom:");
        for line in safe_rust_idiom(rule).lines() {
            println!("  {line}");
        }
        println!("\nProof Guard Hints (PROVED SAFE certificates):");
        for hint in proof_guard_hints(rule) {
            println!("  - {hint}");
        }
        if !sinks.is_empty() {
            println!("\nRegistered Crate Sinks ({}):", sinks.len());
            for s in sinks.iter().take(25) {
                println!("  - {s}");
            }
            if sinks.len() > 25 {
                println!("  ... and {} more in rules/*.json", sinks.len() - 25);
            }
        }
        if matched.len() > 1 {
            println!("\nAdditional Rules Mapped to {} ({}):", rule.cwe(), matched.len() - 1);
            for sibling in matched.iter().skip(1) {
                println!(
                    "  - {:<20} [{:<8}] {}",
                    sibling.code(),
                    sibling.severity().as_str(),
                    sibling.title()
                );
            }
        }
        return ExitCode::SUCCESS;
    }

    if cli.init_config {
        let base_dir = cli.path.as_deref().unwrap_or_else(|| Path::new("."));
        let target = base_dir.join("ward.toml");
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
                let merkle_prefix: String = cert.payload.workspace_merkle_root.chars().take(16).collect();
                println!(
                    "VERIFIED [ECDSA-P384] merkle={} files={} proved_safe={} proved_unsafe={}",
                    merkle_prefix,
                    cert.payload.files_verified,
                    cert.payload.proved_safe_count,
                    cert.payload.proved_unsafe_count
                );
                return ExitCode::SUCCESS;
            }
            Err(e) => {
                eprintln!("FAILED [ECDSA-P384] {e}");
                return ExitCode::from(1);
            }
        }
    }

    let mcp_only_mode = cli.path.is_none() && !cli.mcp_config.is_empty();
    for mcp_p in &cli.mcp_config {
        if !mcp_p.exists() {
            eprintln!("error: MCP config path `{}` does not exist", mcp_p.display());
            return ExitCode::from(2);
        }
    }

    let raw_target_path = cli
        .path
        .clone()
        .or_else(|| {
            cli.mcp_config.first().map(|p| {
                if p.is_dir() {
                    p.clone()
                } else {
                    p.parent()
                        .filter(|par| !par.as_os_str().is_empty())
                        .unwrap_or_else(|| Path::new("."))
                        .to_path_buf()
                }
            })
        })
        .unwrap_or_else(|| PathBuf::from("."));

    let root = raw_target_path
        .canonicalize()
        .unwrap_or_else(|_| raw_target_path.clone());
    if !mcp_only_mode && !root.exists() {
        eprintln!("error: path `{}` does not exist", raw_target_path.display());
        return ExitCode::from(2);
    }

    let cfg_search_root = if root.is_file() {
        root.parent().unwrap_or_else(|| Path::new("."))
    } else {
        root.as_path()
    };

    let mut config = match cli.config {
        Some(ref cfg_path) => match WardConfig::load_from_file(cfg_path) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::from(2);
            }
        },
        None => match WardConfig::load_from_root(cfg_search_root) {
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

    let canon_mcp_paths: Vec<PathBuf> = cli
        .mcp_config
        .iter()
        .map(|p| p.canonicalize().unwrap_or_else(|_| p.clone()))
        .collect();

    let (program, mut report) = if mcp_only_mode {
        let (prog, rep) = verify_mcp_config_paths(&canon_mcp_paths, &config, &registry);
        if !prog.parse_errors.is_empty() {
            for err in &prog.parse_errors {
                eprintln!("error: {err}");
            }
            return ExitCode::from(2);
        }
        (prog, rep)
    } else if canon_mcp_paths.is_empty() {
        cargo_ward::analyze_path_with(&root, cli.include_tests, &config, &registry)
    } else {
        let start = std::time::Instant::now();
        let mut prog = cargo_ward::rust_frontend::parse_workspace_with_opts(
            &root,
            &config,
            &registry,
            cli.include_tests,
        );
        for mcp_p in &canon_mcp_paths {
            audit_explicit_mcp_target(mcp_p, &root, &mut prog, &registry);
        }
        if !prog.parse_errors.is_empty()
            && canon_mcp_paths.iter().any(|mp| {
                let d = mp.display().to_string();
                prog.parse_errors.iter().any(|e| e.contains(&d))
            })
        {
            for err in &prog.parse_errors {
                eprintln!("error: {err}");
            }
            return ExitCode::from(2);
        }
        let mut rep = cargo_ward::prover::verify_program_with(
            &prog,
            0,
            cli.include_tests,
            &config,
            &registry,
        );
        rep.elapsed_ms = start.elapsed().as_millis();
        (prog, rep)
    };

    if let Some(ref git_ref) = cli.diff {
        match git_changed_files(&root, git_ref) {
            Ok(changed) => {
                let _ = filter_report_to_files(&mut report, &changed);
            }
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::from(2);
            }
        }
    }

    if let Some(ref write_bl_path) = cli.write_baseline {
        let bl = build_baseline(&report, &root);
        if let Err(e) = std::fs::write(
            write_bl_path,
            serde_json::to_string_pretty(&bl).unwrap_or_default(),
        ) {
            eprintln!(
                "error: failed writing baseline `{}`: {e}",
                write_bl_path.display()
            );
            return ExitCode::from(2);
        }
        if !cli.json && cli.format == OutputFormat::Terminal {
            println!(
                "Wrote baseline snapshot ({} fingerprints) -> {}",
                bl.fingerprints.len(),
                write_bl_path.display()
            );
        }
    }

    if let Some(ref bl_path) = cli.baseline {
        let Ok(raw) = std::fs::read_to_string(bl_path) else {
            eprintln!("error: could not read baseline `{}`", bl_path.display());
            return ExitCode::from(2);
        };
        let Ok(bl) = serde_json::from_str::<BaselineFile>(&raw) else {
            eprintln!("error: invalid baseline JSON `{}`", bl_path.display());
            return ExitCode::from(2);
        };
        let _ = apply_baseline(&mut report, &bl, &root);
    }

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

    let effective_format = if cli.json {
        OutputFormat::Json
    } else {
        cli.format
    };

    match effective_format {
        OutputFormat::Json => {
            println!(
                "{}",
                serde_json::to_string_pretty(&report).unwrap_or_else(|_| "{}".into())
            );
        }
        OutputFormat::Github => {
            print!("{}", render_github_annotations(&report, &root));
        }
        OutputFormat::Markdown => {
            print!("{}", render_markdown_report(&report, &root));
        }
        OutputFormat::Sarif => {
            let sarif = to_sarif(&report, &root);
            println!(
                "{}",
                serde_json::to_string_pretty(&sarif).unwrap_or_else(|_| "{}".into())
            );
        }
        OutputFormat::Terminal => {
            let suppress_hint = cli.quiet
                || cli.emit_klarion_policy.is_some()
                || std::env::var("WARD_NO_HINT").as_deref() == Ok("1");
            print_compiler_report(&report, &root, cli.show_proofs, suppress_hint, mcp_only_mode);
        }
    }

    let effective_fail_on = match cli.fail_on {
        Some(v) => v,
        None => match config.fail_on.as_deref() {
            None => FailOn::High,
            Some(raw) => match raw.trim().to_ascii_lowercase().as_str() {
                "none" => FailOn::None,
                "critical" => FailOn::Critical,
                "high" => FailOn::High,
                "medium" => FailOn::Medium,
                other => {
                    eprintln!(
                        "error: invalid `fail_on = \"{other}\"` in ward.toml (expected none, critical, high or medium)"
                    );
                    return ExitCode::from(2);
                }
            },
        },
    };

    let should_fail = report.findings.iter().any(|f| match effective_fail_on {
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
    mcp_only_mode: bool,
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
        if let Some(src_line) = read_source_line(&f.span.file, f.span.line) {
            let trimmed = src_line.trim_end();
            println!("  {dim}{:>4} |{reset} {trimmed}", f.span.line);
            let col_pad = f.span.col.saturating_sub(1).min(trimmed.len());
            println!("  {dim}     |{reset} {}{sev_color}^{reset}", " ".repeat(col_pad));
        }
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
    if mcp_only_mode {
        println!(
            "{dim}Checked {} MCP config file(s) ({} checks) in {}ms · 0 network calls{reset}",
            report.files_parsed,
            report.sinks_checked,
            report.elapsed_ms
        );
    } else {
        println!(
            "{dim}Checked {} Rust files ({} functions, {} routes, {} sinks) in {}ms · 0 network calls{reset}",
            report.files_parsed,
            report.functions_analyzed,
            report.routes_analyzed,
            report.sinks_checked,
            report.elapsed_ms
        );
    }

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

fn read_source_line(path: &Path, line: usize) -> Option<String> {
    if line == 0 {
        return None;
    }
    let content = std::fs::read_to_string(path).ok()?;
    content.lines().nth(line - 1).map(String::from)
}
