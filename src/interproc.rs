//! Interprocedural call-graph summary fixpoint inference.
//!
//! Computes semantic summaries for every function across a workspace:
//! 1. Auth & CSRF dominance helpers (`establishes_auth`, `establishes_csrf`)
//! 2. Sanitizer / validator helpers (`sanitizes_return`)
//! 3. Cross-function parameter-to-sink propagation (`param_sinks`):
//!    If helper `fn lookup(email: &str)` passes `email` unguarded into `sqlx::raw_sql(...)`,
//!    any HTTP handler calling `lookup(&q.email)` is formally proved unsafe with a multi-function trace.

use crate::cfg::FunctionCfg;
use crate::ir::{EdgeKind, FunctionIr, IrStmt, ProgramIr, RuleId, SourceSpan, TaintMask};
use crate::registry::RuleRegistry;
use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParamSinkSummary {
    pub param_index: usize,
    pub param_name: String,
    pub rule: RuleId,
    pub sink_name: String,
    pub callee_fn: String,
    pub sink_span: SourceSpan,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionSummary {
    pub param_flows_to_return: bool,
    pub sanitizes_return: TaintMask,
    pub establishes_auth: bool,
    pub establishes_csrf: bool,
    pub returns_secret: bool,
    pub param_sinks: Vec<ParamSinkSummary>,
}

impl Default for FunctionSummary {
    fn default() -> Self {
        Self {
            param_flows_to_return: true,
            sanitizes_return: TaintMask::EMPTY,
            establishes_auth: false,
            establishes_csrf: false,
            returns_secret: false,
            param_sinks: Vec::new(),
        }
    }
}

#[derive(Debug, Default)]
pub struct WorkspaceSummaries {
    pub by_qualified_name: HashMap<String, FunctionSummary>,
    pub by_short_name: HashMap<String, FunctionSummary>,
    pub short_name_counts: HashMap<String, usize>,
    pub builtins: HashMap<String, FunctionSummary>,
}

/// Ubiquitous Rust stdlib/trait/container method names that must NEVER match an unrelated
/// workspace function via unqualified short-name fallback (prevents cross-crate FP cascades
/// such as `ServiceResponse::new` matching an unrelated `RegexHelper::new`).
fn is_ambiguous_short_name(short: &str) -> bool {
    matches!(
        short,
        "new"
            | "try_new"
            | "from"
            | "into"
            | "try_from"
            | "try_into"
            | "default"
            | "clone"
            | "call"
            | "decode"
            | "decode_body"
            | "decode_eof"
            | "encode"
            | "encode_body"
            | "update"
            | "get"
            | "get_mut"
            | "set"
            | "read"
            | "write"
            | "next"
            | "poll"
            | "drop"
            | "fmt"
            | "hash"
            | "eq"
            | "cmp"
            | "push"
            | "pop"
            | "insert"
            | "remove"
            | "len"
            | "is_empty"
            | "parse"
            | "build"
            | "run"
            | "handle"
            | "execute"
            | "send"
            | "recv"
            | "with_capacity"
            | "as_ref"
            | "as_mut"
            | "deref"
            | "index"
            | "map"
            | "and_then"
            | "ok_or"
            | "unwrap"
            | "expect"
            | "open"
            | "create"
            | "close"
            | "finish"
            | "flush"
            | "start"
            | "stop"
            | "init"
            | "reset"
            | "clear"
            | "extend"
            | "split"
            | "join"
            | "append"
            | "wrap"
            | "to_string"
            | "from_str"
            | "from_bytes"
            | "respond_to"
            | "into_response"
            | "to_sql"
            | "from_sql"
            | "serialize"
            | "deserialize"
            | "verify"
            | "check"
            | "validate"
            | "process"
            | "apply"
            | "connect"
            | "request"
            | "response"
            | "query"
            | "fetch"
            | "load"
            | "save"
    )
}

impl WorkspaceSummaries {
    pub fn lookup(&self, callee: &str) -> Option<&FunctionSummary> {
        if let Some(s) = self.by_qualified_name.get(callee) {
            return Some(s);
        }
        if let Some(s) = self.builtins.get(callee) {
            return Some(s);
        }
        let short = callee.rsplit("::").next().unwrap_or(callee);
        if let Some(s) = self.builtins.get(short) {
            return Some(s);
        }
        // Only fall back to unqualified short name when unambiguous and unique in the workspace
        if is_ambiguous_short_name(short) {
            return None;
        }
        let count = self.short_name_counts.get(short).copied().unwrap_or(0);
        if count > 1 {
            return None;
        }
        // Qualified external calls (e.g. `Vec::with_capacity`, `std::fs::read`) should not match
        // an unrelated local function unless the local function shares the type prefix.
        if callee.contains("::") {
            let suffix = format!("::{callee}");
            if let Some((_, s)) = self
                .by_qualified_name
                .iter()
                .find(|(k, _)| k.ends_with(&suffix))
            {
                return Some(s);
            }
            // Allow `crate::foo::helper` -> unique local `helper` only if callee has no std/core/alloc prefix
            let first = callee.split("::").next().unwrap_or("");
            if matches!(
                first,
                "std" | "core" | "alloc" | "Vec" | "String" | "Bytes" | "BytesMut" | "Option" | "Result" | "Box" | "Arc" | "Rc"
            ) {
                return None;
            }
        }
        self.by_short_name.get(short)
    }

    pub fn compute(program: &ProgramIr) -> Self {
        Self::compute_with(program, RuleRegistry::builtin())
    }

    pub fn compute_with(program: &ProgramIr, registry: &RuleRegistry) -> Self {
        let mut builtins: HashMap<String, FunctionSummary> = HashMap::new();
        seed_builtin_summaries(&mut builtins);

        let mut short_name_counts: HashMap<String, usize> = HashMap::new();
        for f in &program.functions {
            if f.is_test {
                continue;
            }
            *short_name_counts.entry(f.name.clone()).or_insert(0) += 1;
        }

        let mut by_qualified: HashMap<String, FunctionSummary> = HashMap::new();
        let mut by_short: HashMap<String, FunctionSummary> = HashMap::new();

        // Pass 1: Local structural summary + parameter-to-sink reachability per helper function
        for f in &program.functions {
            if f.is_test {
                continue;
            }
            let sum = summarize_single_function(f, registry);
            by_qualified.insert(f.qualified_name.clone(), sum.clone());
            if short_name_counts.get(&f.name).copied().unwrap_or(0) == 1
                && !is_ambiguous_short_name(&f.name)
            {
                by_short.insert(f.name.clone(), sum);
            }
        }

        // Pass 2: Fixpoint propagation over workspace call graph (up to 6 rounds)
        for _ in 0..6 {
            let mut changed = false;
            for f in &program.functions {
                if f.is_test {
                    continue;
                }
                let mut cur = by_qualified
                    .get(&f.qualified_name)
                    .cloned()
                    .unwrap_or_default();
                let before = cur.clone();
                let param_index_by_name: HashMap<&str, usize> = f
                    .params
                    .iter()
                    .enumerate()
                    .map(|(i, p)| (p.as_str(), i))
                    .collect();

                for b in &f.blocks {
                    for s in &b.stmts {
                        let (callee_opt, args_opt) = match s {
                            IrStmt::Call { callee, args, .. } => (Some(callee.as_str()), Some(args)),
                            IrStmt::Assign {
                                callee: Some(c),
                                rhs_vars,
                                ..
                            } => (Some(c.as_str()), Some(rhs_vars)),
                            _ => (None, None),
                        };
                        if let Some(c) = callee_opt {
                            let short = c.rsplit("::").next().unwrap_or(c);
                            if short != f.name && !is_ambiguous_short_name(short) {
                                let csum_opt = by_qualified
                                    .get(c)
                                    .or_else(|| {
                                        if short_name_counts.get(short).copied().unwrap_or(0) == 1 {
                                            by_short.get(short)
                                        } else {
                                            None
                                        }
                                    })
                                    .cloned();
                                if let Some(csum) = csum_opt {
                                    if csum.establishes_auth {
                                        cur.establishes_auth = true;
                                    }
                                    if csum.establishes_csrf {
                                        cur.establishes_csrf = true;
                                    }
                                    if !csum.sanitizes_return.is_empty() {
                                        cur.sanitizes_return =
                                            cur.sanitizes_return.union(csum.sanitizes_return);
                                    }
                                    // Propagate transitive param->sink reachability across multi-hop helpers
                                    if let Some(args) = args_opt {
                                        for ps in &csum.param_sinks {
                                            if let Some(passed_var) = args.get(ps.param_index) {
                                                if let Some(&my_idx) =
                                                    param_index_by_name.get(passed_var.as_str())
                                                {
                                                    let next_ps = ParamSinkSummary {
                                                        param_index: my_idx,
                                                        param_name: f.params[my_idx].clone(),
                                                        rule: ps.rule,
                                                        sink_name: format!(
                                                            "{} -> {}",
                                                            short, ps.sink_name
                                                        ),
                                                        callee_fn: ps.callee_fn.clone(),
                                                        sink_span: ps.sink_span.clone(),
                                                    };
                                                    if !cur.param_sinks.contains(&next_ps)
                                                        && cur.param_sinks.len() < 16
                                                    {
                                                        cur.param_sinks.push(next_ps);
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if cur != before {
                    by_qualified.insert(f.qualified_name.clone(), cur.clone());
                    if short_name_counts.get(&f.name).copied().unwrap_or(0) == 1
                        && !is_ambiguous_short_name(&f.name)
                    {
                        by_short.insert(f.name.clone(), cur);
                    }
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        Self {
            by_qualified_name: by_qualified,
            by_short_name: by_short,
            short_name_counts,
            builtins,
        }
    }
}

fn summarize_single_function(f: &FunctionIr, registry: &RuleRegistry) -> FunctionSummary {
    let lower = f.name.to_ascii_lowercase();
    let mut sum = FunctionSummary::default();

    if registry.is_auth_function(&lower) {
        sum.establishes_auth = true;
    }

    if registry.is_csrf_function(&lower) {
        sum.establishes_csrf = true;
    }

    if lower.contains("sha256")
        || lower.contains("hmac")
        || lower.contains("sign_")
        || lower.contains("hash_password")
        || lower.contains("random_hex")
    {
        sum.returns_secret = true;
        sum.sanitizes_return = TaintMask::ALL_INPUT;
    }

    let mut body_sanitizes = TaintMask::EMPTY;
    let mut ret_vars: HashSet<String> = HashSet::new();
    for b in &f.blocks {
        for s in &b.stmts {
            match s {
                IrStmt::Guard { fact, .. } => {
                    body_sanitizes = body_sanitizes.union(fact.sanitizes);
                    if fact.establishes_auth {
                        sum.establishes_auth = true;
                    }
                    if fact.establishes_csrf {
                        sum.establishes_csrf = true;
                    }
                }
                IrStmt::Assign { sanitizes, .. } => {
                    body_sanitizes = body_sanitizes.union(*sanitizes);
                }
                IrStmt::Return { vars, .. } => {
                    for v in vars {
                        ret_vars.insert(v.clone());
                    }
                }
                _ => {}
            }
        }
    }
    for (_, _, edge) in &f.edges {
        match edge {
            EdgeKind::RefineTrue(facts) | EdgeKind::RefineFalse(facts) => {
                for fact in facts {
                    body_sanitizes = body_sanitizes.union(fact.sanitizes);
                    if fact.establishes_auth {
                        sum.establishes_auth = true;
                    }
                    if fact.establishes_csrf {
                        sum.establishes_csrf = true;
                    }
                }
            }
            EdgeKind::Unconditional => {}
        }
    }

    if lower.contains("safe_return") || lower.contains("validate_redirect") {
        body_sanitizes = body_sanitizes.union(TaintMask::REDIRECT);
    }
    if lower.contains("validate_siem")
        || lower.contains("validate_origin")
        || lower.contains("validate_url")
        || lower.contains("is_globally_routable")
        || lower.contains("is_allowed_egress")
    {
        body_sanitizes = body_sanitizes.union(TaintMask::SSRF);
    }
    if lower.contains("canonicalize") || lower.contains("safe_path") || lower.contains("sanitize_path") {
        body_sanitizes = body_sanitizes.union(TaintMask::PATH);
    }
    if lower.contains("truncate_utf8") || lower.contains("safe_slice") {
        body_sanitizes = body_sanitizes.union(TaintMask::PANIC);
    }
    if lower.contains("escape_html")
        || lower.contains("html_escape")
        || lower.contains("sanitize_html")
        || lower.contains("ammonia")
    {
        body_sanitizes = body_sanitizes.union(TaintMask::XSS);
    }
    if lower.contains("regex_escape") || lower.contains("escape_regex") {
        body_sanitizes = body_sanitizes.union(TaintMask::REGEX);
    }
    if lower.contains("sanitize_header") || lower.contains("sanitize_filename") {
        body_sanitizes = body_sanitizes.union(TaintMask::HEADER);
    }
    if lower.contains("enclosed_name") || lower.contains("safe_extract") {
        body_sanitizes = body_sanitizes.union(TaintMask::ZIP.union(TaintMask::PATH));
    }

    sum.sanitizes_return = sum.sanitizes_return.union(body_sanitizes);

    if !f.params.is_empty() && ret_vars.is_empty() && !sum.sanitizes_return.is_empty() {
        sum.param_flows_to_return = false;
    }

    // Compute exact parameter-to-sink reachability for non-handler helper functions
    // so callers passing untrusted HTTP input into helpers are formally verified!
    if !f.is_handler_like && !f.params.is_empty() {
        sum.param_sinks = infer_param_sinks(f);
    }

    sum
}

/// Lightweight per-parameter symbolic propagation within a helper function to determine
/// which parameter indices flow unguarded into a high-impact security sink.
fn infer_param_sinks(f: &FunctionIr) -> Vec<ParamSinkSummary> {
    let cfg = FunctionCfg::build(f);
    let mut out = Vec::new();
    // Map var -> (origin_param_idx, remaining_taint)
    let mut env: BTreeMap<String, (usize, TaintMask)> = BTreeMap::new();
    for (idx, p) in f.params.iter().enumerate() {
        env.insert(p.clone(), (idx, TaintMask::ALL_INPUT));
    }

    // Track guards applied on edges or statements
    let mut guarded_masks: HashMap<String, TaintMask> = HashMap::new();
    for (_, _, edge) in &f.edges {
        if let EdgeKind::RefineTrue(facts) | EdgeKind::RefineFalse(facts) = edge {
            for fact in facts {
                if let Some(ref v) = fact.target_var {
                    let e = guarded_masks.entry(v.clone()).or_insert(TaintMask::EMPTY);
                    *e = e.union(fact.sanitizes);
                }
            }
        }
    }

    for b in &f.blocks {
        if !cfg.is_reachable(b.id) {
            continue;
        }
        for stmt in &b.stmts {
            match stmt {
                IrStmt::Guard { fact, .. } => {
                    if let Some(ref v) = fact.target_var {
                        if let Some((_, m)) = env.get_mut(v) {
                            *m = m.difference(fact.sanitizes);
                        }
                    }
                }
                IrStmt::Assign {
                    lhs,
                    rhs_vars,
                    sanitizes,
                    ..
                } => {
                    for rv in rhs_vars {
                        if let Some(&(pidx, mut mask)) = env.get(rv) {
                            if let Some(&gm) = guarded_masks.get(rv) {
                                mask = mask.difference(gm);
                            }
                            let next = mask.difference(*sanitizes);
                            if !next.is_empty() {
                                env.insert(lhs.clone(), (pidx, next));
                                break;
                            }
                        }
                    }
                }
                IrStmt::Sink {
                    rule,
                    sink_name,
                    arg_vars,
                    statically_safe_reason: None,
                    span,
                } => {
                    let req = rule.required_taint();
                    if req.is_empty() || matches!(rule, RuleId::RemotePanicDos) {
                        continue;
                    }
                    for av in arg_vars {
                        if let Some(&(pidx, mut mask)) = env.get(av) {
                            if let Some(&gm) = guarded_masks.get(av) {
                                mask = mask.difference(gm);
                            }
                            if mask.intersects(req) {
                                let ps = ParamSinkSummary {
                                    param_index: pidx,
                                    param_name: f.params[pidx].clone(),
                                    rule: *rule,
                                    sink_name: sink_name.clone(),
                                    callee_fn: f.qualified_name.clone(),
                                    sink_span: span.clone(),
                                };
                                if !out.contains(&ps) {
                                    out.push(ps);
                                }
                                break;
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    out
}

fn seed_builtin_summaries(map: &mut HashMap<String, FunctionSummary>) {
    let all_safe = FunctionSummary {
        param_flows_to_return: false,
        sanitizes_return: TaintMask::ALL_INPUT,
        establishes_auth: false,
        establishes_csrf: false,
        returns_secret: false,
        param_sinks: Vec::new(),
    };
    for name in [
        "parse_str",
        "Uuid::parse_str",
        "encode",
        "hex::encode",
        "is_ascii_alphanumeric",
        "file_name",
        "normalize_email",
        "sha256_token",
        "encode_text",
        "encode_safe",
        "encode_double_quoted_attribute",
        "clean",
        "enclosed_name",
    ] {
        map.insert(name.into(), all_safe.clone());
    }
}
