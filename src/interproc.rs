//! Interprocedural call-graph summary fixpoint inference.
//!
//! Computes exact lattice-backed semantic summaries for every function across a workspace:
//! 1. Auth & CSRF dominance helpers (`establishes_auth`, `establishes_csrf`)
//! 2. Cross-function sanitizer return proofs (`sanitizes_return`, `return_proof_basis`) and
//!    in-place checked-call parameter validators (`sanitizes_params`):
//!    If `fn sanitize_path(base: &Path, p: &str) -> Result<SanitizedPath>` validates and returns a
//!    proved-safe value across 1..N hops, callers using its return value receive the proved-safe
//!    lattice state!
//! 3. Multi-hop, field-aware, signature-checked parameter-to-sink propagation (`param_sinks`):
//!    If a 2-to-8 hop call chain passes a parameter (or specific struct field `req.sql`) unguarded
//!    into a high-impact sink, any HTTP handler calling the entry helper is formally proved unsafe
//!    with a multi-function trace, without over-tainting unrelated safe fields or colliding on
//!    mismatched receivers/arities.

use crate::cfg::{path_prep_sink_is_post_guarded, FunctionCfg};
use crate::ir::{EdgeKind, FunctionIr, IrStmt, ProgramIr, RuleId, SourceSpan, TaintMask};
use crate::lattice::{
    solve_function_lattice_with_seed_opts, split_arg_slot, AbstractState, AbstractVar,
};
use crate::registry::RuleRegistry;
use std::collections::{BTreeSet, HashMap, HashSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParamSinkSummary {
    pub param_index: usize,
    pub param_name: String,
    /// Optional struct/tuple field projected from this parameter (e.g. `Some("sql")`).
    /// When `Some`, callers are only flagged if THAT specific field is tainted.
    pub param_field: Option<String>,
    pub rule: RuleId,
    pub sink_name: String,
    pub callee_fn: String,
    pub sink_span: SourceSpan,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParamSanitizeSummary {
    pub param_index: usize,
    pub clears: TaintMask,
    pub reason: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionSummary {
    pub has_self: bool,
    pub param_count: usize,
    pub param_flows_to_return: bool,
    /// Exact bitmask of parameter indices (`0..64`, with `0 == self` for methods) whose values can
    /// flow into the function's return value. `None` falls back conservatively to all arguments.
    pub return_param_mask: Option<u64>,
    pub sanitizes_return: TaintMask,
    pub return_proof_basis: Option<String>,
    pub sanitizes_params: Vec<ParamSanitizeSummary>,
    pub establishes_auth: bool,
    pub establishes_csrf: bool,
    pub returns_secret: bool,
    pub param_sinks: Vec<ParamSinkSummary>,
}

impl Default for FunctionSummary {
    fn default() -> Self {
        Self {
            has_self: false,
            param_count: 0,
            param_flows_to_return: true,
            return_param_mask: None,
            sanitizes_return: TaintMask::EMPTY,
            return_proof_basis: None,
            sanitizes_params: Vec::new(),
            establishes_auth: false,
            establishes_csrf: false,
            returns_secret: false,
            param_sinks: Vec::new(),
        }
    }
}

#[derive(Debug, Default)]
pub struct WorkspaceSummaries {
    /// Exact qualified `Type::method` / `mod::fn` summaries (only unique qualified names containing `::`).
    pub by_qualified_name: HashMap<String, FunctionSummary>,
    pub qualified_counts: HashMap<String, usize>,
    /// O(1) lookup by `Type::method` or `module::fn` suffix when unambiguous across the workspace.
    pub by_tail2: HashMap<String, FunctionSummary>,
    pub tail2_counts: HashMap<String, usize>,
    pub by_short_name: HashMap<String, FunctionSummary>,
    pub short_name_counts: HashMap<String, usize>,
    pub builtins: HashMap<String, FunctionSummary>,
}

fn qualified_tail2(qname: &str) -> Option<String> {
    let mut parts = qname.rsplit("::");
    let last = parts.next()?;
    let prev = parts.next()?;
    Some(format!("{prev}::{last}"))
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
            | "take"
            | "status"
            | "header"
            | "headers"
            | "body"
            | "uri"
            | "method"
            | "path"
            | "scheme"
            | "host"
            | "port"
            | "find"
            | "filter"
            | "skip"
            | "zip"
            | "chain"
            | "collect"
            | "iter"
            | "into_iter"
            | "iter_mut"
            | "drain"
            | "retain"
            | "truncate"
            | "reserve"
            | "contains"
            | "starts_with"
            | "ends_with"
            | "strip_prefix"
            | "strip_suffix"
            | "trim"
            | "replace"
            | "as_str"
            | "as_bytes"
            | "as_slice"
            | "as_ptr"
            | "to_vec"
            | "to_bytes"
            | "into_bytes"
            | "to_owned"
            | "into_inner"
            | "into_parts"
            | "from_parts"
            | "send_request"
            | "builder"
            | "timeout"
            | "lock"
            | "try_lock"
            | "spawn"
            | "abort"
            | "cancel"
            | "notify"
            | "wait"
            | "sleep"
            | "now"
            | "elapsed"
            | "context"
            | "with_context"
            | "map_err"
            | "map_or"
            | "unwrap_or"
            | "unwrap_or_else"
            | "unwrap_or_default"
            | "ok"
            | "err"
            | "first"
            | "last"
            | "count"
            | "any"
            | "all"
            | "fold"
            | "for_each"
            | "flat_map"
            | "filter_map"
            | "inspect"
            | "peek"
            | "rev"
            | "enumerate"
            | "copied"
            | "cloned"
    )
}

impl WorkspaceSummaries {
    /// Strict signature-compatible lookup for interprocedural parameter-to-sink propagation.
    /// Prevents method calls (`builder.status(x)`) from matching free functions (`fn status(x)`)
    /// and prevents mismatched arities from mapping arguments into wrong parameter slots.
    ///
    /// Note: Under our unified slot model, methods with `&self` include `"self"` at `params[0]`
    /// and method calls (`recv.m(a)`) include the receiver at `arg_slots[0]`, matching UFCS
    /// (`Type::m(&recv, a)`) identically with `arg_count == sum.param_count`.
    pub fn lookup_call(
        &self,
        callee: &str,
        is_method_call: bool,
        arg_count: usize,
    ) -> Option<&FunctionSummary> {
        let sum = self.lookup(callee)?;
        if is_method_call {
            if !sum.has_self || arg_count != sum.param_count {
                return None;
            }
        } else if callee.contains("::") {
            // Qualified call `Type::assoc(a, b)` or UFCS `Type::method(&self, a, b)`
            if arg_count != sum.param_count {
                return None;
            }
        } else if sum.has_self || arg_count != sum.param_count {
            return None;
        }
        Some(sum)
    }

    pub fn lookup(&self, callee: &str) -> Option<&FunctionSummary> {
        if let Some(s) = self.builtins.get(callee) {
            return Some(s);
        }
        let short = callee.rsplit("::").next().unwrap_or(callee);
        if callee.contains("::") {
            let first = callee.split("::").next().unwrap_or("");
            if matches!(
                first,
                "std"
                    | "core"
                    | "alloc"
                    | "Vec"
                    | "String"
                    | "Bytes"
                    | "BytesMut"
                    | "Option"
                    | "Result"
                    | "Box"
                    | "Arc"
                    | "Rc"
                    | "Path"
                    | "PathBuf"
                    | "Mutex"
                    | "RwLock"
                    | "HashMap"
                    | "BTreeMap"
            ) {
                return None;
            }
            if let Some(s) = self.by_qualified_name.get(callee) {
                return Some(s);
            }
            if let Some(tail2) = qualified_tail2(callee) {
                let t2_count = self.tail2_counts.get(&tail2).copied().unwrap_or(0);
                if t2_count == 1 {
                    if let Some(s) = self.by_tail2.get(&tail2) {
                        return Some(s);
                    }
                } else if t2_count > 1 {
                    return None;
                }
            }
            // Still resolve builtin sanitizers like `ammonia::clean` / `html_escape::encode_text`
            if let Some(s) = self.builtins.get(short) {
                return Some(s);
            }
            // External crate qualified calls (e.g. `actix_web::body::to_bytes`, `serde_json::from_str`)
            // must NEVER fall through to an unrelated workspace function via unqualified short name.
            // Only intra-crate relative prefixes (`crate::`, `self::`, `super::`) may fall back.
            if !matches!(first, "crate" | "self" | "super") {
                return None;
            }
        }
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
        self.by_short_name.get(short)
    }

    pub fn compute(program: &ProgramIr) -> Self {
        Self::compute_with(program, RuleRegistry::builtin())
    }

    pub fn compute_with(program: &ProgramIr, registry: &RuleRegistry) -> Self {
        let mut builtins: HashMap<String, FunctionSummary> = HashMap::new();
        seed_builtin_summaries(&mut builtins);

        let funcs: Vec<&FunctionIr> = program.functions.iter().filter(|f| !f.is_test).collect();
        let mut short_name_counts: HashMap<String, usize> = HashMap::new();
        let mut tail2_counts: HashMap<String, usize> = HashMap::new();
        let mut qualified_counts: HashMap<String, usize> = HashMap::new();

        for f in &funcs {
            *short_name_counts.entry(f.name.clone()).or_insert(0) += 1;
            if f.qualified_name.contains("::") {
                *qualified_counts.entry(f.qualified_name.clone()).or_insert(0) += 1;
            }
            if let Some(t2) = qualified_tail2(&f.qualified_name) {
                *tail2_counts.entry(t2).or_insert(0) += 1;
            }
        }

        // Collect reverse caller index and fast static interest flags so trivial functions skip CFG/lattice work
        let mut callers_by_key: HashMap<String, Vec<usize>> = HashMap::new();
        let mut fn_callees: Vec<Vec<String>> = Vec::with_capacity(funcs.len());
        let mut fn_has_local_sink: Vec<bool> = Vec::with_capacity(funcs.len());
        let mut fn_has_local_guard_or_san: Vec<bool> = Vec::with_capacity(funcs.len());
        let mut fn_has_selective_return: Vec<bool> = Vec::with_capacity(funcs.len());

        for (i, f) in funcs.iter().enumerate() {
            let mut callees = Vec::new();
            let mut has_sink = false;
            let mut has_guard_or_san = f.has_auth_extractor;
            let mut has_return = false;
            let mut dataflow_roots: HashSet<&str> = HashSet::new();
            for (_, _, edge) in &f.edges {
                if let EdgeKind::RefineTrue(facts) | EdgeKind::RefineFalse(facts) = edge {
                    if !facts.is_empty() {
                        has_guard_or_san = true;
                        break;
                    }
                }
            }
            for b in &f.blocks {
                for s in &b.stmts {
                    match s {
                        IrStmt::Call { callee, .. } => {
                            callees.push(callee.clone());
                        }
                        IrStmt::Assign {
                            rhs_vars,
                            callee,
                            sanitizes,
                            ..
                        } => {
                            for rv in rhs_vars {
                                dataflow_roots.insert(rv.split('.').next().unwrap_or(rv));
                            }
                            if !sanitizes.is_empty() {
                                has_guard_or_san = true;
                            }
                            if let Some(c) = callee {
                                callees.push(c.clone());
                            }
                        }
                        IrStmt::Return { vars, .. } => {
                            has_return = true;
                            for rv in vars {
                                dataflow_roots.insert(rv.split('.').next().unwrap_or(rv));
                            }
                        }
                        IrStmt::Guard { .. } => {
                            has_guard_or_san = true;
                        }
                        IrStmt::Sink {
                            rule,
                            statically_safe_reason: None,
                            ..
                        } if !rule.required_taint().is_empty()
                            && !matches!(rule, RuleId::RemotePanicDos) =>
                        {
                            has_sink = true;
                        }
                        _ => {}
                    }
                }
            }
            let selective_ret = has_return
                && f.params.len() >= 2
                && f.params.len() <= 8
                && f.blocks.len() <= 48
                && f.params
                    .iter()
                    .any(|p| !dataflow_roots.contains(p.as_str()));
            for c in &callees {
                if c.contains("::") {
                    if qualified_counts.get(c).copied().unwrap_or(0) == 1 {
                        callers_by_key.entry(c.clone()).or_default().push(i);
                    }
                    if let Some(t2) = qualified_tail2(c) {
                        if tail2_counts.get(&t2).copied().unwrap_or(0) == 1 {
                            callers_by_key.entry(t2).or_default().push(i);
                        }
                    }
                    let first = c.split("::").next().unwrap_or("");
                    if matches!(first, "crate" | "self" | "super") {
                        let short = c.rsplit("::").next().unwrap_or(c);
                        if !is_ambiguous_short_name(short)
                            && short_name_counts.get(short).copied().unwrap_or(0) == 1
                        {
                            callers_by_key.entry(short.to_string()).or_default().push(i);
                        }
                    }
                } else if !is_ambiguous_short_name(c)
                    && short_name_counts.get(c).copied().unwrap_or(0) == 1
                {
                    callers_by_key.entry(c.clone()).or_default().push(i);
                }
            }
            fn_callees.push(callees);
            fn_has_local_sink.push(has_sink);
            fn_has_local_guard_or_san.push(has_guard_or_san);
            fn_has_selective_return.push(selective_ret);
        }

        let mut summaries = Self {
            by_qualified_name: HashMap::with_capacity(qualified_counts.len() * 2),
            qualified_counts: qualified_counts.clone(),
            by_tail2: HashMap::with_capacity(tail2_counts.len() * 2),
            tail2_counts: tail2_counts.clone(),
            by_short_name: HashMap::with_capacity(funcs.len()),
            short_name_counts: short_name_counts.clone(),
            builtins,
        };

        // Pass 1: Seed structural & name-based baseline summaries (indexed O(1) by `idx`)
        let mut by_fn_idx: Vec<FunctionSummary> = Vec::with_capacity(funcs.len());
        for f in &funcs {
            let sum = seed_name_summary(f, registry);
            by_fn_idx.push(sum.clone());
            summaries.insert_summary(f, sum, &short_name_counts, &tail2_counts, &qualified_counts);
        }

        // Pass 2: Parallel worklist fixpoint over the workspace call graph (up to 8 rounds -> up to 8 hops!)
        // Only enqueue functions that have local sinks/guards/sanitizers or call an interesting callee.
        let mut dirty: Vec<usize> = (0..funcs.len())
            .filter(|&idx| {
                fn_has_local_sink[idx]
                    || fn_has_local_guard_or_san[idx]
                    || fn_has_selective_return[idx]
                    || fn_callees[idx].iter().any(|c| {
                        summaries.lookup(c).is_some_and(|cs| {
                            cs.establishes_auth
                                || cs.establishes_csrf
                                || !cs.sanitizes_return.is_empty()
                                || !cs.sanitizes_params.is_empty()
                                || !cs.param_sinks.is_empty()
                        })
                    })
            })
            .collect();
        let n_threads = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(4);
        for round in 0..8 {
            if dirty.is_empty() {
                break;
            }
            let eval_one = |idx: usize, summaries_ref: &Self, prev_ref: &[FunctionSummary]| -> Option<(usize, FunctionSummary)> {
                let f = funcs[idx];
                let before = &prev_ref[idx];

                let cfg = FunctionCfg::build(f);
                let mut next = summarize_function_lattice(
                    f,
                    &cfg,
                    summaries_ref,
                    registry,
                    fn_has_local_sink[idx],
                    &fn_callees[idx],
                );

                // Monotone union with previous summary for auth/csrf/secret/sanitizers
                next.establishes_auth |= before.establishes_auth;
                next.establishes_csrf |= before.establishes_csrf;
                next.returns_secret |= before.returns_secret;
                next.sanitizes_return = next.sanitizes_return.union(before.sanitizes_return);
                if next.return_proof_basis.is_none() {
                    next.return_proof_basis = before.return_proof_basis.clone();
                }

                if &next != before {
                    Some((idx, next))
                } else {
                    None
                }
            };

            let updates: Vec<(usize, FunctionSummary)> = if n_threads <= 1 || dirty.len() < 32 {
                dirty
                    .iter()
                    .filter_map(|&idx| eval_one(idx, &summaries, &by_fn_idx))
                    .collect()
            } else {
                let workers = n_threads.min(dirty.len());
                let chunk_size = dirty.len().div_ceil(workers);
                let mut parts: Vec<Vec<(usize, FunctionSummary)>> = Vec::with_capacity(workers);
                std::thread::scope(|scope| {
                    let mut handles = Vec::new();
                    let summaries_ref = &summaries;
                    let prev_ref = &by_fn_idx;
                    let eval_ref = &eval_one;
                    for chunk in dirty.chunks(chunk_size) {
                        handles.push(scope.spawn(move || {
                            chunk
                                .iter()
                                .filter_map(|&idx| eval_ref(idx, summaries_ref, prev_ref))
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

            if updates.is_empty() && round > 0 {
                break;
            }

            let mut next_dirty_set: HashSet<usize> = HashSet::new();
            for (idx, sum) in updates {
                let f = funcs[idx];
                by_fn_idx[idx] = sum.clone();
                summaries.insert_summary(f, sum, &short_name_counts, &tail2_counts, &qualified_counts);
                if f.qualified_name.contains("::")
                    && qualified_counts.get(&f.qualified_name).copied().unwrap_or(0) == 1
                {
                    if let Some(callers) = callers_by_key.get(&f.qualified_name) {
                        for &cidx in callers {
                            next_dirty_set.insert(cidx);
                        }
                    }
                }
                if !is_ambiguous_short_name(&f.name)
                    && short_name_counts.get(&f.name).copied().unwrap_or(0) == 1
                {
                    if let Some(callers) = callers_by_key.get(&f.name) {
                        for &cidx in callers {
                            next_dirty_set.insert(cidx);
                        }
                    }
                }
                if let Some(t2) = qualified_tail2(&f.qualified_name) {
                    if tail2_counts.get(&t2).copied().unwrap_or(0) == 1 {
                        if let Some(callers) = callers_by_key.get(&t2) {
                            for &cidx in callers {
                                next_dirty_set.insert(cidx);
                            }
                        }
                    }
                }
            }

            dirty = next_dirty_set.into_iter().collect();
            dirty.sort_unstable();
        }

        summaries
    }

    fn insert_summary(
        &mut self,
        f: &FunctionIr,
        sum: FunctionSummary,
        short_name_counts: &HashMap<String, usize>,
        tail2_counts: &HashMap<String, usize>,
        qualified_counts: &HashMap<String, usize>,
    ) {
        if f.qualified_name.contains("::")
            && qualified_counts.get(&f.qualified_name).copied().unwrap_or(0) == 1
        {
            self.by_qualified_name
                .insert(f.qualified_name.clone(), sum.clone());
        }
        if let Some(t2) = qualified_tail2(&f.qualified_name) {
            if tail2_counts.get(&t2).copied().unwrap_or(0) == 1 {
                self.by_tail2.insert(t2, sum.clone());
            }
        }
        if short_name_counts.get(&f.name).copied().unwrap_or(0) == 1
            && !is_ambiguous_short_name(&f.name)
        {
            self.by_short_name.insert(f.name.clone(), sum);
        }
    }
}

fn seed_name_summary(f: &FunctionIr, registry: &RuleRegistry) -> FunctionSummary {
    let lower = f.name.to_ascii_lowercase();
    let mut sum = FunctionSummary {
        has_self: f.has_self,
        param_count: f.params.len(),
        ..FunctionSummary::default()
    };

    if registry.is_auth_function(&lower) {
        sum.establishes_auth = true;
    }
    if registry.is_csrf_function(&lower) {
        sum.establishes_csrf = true;
    }

    let is_hmac_meta = lower.ends_with("_alg")
        || lower.ends_with("_algorithm")
        || lower.ends_with("_name")
        || lower.ends_with("_len")
        || lower.ends_with("_size");
    if lower.contains("sha256")
        || (lower.contains("hmac") && !is_hmac_meta)
        || lower.starts_with("sign_")
        || lower.contains("_sign_")
        || lower.contains("hash_password")
        || lower.contains("random_hex")
    {
        sum.returns_secret = true;
        sum.sanitizes_return = TaintMask::ALL_INPUT;
        sum.return_proof_basis = Some("cryptographic digest/MAC output".into());
    }

    if lower.contains("safe_return") || lower.contains("validate_redirect") {
        sum.sanitizes_return = sum.sanitizes_return.union(TaintMask::REDIRECT);
        sum.return_proof_basis = Some("relative-path redirect validator".into());
    }
    if lower.contains("validate_siem")
        || lower.contains("validate_origin")
        || lower.contains("validate_url")
        || lower.contains("is_globally_routable")
        || lower.contains("is_allowed_egress")
    {
        sum.sanitizes_return = sum.sanitizes_return.union(TaintMask::SSRF);
        sum.return_proof_basis = Some("SSRF egress validator".into());
    }
    if lower.contains("canonicalize") || lower.contains("safe_path") || lower.contains("sanitize_path")
    {
        sum.sanitizes_return = sum.sanitizes_return.union(TaintMask::PATH);
        sum.return_proof_basis = Some("path containment validator".into());
    }
    if lower.contains("truncate_utf8") || lower.contains("safe_slice") {
        sum.sanitizes_return = sum.sanitizes_return.union(TaintMask::PANIC);
    }
    if lower.contains("escape_html")
        || lower.contains("html_escape")
        || lower.contains("sanitize_html")
        || lower.contains("ammonia")
    {
        sum.sanitizes_return = sum.sanitizes_return.union(TaintMask::XSS);
        sum.return_proof_basis = Some("HTML escaping sanitizer".into());
    }
    if lower.contains("regex_escape") || lower.contains("escape_regex") {
        sum.sanitizes_return = sum.sanitizes_return.union(TaintMask::REGEX);
        sum.return_proof_basis = Some("regex metacharacter escaper".into());
    }
    if lower.contains("sanitize_header") || lower.contains("sanitize_filename") {
        sum.sanitizes_return = sum.sanitizes_return.union(TaintMask::HEADER);
        sum.return_proof_basis = Some("header/filename sanitizer".into());
    }
    if lower.contains("enclosed_name") || lower.contains("safe_extract") {
        sum.sanitizes_return = sum
            .sanitizes_return
            .union(TaintMask::ZIP.union(TaintMask::PATH));
        sum.return_proof_basis = Some("archive containment extractor".into());
    }

    sum
}

/// Primitive numeric/boolean parameters cannot carry string/path/SQL/shell injection payloads;
/// they can only trigger allocation, panic, sleep, token-budget or unsafe-memory bounds bugs.
fn initial_param_taint_mask(ty_str: Option<&str>) -> TaintMask {
    let Some(raw) = ty_str else {
        return TaintMask::ALL_INPUT;
    };
    let trimmed = raw
        .trim_start_matches('&')
        .trim_start_matches("mut ")
        .trim();
    let inner = trimmed
        .strip_prefix("Option<")
        .and_then(|s| s.strip_suffix('>'))
        .unwrap_or(trimmed);
    let base = inner.rsplit("::").next().unwrap_or(inner);
    if matches!(
        base,
        "Uuid"
    ) {
        return TaintMask::PANIC;
    }
    if base == "PathAndQuery" {
        return TaintMask::ALL_INPUT
            .difference(TaintMask::SSRF)
            .difference(TaintMask::WS_URL)
            .difference(TaintMask::DNS);
    }
    if matches!(
        base,
        "u8" | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
            | "f32"
            | "f64"
            | "bool"
            | "NonZeroU8"
            | "NonZeroU16"
            | "NonZeroU32"
            | "NonZeroU64"
            | "NonZeroUsize"
            | "NonZeroI32"
            | "NonZeroI64"
            | "Duration"
    ) {
        TaintMask::ALLOC
            .union(TaintMask::PANIC)
            .union(TaintMask::UNSAFE_MEM)
            .union(TaintMask::SLEEP)
            .union(TaintMask::TOKENS)
    } else {
        TaintMask::ALL_INPUT
    }
}

/// Runs path-sensitive lattice analysis on `f` using the current `summaries` snapshot to infer:
/// - Auth/CSRF dominance
/// - Cross-function sanitizer return proofs (`sanitizes_return` + `return_proof_basis`)
/// - In-place checked-call parameter sanitization (`sanitizes_params`)
/// - Multi-hop, field-aware, signature-checked `param_sinks`
fn summarize_function_lattice(
    f: &FunctionIr,
    cfg: &FunctionCfg,
    summaries: &WorkspaceSummaries,
    registry: &RuleRegistry,
    has_local_sink: bool,
    callees: &[String],
) -> FunctionSummary {
    let mut sum = seed_name_summary(f, registry);

    // Quick check for auth/csrf facts in blocks or edges
    for b in &f.blocks {
        if !cfg.is_reachable(b.id) {
            continue;
        }
        for s in &b.stmts {
            if let IrStmt::Guard { fact, .. } = s {
                if fact.establishes_auth {
                    sum.establishes_auth = true;
                }
                if fact.establishes_csrf {
                    sum.establishes_csrf = true;
                }
            }
        }
    }
    for (_, _, edge) in &f.edges {
        if let EdgeKind::RefineTrue(facts) | EdgeKind::RefineFalse(facts) = edge {
            for fact in facts {
                if fact.establishes_auth {
                    sum.establishes_auth = true;
                }
                if fact.establishes_csrf {
                    sum.establishes_csrf = true;
                }
            }
        }
    }

    // Seed all parameters with ALL_INPUT to measure exact return sanitization & checked-param proofs
    let mut seed_all = AbstractState::entry_for(f);
    for p in &f.params {
        seed_all.vars.insert(
            p.clone(),
            AbstractVar {
                taint: TaintMask::ALL_INPUT,
                ..AbstractVar::default()
            },
        );
    }
    let sol_all = solve_function_lattice_with_seed_opts(f, cfg, summaries, seed_all, false);

    let mut saw_value_return = false;
    let mut joined_ret_taint = TaintMask::EMPTY;
    let mut common_ret_guards: Option<Vec<String>> = None;

    let mut saw_normal_exit = false;
    let mut joined_param_taint: Vec<TaintMask> = vec![TaintMask::EMPTY; f.params.len()];
    let mut common_param_guards: Vec<Option<Vec<String>>> = vec![None; f.params.len()];

    for b in &f.blocks {
        if !cfg.is_reachable(b.id) {
            continue;
        }
        let Some(mut st) = sol_all.in_states.get(&b.id).cloned() else {
            continue;
        };
        let mut block_had_return = false;
        for stmt in &b.stmts {
            if let IrStmt::Return { vars, .. } = stmt {
                block_had_return = true;
                if st.auth_established {
                    sum.establishes_auth = true;
                }
                if st.csrf_established {
                    sum.establishes_csrf = true;
                }
                if !vars.is_empty() {
                    saw_value_return = true;
                    let mut stmt_taint = TaintMask::EMPTY;
                    let mut stmt_guards: Vec<String> = Vec::new();
                    for v in vars {
                        if let Some(av) = st.resolve_var_for_sink(v) {
                            stmt_taint = stmt_taint.union(av.taint);
                            for g in av.applied_guards {
                                if !stmt_guards.contains(&g) {
                                    stmt_guards.push(g);
                                }
                            }
                        }
                    }
                    joined_ret_taint = joined_ret_taint.union(stmt_taint);
                    common_ret_guards = Some(match common_ret_guards {
                        None => stmt_guards,
                        Some(prev) => prev
                            .into_iter()
                            .filter(|g| stmt_guards.contains(g))
                            .collect(),
                    });
                }

                // Track per-parameter sanitization at every normal (non-Err) return point
                saw_normal_exit = true;
                for (pidx, pname) in f.params.iter().enumerate() {
                    let av = st.resolve_var(pname).unwrap_or_default();
                    joined_param_taint[pidx] = joined_param_taint[pidx].union(av.taint);
                    common_param_guards[pidx] = Some(match common_param_guards[pidx].take() {
                        None => av.applied_guards,
                        Some(prev) => prev
                            .into_iter()
                            .filter(|g| av.applied_guards.contains(g))
                            .collect(),
                    });
                }
            }
            st.apply_stmt_opts(stmt, summaries, false);
        }

        // Also capture fallthrough normal exits (functions ending with unit `Ok(())` or no explicit return)
        let is_fallthrough_exit = !b.terminates && cfg.successors(b.id).is_empty();
        if is_fallthrough_exit && !block_had_return {
            if st.auth_established {
                sum.establishes_auth = true;
            }
            if st.csrf_established {
                sum.establishes_csrf = true;
            }
            saw_normal_exit = true;
            for (pidx, pname) in f.params.iter().enumerate() {
                let av = st.resolve_var(pname).unwrap_or_default();
                joined_param_taint[pidx] = joined_param_taint[pidx].union(av.taint);
                common_param_guards[pidx] = Some(match common_param_guards[pidx].take() {
                    None => av.applied_guards,
                    Some(prev) => prev
                        .into_iter()
                        .filter(|g| av.applied_guards.contains(g))
                        .collect(),
                });
            }
        }
    }

    // Derive exact return sanitization proof when all reachable value-returning paths eliminate taint
    if saw_value_return && !f.params.is_empty() {
        let cleared = TaintMask::ALL_INPUT.difference(joined_ret_taint);
        if !cleared.is_empty() {
            sum.sanitizes_return = sum.sanitizes_return.union(cleared);
            if let Some(guards) = common_ret_guards {
                if !guards.is_empty() {
                    sum.return_proof_basis = Some(guards.join(", "));
                } else if sum.return_proof_basis.is_none() {
                    sum.return_proof_basis = Some("interprocedural sanitizer return proof".into());
                }
            }
        }
        if joined_ret_taint.is_empty() {
            sum.param_flows_to_return = false;
            sum.return_param_mask = Some(0);
        } else if f.params.len() >= 2 && f.params.len() <= 8 && f.blocks.len() <= 48 {
            let mut mask: u64 = 0;
            for (pidx, pname) in f.params.iter().enumerate() {
                let mut p_seed = AbstractState::entry_for(f);
                p_seed.vars.insert(
                    pname.clone(),
                    AbstractVar {
                        taint: TaintMask::ALL_INPUT,
                        ..AbstractVar::default()
                    },
                );
                let p_sol = solve_function_lattice_with_seed_opts(f, cfg, summaries, p_seed, false);
                if ret_vars_receive_taint(f, cfg, &p_sol, summaries) {
                    mask |= 1u64 << pidx;
                }
            }
            sum.return_param_mask = Some(mask);
        }
    }

    // Derive per-parameter in-place validation summaries (for `check_path(&p)?;` validators)
    if saw_normal_exit && !f.params.is_empty() {
        for pidx in 0..f.params.len() {
            let cleared = TaintMask::ALL_INPUT.difference(joined_param_taint[pidx]);
            if !cleared.is_empty() {
                let reason = common_param_guards[pidx]
                    .as_ref()
                    .filter(|g| !g.is_empty())
                    .map(|g| g.join(", "))
                    .unwrap_or_else(|| format!("validated in `{}`", f.name));
                sum.sanitizes_params.push(ParamSanitizeSummary {
                    param_index: pidx,
                    clears: cleared,
                    reason,
                });
            }
        }
    }

    // Multi-hop, field-aware parameter-to-sink inference (only when `f` has local sinks or calls
    // a callee with known `param_sinks` AND `sol_all` proves at least one sink is parameter-reachable!)
    if !f.is_handler_like && !f.params.is_empty() {
        let calls_sink_helper = callees.iter().any(|c| {
            summaries
                .lookup(c)
                .is_some_and(|cs| !cs.param_sinks.is_empty())
        });
        if (has_local_sink || calls_sink_helper)
            && sol_all_reaches_any_sink(f, cfg, &sol_all, summaries)
        {
            sum.param_sinks = infer_param_sinks_lattice(f, cfg, summaries);
        }
    }

    sum
}

/// Returns true iff any reachable `IrStmt::Return` in `f` receives non-empty taint under `sol`.
fn ret_vars_receive_taint(
    f: &FunctionIr,
    cfg: &FunctionCfg,
    sol: &crate::lattice::LatticeSolution,
    summaries: &WorkspaceSummaries,
) -> bool {
    for b in &f.blocks {
        if !cfg.is_reachable(b.id) {
            continue;
        }
        let Some(mut st) = sol.in_states.get(&b.id).cloned() else {
            continue;
        };
        for stmt in &b.stmts {
            if let IrStmt::Return { vars, .. } = stmt {
                for v in vars {
                    if st
                        .resolve_var_for_sink(v)
                        .is_some_and(|av| !av.taint.is_empty())
                    {
                        return true;
                    }
                }
            }
            st.apply_stmt_opts(stmt, summaries, false);
        }
    }
    false
}

/// Fast soundness-preserving pre-filter: if tainting ALL parameters simultaneously in `sol_all`
/// cannot reach any unguarded sink or sink-bearing callee, no individual parameter can either.
fn sol_all_reaches_any_sink(
    f: &FunctionIr,
    cfg: &FunctionCfg,
    sol_all: &crate::lattice::LatticeSolution,
    summaries: &WorkspaceSummaries,
) -> bool {
    for b in &f.blocks {
        if !cfg.is_reachable(b.id) {
            continue;
        }
        let Some(mut st) = sol_all.in_states.get(&b.id).cloned() else {
            continue;
        };
        for (stmt_idx, stmt) in b.stmts.iter().enumerate() {
            match stmt {
                IrStmt::Sink {
                    rule,
                    sink_name,
                    arg_vars,
                    statically_safe_reason: None,
                    ..
                } => {
                    let req = rule.required_taint();
                    if !req.is_empty()
                        && !matches!(rule, RuleId::RemotePanicDos)
                        && !(matches!(rule, RuleId::PathTraversal | RuleId::ZipSlipTraversal)
                            && path_prep_sink_is_post_guarded(f, cfg, b.id, stmt_idx, sink_name))
                        && arg_vars.iter().any(|av| {
                            st.resolve_var_for_sink(av)
                                .is_some_and(|v| v.taint.intersects(req))
                        })
                    {
                        return true;
                    }
                }
                IrStmt::Call {
                    callee,
                    args,
                    arg_slots,
                    is_method_call,
                    ..
                } => {
                    let short = callee.rsplit("::").next().unwrap_or(callee);
                    if short != f.name {
                        let arg_count = if !arg_slots.is_empty() || args.is_empty() {
                            arg_slots.len()
                        } else {
                            args.len()
                        };
                        if let Some(csum) =
                            summaries.lookup_call(callee, *is_method_call, arg_count)
                        {
                            for ps in &csum.param_sinks {
                                let req = ps.rule.required_taint();
                                let fallback_slot: Vec<String>;
                                let slot_vars: &[String] =
                                    if !arg_slots.is_empty() || args.is_empty() {
                                        let Some(sv) = arg_slots.get(ps.param_index) else {
                                            continue;
                                        };
                                        sv.as_slice()
                                    } else {
                                        let Some(raw) = args.get(ps.param_index) else {
                                            continue;
                                        };
                                        fallback_slot = split_arg_slot(raw)
                                            .map(String::from)
                                            .collect();
                                        fallback_slot.as_slice()
                                    };
                                for passed_var in slot_vars {
                                    let resolved = match &ps.param_field {
                                        Some(fld) => {
                                            st.resolve_var(&format!("{passed_var}.{fld}"))
                                        }
                                        None => st.resolve_var_for_sink(passed_var),
                                    };
                                    if resolved.is_some_and(|v| v.taint.intersects(req)) {
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
            st.apply_stmt_opts(stmt, summaries, false);
        }
    }
    false
}

/// Scans `f` to determine whether parameter `param` is only accessed through specific struct/tuple
/// fields (`param.sql`, `param.0`) vs passed/read as a whole value.
fn discover_param_fields(f: &FunctionIr, param: &str) -> (bool, Vec<String>) {
    let prefix = format!("{param}.");
    let mut used_whole = false;
    let mut fields: BTreeSet<String> = BTreeSet::new();

    let mut inspect_var = |v: &str| {
        if v == param {
            used_whole = true;
        } else if let Some(rest) = v.strip_prefix(&prefix) {
            if let Some(first_field) = rest.split('.').next() {
                if !first_field.is_empty() {
                    fields.insert(first_field.to_string());
                }
            }
        }
    };

    for b in &f.blocks {
        for stmt in &b.stmts {
            match stmt {
                IrStmt::Assign { rhs_vars, .. } => {
                    for rv in rhs_vars {
                        inspect_var(rv);
                    }
                }
                IrStmt::Sink { arg_vars, .. } => {
                    for av in arg_vars {
                        inspect_var(av);
                    }
                }
                IrStmt::Call {
                    args, arg_slots, ..
                } => {
                    if !arg_slots.is_empty() {
                        for slot in arg_slots {
                            for av in slot {
                                inspect_var(av);
                            }
                        }
                    } else {
                        for slot in args {
                            for av in split_arg_slot(slot) {
                                inspect_var(av);
                            }
                        }
                    }
                }
                IrStmt::Return { vars, .. } => {
                    for rv in vars {
                        inspect_var(rv);
                    }
                }
                _ => {}
            }
        }
    }

    (used_whole, fields.into_iter().take(8).collect())
}

/// Exact lattice-backed per-parameter (and per-field) sink reachability analysis.
/// Propagates taint through local assignments, combinators, closures, struct/tuple fields,
/// dominating guards and multi-hop (2-8 hops) signature-checked callee summaries.
fn infer_param_sinks_lattice(
    f: &FunctionIr,
    cfg: &FunctionCfg,
    summaries: &WorkspaceSummaries,
) -> Vec<ParamSinkSummary> {
    let mut out: Vec<ParamSinkSummary> = Vec::new();
    let mut dedup_keys: HashSet<(usize, Option<String>, RuleId, String, usize)> = HashSet::new();

    for (pidx, pname) in f.params.iter().enumerate() {
        let init_mask = initial_param_taint_mask(f.param_types.get(pidx).map(String::as_str));
        let (used_whole, fields) = discover_param_fields(f, pname);
        if !used_whole && fields.is_empty() {
            continue;
        }
        let seeds: Vec<(Option<String>, String)> =
            if !used_whole && !fields.is_empty() && f.blocks.len() <= 80 {
                fields
                    .into_iter()
                    .map(|fld| {
                        let qualified = format!("{pname}.{fld}");
                        (Some(fld), qualified)
                    })
                    .collect()
            } else {
                vec![(None, pname.clone())]
            };

        for (param_field, seed_var) in seeds {
            let mut seed_state = AbstractState::entry_for(f);
            seed_state.vars.insert(
                seed_var,
                AbstractVar {
                    taint: init_mask,
                    ..AbstractVar::default()
                },
            );
            let sol = solve_function_lattice_with_seed_opts(f, cfg, summaries, seed_state, false);

            for b in &f.blocks {
                if !cfg.is_reachable(b.id) {
                    continue;
                }
                let Some(mut st) = sol.in_states.get(&b.id).cloned() else {
                    continue;
                };
                for (stmt_idx, stmt) in b.stmts.iter().enumerate() {
                    match stmt {
                        IrStmt::Sink {
                            rule,
                            sink_name,
                            arg_vars,
                            statically_safe_reason: None,
                            span,
                        } => {
                            let req = rule.required_taint();
                            if req.is_empty() || matches!(rule, RuleId::RemotePanicDos) {
                                st.apply_stmt_opts(stmt, summaries, false);
                                continue;
                            }
                            if matches!(rule, RuleId::PathTraversal | RuleId::ZipSlipTraversal)
                                && path_prep_sink_is_post_guarded(f, cfg, b.id, stmt_idx, sink_name)
                            {
                                st.apply_stmt_opts(stmt, summaries, false);
                                continue;
                            }
                            let tainted = arg_vars.iter().any(|av| {
                                st.resolve_var_for_sink(av)
                                    .is_some_and(|v| v.taint.intersects(req))
                            });
                            if tainted && out.len() < 16 {
                                let key = (
                                    pidx,
                                    param_field.clone(),
                                    *rule,
                                    f.qualified_name.clone(),
                                    span.line,
                                );
                                if dedup_keys.insert(key) {
                                    out.push(ParamSinkSummary {
                                        param_index: pidx,
                                        param_name: pname.clone(),
                                        param_field: param_field.clone(),
                                        rule: *rule,
                                        sink_name: sink_name.clone(),
                                        callee_fn: f.qualified_name.clone(),
                                        sink_span: span.clone(),
                                    });
                                }
                            }
                        }
                        IrStmt::Call {
                            callee,
                            args,
                            arg_slots,
                            is_method_call,
                            ..
                        } => {
                            let short = callee.rsplit("::").next().unwrap_or(callee);
                            if short != f.name {
                                let arg_count = if !arg_slots.is_empty() || args.is_empty() {
                                    arg_slots.len()
                                } else {
                                    args.len()
                                };
                                if let Some(csum) =
                                    summaries.lookup_call(callee, *is_method_call, arg_count)
                                {
                                    for ps in &csum.param_sinks {
                                        let req = ps.rule.required_taint();
                                        if req.is_empty() {
                                            continue;
                                        }
                                        let fallback_slot: Vec<String>;
                                        let slot_vars: &[String] =
                                            if !arg_slots.is_empty() || args.is_empty() {
                                                let Some(sv) = arg_slots.get(ps.param_index) else {
                                                    continue;
                                                };
                                                sv.as_slice()
                                            } else {
                                                let Some(raw) = args.get(ps.param_index) else {
                                                    continue;
                                                };
                                                fallback_slot = split_arg_slot(raw)
                                                    .map(String::from)
                                                    .collect();
                                                fallback_slot.as_slice()
                                            };
                                        let mut reached = false;
                                        for passed_var in slot_vars {
                                            let resolved = match &ps.param_field {
                                                Some(fld) => {
                                                    st.resolve_var(&format!("{passed_var}.{fld}"))
                                                }
                                                None => st.resolve_var_for_sink(passed_var),
                                            };
                                            if resolved.is_some_and(|v| v.taint.intersects(req)) {
                                                reached = true;
                                                break;
                                            }
                                        }
                                        if reached && out.len() < 16 {
                                            let key = (
                                                pidx,
                                                param_field.clone(),
                                                ps.rule,
                                                ps.callee_fn.clone(),
                                                ps.sink_span.line,
                                            );
                                            if dedup_keys.insert(key) {
                                                let hop_count = ps.sink_name.matches(" -> ").count();
                                                let chained_sink = if hop_count < 6 {
                                                    format!("{short} -> {}", ps.sink_name)
                                                } else {
                                                    ps.sink_name.clone()
                                                };
                                                out.push(ParamSinkSummary {
                                                    param_index: pidx,
                                                    param_name: pname.clone(),
                                                    param_field: param_field.clone(),
                                                    rule: ps.rule,
                                                    sink_name: chained_sink,
                                                    callee_fn: ps.callee_fn.clone(),
                                                    sink_span: ps.sink_span.clone(),
                                                });
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                    st.apply_stmt_opts(stmt, summaries, false);
                }
            }
        }
    }

    out
}

fn seed_builtin_summaries(map: &mut HashMap<String, FunctionSummary>) {
    let all_safe = FunctionSummary {
        has_self: false,
        param_count: 1,
        param_flows_to_return: false,
        return_param_mask: None,
        sanitizes_return: TaintMask::ALL_INPUT,
        return_proof_basis: Some("builtin strict parser/encoder".into()),
        sanitizes_params: Vec::new(),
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
