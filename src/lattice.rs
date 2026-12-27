//! Path-sensitive, field-sensitive monotone dataflow lattice (Kildall worklist fixed-point solver).
//!
//! Abstract domain per CFG program point:
//!   - `vars[x] = AbstractVar { taint: TaintMask, dynamic_format: bool, secret: bool, canonicalized: bool, container_alias: Option<String>, trace: Vec<TraceStep>, applied_guards: Vec<String> }`
//!   - Supports field-qualified symbolic paths (`req.sql`, `req.safe_table`, `pair.0`, `pair.1`)
//!     with sound parent-fallback resolution and sound merge-point joins.
//!   - `auth_established: bool` (must-analysis: intersects `&&` across join edges!)
//!   - `csrf_established: bool` (must-analysis: intersects `&&` across join edges!)
//!
//! Key soundness property:
//!   - Taint is a MAY-analysis (`⊔ = bitwise OR`): a variable is safe at a sink only if NO feasible path carries taint.
//!   - Auth/CSRF/canonicalization/guards are MUST-analyses (`⊓ = intersection`): valid at a merge only if EVERY feasible incoming path proves them.
//!   - Guard refinement edges (`RefineTrue` / `RefineFalse`) mathematically narrow taint on guarded branches (`T' = T \ G`).

use crate::cfg::FunctionCfg;
use crate::interproc::WorkspaceSummaries;
use crate::ir::{BlockId, EdgeKind, FunctionIr, GuardFact, IrStmt, SourceSpan, TaintMask};
use petgraph::visit::EdgeRef;
use serde::{Deserialize, Serialize};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TraceStep {
    pub kind: String,
    pub symbol: String,
    pub detail: String,
    pub span: SourceSpan,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct AbstractVar {
    pub taint: TaintMask,
    pub dynamic_format: bool,
    pub secret: bool,
    pub canonicalized: bool,
    pub container_alias: Option<String>,
    pub trace: Vec<TraceStep>,
    pub applied_guards: Vec<String>,
}

impl AbstractVar {
    pub fn join(&self, other: &Self) -> Self {
        let mut trace = if !self.taint.is_empty() {
            self.trace.clone()
        } else {
            other.trace.clone()
        };
        if trace.is_empty() && !other.trace.is_empty() {
            trace = other.trace.clone();
        }
        // Only guards present on BOTH incoming paths remain strictly valid at join points
        let applied_guards = if self.applied_guards.is_empty() || other.applied_guards.is_empty() {
            Vec::new()
        } else {
            self.applied_guards
                .iter()
                .filter(|g| other.applied_guards.contains(g))
                .cloned()
                .collect()
        };
        let container_alias = if self.container_alias == other.container_alias {
            self.container_alias.clone()
        } else {
            None
        };
        Self {
            taint: self.taint.union(other.taint),
            dynamic_format: self.dynamic_format || other.dynamic_format,
            secret: self.secret || other.secret,
            canonicalized: self.canonicalized && other.canonicalized,
            container_alias,
            trace,
            applied_guards,
        }
    }
}

/// Splits a positional argument slot encoded by the frontend (`"a|b"` -> `["a", "b"]`, `""` -> `[]`).
pub fn split_arg_slot(slot: &str) -> impl Iterator<Item = &str> {
    slot.split('|').filter(|s| !s.is_empty())
}

fn is_field_preserving_wrapper(callee: &str) -> bool {
    let short = callee.rsplit("::").next().unwrap_or(callee);
    matches!(
        short,
        "clone"
            | "to_owned"
            | "into"
            | "from"
            | "as_ref"
            | "as_mut"
            | "deref"
            | "deref_mut"
            | "lock"
            | "read"
            | "write"
            | "try_lock"
            | "try_read"
            | "try_write"
            | "borrow"
            | "borrow_mut"
            | "unwrap"
            | "expect"
            | "ok"
            | "context"
            | "with_context"
            | "map_err"
            | "ok_or"
            | "ok_or_else"
            | "Some"
            | "Ok"
    ) || matches!(
        callee,
        "Arc::new"
            | "std::sync::Arc::new"
            | "alloc::sync::Arc::new"
            | "Arc::clone"
            | "std::sync::Arc::clone"
            | "Rc::new"
            | "std::rc::Rc::new"
            | "Box::new"
            | "std::boxed::Box::new"
            | "Mutex::new"
            | "std::sync::Mutex::new"
            | "tokio::sync::Mutex::new"
            | "parking_lot::Mutex::new"
            | "RwLock::new"
            | "std::sync::RwLock::new"
            | "tokio::sync::RwLock::new"
            | "parking_lot::RwLock::new"
            | "RefCell::new"
            | "std::cell::RefCell::new"
            | "Some"
            | "Ok"
    )
}

fn is_lock_guard_callee(callee: &str) -> bool {
    let short = callee.rsplit("::").next().unwrap_or(callee);
    matches!(
        short,
        "lock" | "read" | "write" | "try_lock" | "try_read" | "try_write" | "borrow_mut"
    )
}

fn is_arc_clone_callee(callee: &str) -> bool {
    matches!(
        callee,
        "Arc::clone" | "std::sync::Arc::clone" | "alloc::sync::Arc::clone"
    )
}

fn is_canonicalize_callee(callee: &str) -> bool {
    let short = callee.rsplit("::").next().unwrap_or(callee);
    short == "canonicalize"
}

fn is_constant_time_eq_callee(callee: &str) -> bool {
    let short = callee.rsplit("::").next().unwrap_or(callee);
    matches!(
        short,
        "ct_eq" | "ct_ne" | "verify_slices_are_equal" | "verify_slice"
    )
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AbstractState {
    pub vars: BTreeMap<String, AbstractVar>,
    pub auth_established: bool,
    pub csrf_established: bool,
    pub auth_reasons: Vec<String>,
}

impl AbstractState {
    pub fn entry_for(func: &FunctionIr) -> Self {
        let mut auth_reasons = Vec::new();
        if func.has_auth_extractor {
            auth_reasons.push("typed auth extractor in handler signature".into());
        }
        Self {
            vars: BTreeMap::new(),
            auth_established: func.has_auth_extractor,
            csrf_established: false,
            auth_reasons,
        }
    }

    /// Returns true if any field-qualified entries (`"{base}.*"`) exist in this state.
    pub fn has_field_entries(&self, base: &str) -> bool {
        let prefix = format!("{base}.");
        self.vars
            .range(prefix.clone()..)
            .next()
            .is_some_and(|(k, _)| k.starts_with(&prefix))
    }

    /// Resolves `name` with field-sensitive exact lookup and parent-struct fallback.
    ///
    /// - If `req.safe_table` is explicitly tracked (e.g. from `let req = Req { sql: tainted, safe_table: "users" }`),
    ///   returns the exact entry for `req.safe_table` (untainted) without over-tainting from sibling fields.
    /// - If `q.email` is not explicitly tracked (e.g. `Query(q)` extractor), walks parent prefix `q`
    ///   and inherits `q`'s taint cleanly.
    pub fn resolve_var(&self, name: &str) -> Option<AbstractVar> {
        if let Some(v) = self.vars.get(name) {
            return Some(v.clone());
        }
        let mut cur = name;
        while let Some((parent, _)) = cur.rsplit_once('.') {
            if let Some(v) = self.vars.get(parent) {
                return Some(v.clone());
            }
            cur = parent;
        }
        None
    }

    /// Resolves `name` at a sink or dynamic formatting site:
    /// - If `name` is a field projection (e.g. `req.safe_table`), resolves ONLY that field (plus its nested subfields if any).
    /// - If `name` is a whole struct/tuple (`req`) that has tainted subfields (`req.sql`), aggregates its subfields
    ///   so passing an entire struct into `format!("{req:?}")` or a sink preserves soundness.
    pub fn resolve_var_for_sink(&self, name: &str) -> Option<AbstractVar> {
        let mut acc = self.resolve_var(name);
        let prefix = format!("{name}.");
        for (k, v) in self.vars.range(prefix.clone()..) {
            if !k.starts_with(&prefix) {
                break;
            }
            acc = Some(match acc {
                Some(prev) => prev.join(v),
                None => v.clone(),
            });
        }
        acc
    }

    fn collect_subfields(&self, base: &str) -> Vec<(String, AbstractVar)> {
        let prefix = format!("{base}.");
        self.vars
            .range(prefix.clone()..)
            .take_while(|(k, _)| k.starts_with(&prefix))
            .map(|(k, v)| (k[prefix.len()..].to_string(), v.clone()))
            .collect()
    }

    fn clear_subfields(&mut self, base: &str) {
        let prefix = format!("{base}.");
        let keys: Vec<String> = self
            .vars
            .range(prefix.clone()..)
            .take_while(|(k, _)| k.starts_with(&prefix))
            .map(|(k, _)| k.clone())
            .collect();
        for k in keys {
            self.vars.remove(&k);
        }
    }

    fn resolve_alias_root(&self, var: &str) -> String {
        let mut cur = var.to_string();
        for _ in 0..4 {
            if let Some(next) = self
                .vars
                .get(&cur)
                .and_then(|v| v.container_alias.as_ref())
            {
                if next == &cur {
                    break;
                }
                cur = next.clone();
            } else {
                break;
            }
        }
        cur
    }

    /// Join two reachable states at a CFG merge point:
    /// - Taint/secret: union (may-analysis), soundly reconciling field-qualified entries against parent bindings
    /// - Auth/CSRF/canonicalization/guards: intersection (must-analysis)
    pub fn join(&self, other: &Self) -> Self {
        if self == other {
            return self.clone();
        }
        let mut vars = BTreeMap::new();
        for (k, sv) in &self.vars {
            let merged = match other.vars.get(k) {
                Some(ov) => sv.join(ov),
                None => match other.resolve_var(k) {
                    Some(inherited) => sv.join(&inherited),
                    None => sv.clone(),
                },
            };
            vars.insert(k.clone(), merged);
        }
        for (k, ov) in &other.vars {
            if vars.contains_key(k) {
                continue;
            }
            let merged = match self.resolve_var(k) {
                Some(inherited) => inherited.join(ov),
                None => ov.clone(),
            };
            vars.insert(k.clone(), merged);
        }
        let auth_established = self.auth_established && other.auth_established;
        let csrf_established = self.csrf_established && other.csrf_established;
        let auth_reasons = if auth_established {
            if !self.auth_reasons.is_empty() {
                self.auth_reasons.clone()
            } else {
                other.auth_reasons.clone()
            }
        } else {
            Vec::new()
        };
        Self {
            vars,
            auth_established,
            csrf_established,
            auth_reasons,
        }
    }

    pub fn apply_guard_fact(&mut self, fact: &GuardFact) {
        if fact.establishes_auth {
            self.auth_established = true;
            if !self.auth_reasons.contains(&fact.reason) {
                self.auth_reasons.push(fact.reason.clone());
            }
        }
        if fact.establishes_csrf {
            self.csrf_established = true;
        }
        let is_canon_starts_with = fact.reason.contains("starts_with");
        if !fact.sanitizes.is_empty() || is_canon_starts_with {
            if let Some(ref var) = fact.target_var {
                let mut entry = self.resolve_var(var).unwrap_or_default();
                let mut eff_san = fact.sanitizes;
                let mut eff_reason = fact.reason.clone();
                if entry.canonicalized && is_canon_starts_with {
                    eff_san = eff_san.union(TaintMask::PATH.union(TaintMask::ZIP));
                    eff_reason = "canonicalize() + starts_with() containment guard".into();
                }
                if !eff_san.is_empty() {
                    entry.taint = entry.taint.difference(eff_san);
                    if !entry.applied_guards.contains(&eff_reason) {
                        entry.applied_guards.push(eff_reason.clone());
                    }
                    self.vars.insert(var.clone(), entry);

                    // Propagate guard to any already-materialized subfields `var.*`
                    let prefix = format!("{var}.");
                    let sub_keys: Vec<String> = self
                        .vars
                        .range(prefix.clone()..)
                        .take_while(|(k, _)| k.starts_with(&prefix))
                        .map(|(k, _)| k.clone())
                        .collect();
                    for sk in sub_keys {
                        if let Some(sv) = self.vars.get_mut(&sk) {
                            sv.taint = sv.taint.difference(eff_san);
                            if !sv.applied_guards.contains(&eff_reason) {
                                sv.applied_guards.push(eff_reason.clone());
                            }
                        }
                    }
                }
            } else if !fact.sanitizes.is_empty() {
                for entry in self.vars.values_mut() {
                    entry.taint = entry.taint.difference(fact.sanitizes);
                    if !entry.applied_guards.contains(&fact.reason) {
                        entry.applied_guards.push(fact.reason.clone());
                    }
                }
            }
        }
    }

    pub fn apply_stmt(&mut self, stmt: &IrStmt, summaries: &WorkspaceSummaries) {
        self.apply_stmt_opts(stmt, summaries, true);
    }

    pub fn apply_stmt_opts(
        &mut self,
        stmt: &IrStmt,
        summaries: &WorkspaceSummaries,
        record_trace: bool,
    ) {
        match stmt {
            IrStmt::TaintSource {
                var,
                mask,
                label,
                span,
            } => {
                let entry = self.vars.entry(var.clone()).or_default();
                entry.taint = entry.taint.union(*mask);
                if record_trace && entry.trace.len() < 8 {
                    entry.trace.push(TraceStep {
                        kind: "source".into(),
                        symbol: var.clone(),
                        detail: label.clone(),
                        span: span.clone(),
                    });
                }
            }
            IrStmt::SecretSource { var, label, span } => {
                let entry = self.vars.entry(var.clone()).or_default();
                entry.secret = true;
                if record_trace && entry.trace.len() < 8 {
                    entry.trace.push(TraceStep {
                        kind: "secret".into(),
                        symbol: var.clone(),
                        detail: label.clone(),
                        span: span.clone(),
                    });
                }
            }
            IrStmt::Assign {
                lhs,
                rhs_vars,
                callee,
                callee_arg_slots,
                is_dynamic_format,
                sanitizes,
                guard_note,
                span,
            } => {
                // If `callee` has an exact positional `return_param_mask` matching the call's argument
                // arity, only propagate taint/secret from argument slots that actually flow to return.
                let filtered_rhs_owned: Vec<String>;
                let effective_rhs: &[String] = if let Some(ref callee_name) = callee {
                    if let Some(sum) = summaries.lookup(callee_name) {
                        if let Some(mask) = sum.return_param_mask {
                            if !callee_arg_slots.is_empty()
                                && callee_arg_slots.len() == sum.param_count
                            {
                                filtered_rhs_owned = callee_arg_slots
                                    .iter()
                                    .enumerate()
                                    .filter(|(idx, _)| *idx < 64 && (mask & (1u64 << idx)) != 0)
                                    .flat_map(|(_, vars)| vars.iter().cloned())
                                    .collect();
                                &filtered_rhs_owned
                            } else {
                                rhs_vars.as_slice()
                            }
                        } else {
                            rhs_vars.as_slice()
                        }
                    } else {
                        rhs_vars.as_slice()
                    }
                } else {
                    rhs_vars.as_slice()
                };

                // Determine whether this assignment preserves field structure (e.g. `let b = a;`,
                // `let g = shared.lock().unwrap();`, `let s = Arc::new(Mutex::new(req));`).
                let preserves_fields = !*is_dynamic_format
                    && effective_rhs.len() == 1
                    && callee
                        .as_deref()
                        .map(is_field_preserving_wrapper)
                        .unwrap_or(true);
                let copied_subfields = if preserves_fields {
                    self.collect_subfields(&effective_rhs[0])
                } else {
                    Vec::new()
                };

                // Preserve existing container alias when mutating a lock guard in place (`g.push_str(...)`)
                let prev_alias = self
                    .vars
                    .get(lhs)
                    .and_then(|v| v.container_alias.clone());

                let mut combined_taint = TaintMask::EMPTY;
                let mut combined_dyn = *is_dynamic_format;
                let mut combined_secret = false;
                let mut combined_canon = false;
                let mut trace = Vec::new();
                let mut guards = Vec::new();

                for rv in effective_rhs {
                    let resolved = if preserves_fields && !copied_subfields.is_empty() {
                        self.resolve_var(rv)
                    } else {
                        self.resolve_var_for_sink(rv)
                    };
                    if let Some(v) = resolved {
                        combined_taint = combined_taint.union(v.taint);
                        combined_dyn |= v.dynamic_format;
                        combined_secret |= v.secret;
                        combined_canon |= v.canonicalized;
                        if record_trace && trace.is_empty() && !v.trace.is_empty() {
                            trace = v.trace.clone();
                        }
                        for g in &v.applied_guards {
                            if !guards.contains(g) {
                                guards.push(g.clone());
                            }
                        }
                    }
                }

                // Track canonicalize() and constant-time equality return semantics
                if let Some(ref callee_name) = callee {
                    if is_canonicalize_callee(callee_name) {
                        combined_canon = true;
                    }
                    if is_constant_time_eq_callee(callee_name) {
                        combined_secret = false;
                    }
                }
                let is_non_secret_meta = guard_note
                    .as_deref()
                    .is_some_and(|n| n.contains("ConstantTimeEq") || n.contains("non-secret metadata"));
                if is_non_secret_meta {
                    combined_secret = false;
                }

                // Track Arc/Mutex/RwLock guard aliasing so mutations through `guard` flow back to `shared`
                let is_deref_write = guard_note.as_deref() == Some("deref-write");
                let mut next_alias = if is_deref_write || rhs_vars.iter().any(|r| r == lhs) {
                    prev_alias
                } else {
                    None
                };
                if let Some(ref callee_name) = callee {
                    if (is_lock_guard_callee(callee_name) || is_arc_clone_callee(callee_name))
                        && rhs_vars.len() == 1
                    {
                        let target = self.resolve_alias_root(&rhs_vars[0]);
                        if target != *lhs {
                            next_alias = Some(target);
                        }
                    }
                }

                // Interprocedural callee summary transfer
                let mut eff_sanitizes = *sanitizes;
                if let Some(ref callee_name) = callee {
                    if let Some(sum) = summaries.lookup(callee_name) {
                        if sum.establishes_auth {
                            self.auth_established = true;
                            let r = format!("call to auth verifier `{callee_name}()`");
                            if !self.auth_reasons.contains(&r) {
                                self.auth_reasons.push(r);
                            }
                        }
                        if sum.establishes_csrf {
                            self.csrf_established = true;
                        }
                        if sum.returns_secret && !is_non_secret_meta {
                            combined_secret = true;
                        }
                        if !sum.sanitizes_return.is_empty() {
                            eff_sanitizes = eff_sanitizes.union(sum.sanitizes_return);
                            let note = match &sum.return_proof_basis {
                                Some(basis) => format!("validated via `{callee_name}()` ({basis})"),
                                None => format!("validated via `{callee_name}()`"),
                            };
                            if !guards.contains(&note) {
                                guards.push(note);
                            }
                        }
                        if !sum.param_flows_to_return && !rhs_vars.is_empty() {
                            // Callee does not propagate parameter taint to return value
                            combined_taint = TaintMask::EMPTY;
                        }
                    }
                }

                let final_taint = combined_taint.difference(eff_sanitizes);
                if let Some(note) = guard_note {
                    if !is_deref_write && !guards.contains(note) {
                        guards.push(note.clone());
                    }
                }
                if record_trace && !final_taint.is_empty() && trace.len() < 8 {
                    let detail = if *is_dynamic_format {
                        format!("dynamic format/concat into `{lhs}`")
                    } else if let Some(ref c) = callee {
                        format!("assigned via `{c}(...)` into `{lhs}`")
                    } else {
                        format!("assigned into `{lhs}`")
                    };
                    trace.push(TraceStep {
                        kind: "flow".into(),
                        symbol: lhs.clone(),
                        detail,
                        span: span.clone(),
                    });
                }

                // When overwriting a base variable (not a field write), clear stale subfields first
                // before re-populating any preserved subfields from the RHS struct/tuple/container.
                if !lhs.contains('.') {
                    self.clear_subfields(lhs);
                }

                let assigned = AbstractVar {
                    taint: final_taint,
                    dynamic_format: combined_dyn && !final_taint.is_empty(),
                    secret: combined_secret,
                    canonicalized: combined_canon,
                    container_alias: next_alias.clone(),
                    trace,
                    applied_guards: guards,
                };
                self.vars.insert(lhs.clone(), assigned.clone());

                for (suffix, mut sub_val) in copied_subfields {
                    if !eff_sanitizes.is_empty() {
                        sub_val.taint = sub_val.taint.difference(eff_sanitizes);
                    }
                    self.vars.insert(format!("{lhs}.{suffix}"), sub_val);
                }

                // Back-propagate mutations made through a Mutex/RwLock guard (or its fields)
                // into the underlying shared container (`*g = tainted`, `g.push_str(&tainted)`, `g.sql = tainted`).
                if let Some((base, field_suffix)) = lhs.split_once('.') {
                    if let Some(alias) = self
                        .vars
                        .get(base)
                        .and_then(|v| v.container_alias.clone())
                    {
                        let aliased_field = format!("{alias}.{field_suffix}");
                        let mut mirror = assigned.clone();
                        mirror.container_alias = None;
                        self.vars.insert(aliased_field, mirror);
                    }
                } else if let Some(ref alias) = next_alias {
                    // Only propagate back when mutating `lhs` through deref or in-place mutation (`*g = x`, `g.push_str(&x)`)
                    if is_deref_write || rhs_vars.iter().any(|r| r == lhs) || rhs_vars.len() > 1 {
                        let mut mirror = assigned;
                        mirror.container_alias = None;
                        self.vars
                            .entry(alias.clone())
                            .and_modify(|existing| *existing = existing.join(&mirror))
                            .or_insert(mirror);
                    }
                }
            }
            IrStmt::Call {
                callee,
                args,
                checked_error,
                ..
            } => {
                if let Some(sum) = summaries.lookup(callee) {
                    if sum.establishes_auth {
                        self.auth_established = true;
                        let r = format!("call to `{callee}()`");
                        if !self.auth_reasons.contains(&r) {
                            self.auth_reasons.push(r);
                        }
                    }
                    if sum.establishes_csrf {
                        self.csrf_established = true;
                    }
                    if *checked_error {
                        if !sum.sanitizes_params.is_empty() {
                            for ps in &sum.sanitizes_params {
                                if let Some(slot) = args.get(ps.param_index) {
                                    for arg in split_arg_slot(slot) {
                                        let mut entry =
                                            self.resolve_var(arg).unwrap_or_default();
                                        entry.taint = entry.taint.difference(ps.clears);
                                        let note = format!(
                                            "checked call `{callee}()` ({})",
                                            ps.reason
                                        );
                                        if !entry.applied_guards.contains(&note) {
                                            entry.applied_guards.push(note);
                                        }
                                        self.vars.insert(arg.to_string(), entry);
                                    }
                                }
                            }
                        } else if !sum.sanitizes_return.is_empty() {
                            for slot in args {
                                for arg in split_arg_slot(slot) {
                                    let mut entry = self.resolve_var(arg).unwrap_or_default();
                                    entry.taint = entry.taint.difference(sum.sanitizes_return);
                                    let note = format!("checked call `{callee}()`");
                                    if !entry.applied_guards.contains(&note) {
                                        entry.applied_guards.push(note);
                                    }
                                    self.vars.insert(arg.to_string(), entry);
                                }
                            }
                        }
                    }
                }
            }
            IrStmt::Guard { fact, .. } => {
                self.apply_guard_fact(fact);
            }
            IrStmt::Sink { .. }
            | IrStmt::EqualityCheck { .. }
            | IrStmt::LogCheck { .. }
            | IrStmt::ConfigFinding { .. }
            | IrStmt::Return { .. } => {}
        }
    }
}

pub struct LatticeSolution {
    pub in_states: BTreeMap<BlockId, AbstractState>,
    pub out_states: BTreeMap<BlockId, AbstractState>,
}

/// Solves the monotone dataflow equations to least fixed point using Kildall's worklist algorithm.
pub fn solve_function_lattice(
    func: &FunctionIr,
    cfg: &FunctionCfg,
    summaries: &WorkspaceSummaries,
) -> LatticeSolution {
    solve_function_lattice_with_seed(func, cfg, summaries, AbstractState::entry_for(func))
}

/// Solves the monotone dataflow equations starting from a custom entry `AbstractState`
/// using a topological priority worklist (`BinaryHeap<Reverse<BlockId>>`) with in-queue
/// deduplication, avoiding exponential wave re-evaluation on long sequential `if/else` chains.
pub fn solve_function_lattice_with_seed(
    func: &FunctionIr,
    cfg: &FunctionCfg,
    summaries: &WorkspaceSummaries,
    entry_state: AbstractState,
) -> LatticeSolution {
    solve_function_lattice_with_seed_opts(func, cfg, summaries, entry_state, true)
}

pub fn solve_function_lattice_with_seed_opts(
    func: &FunctionIr,
    cfg: &FunctionCfg,
    summaries: &WorkspaceSummaries,
    entry_state: AbstractState,
    record_trace: bool,
) -> LatticeSolution {
    let mut in_states: BTreeMap<BlockId, AbstractState> = BTreeMap::new();
    let mut out_states: BTreeMap<BlockId, AbstractState> = BTreeMap::new();
    let mut worklist: BinaryHeap<Reverse<BlockId>> = BinaryHeap::new();
    let mut in_queue: Vec<bool> = vec![false; func.blocks.len()];

    in_states.insert(func.entry, entry_state);
    worklist.push(Reverse(func.entry));
    if func.entry < in_queue.len() {
        in_queue[func.entry] = true;
    }

    let dense_ids = func.blocks.iter().enumerate().all(|(i, b)| b.id == i);
    let block_map: BTreeMap<BlockId, usize> = if dense_ids {
        BTreeMap::new()
    } else {
        func.blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.id, i))
            .collect()
    };

    let mut iterations = 0usize;
    let max_iterations = if record_trace {
        (func.blocks.len().max(1) * 16).max(64)
    } else {
        (func.blocks.len().max(1) * 4).clamp(32, 1024)
    };

    while let Some(Reverse(bid)) = worklist.pop() {
        if bid < in_queue.len() {
            in_queue[bid] = false;
        }
        iterations += 1;
        if iterations > max_iterations {
            break;
        }
        let Some(cur_in) = in_states.get(&bid).cloned() else {
            continue;
        };
        let b_idx = if dense_ids {
            if bid < func.blocks.len() {
                bid
            } else {
                continue;
            }
        } else {
            let Some(&idx) = block_map.get(&bid) else {
                continue;
            };
            idx
        };
        let block = &func.blocks[b_idx];
        let mut state = cur_in;
        for stmt in &block.stmts {
            state.apply_stmt_opts(stmt, summaries, record_trace);
        }

        let changed_out = out_states.get(&bid) != Some(&state);
        if !changed_out {
            continue;
        }
        out_states.insert(bid, state.clone());

        if block.terminates {
            continue;
        }
        let Some(&u_node) = cfg.block_to_node.get(&bid) else {
            continue;
        };
        for edge in cfg.graph.edges(u_node) {
            let succ_bid = cfg.graph[edge.target()];
            let mut edge_state = state.clone();
            match edge.weight() {
                EdgeKind::Unconditional => {}
                EdgeKind::RefineTrue(facts) | EdgeKind::RefineFalse(facts) => {
                    for f in facts {
                        edge_state.apply_guard_fact(f);
                    }
                }
            }
            let merged = match in_states.get(&succ_bid) {
                Some(prev) => prev.join(&edge_state),
                None => edge_state,
            };
            if in_states.get(&succ_bid) != Some(&merged) {
                in_states.insert(succ_bid, merged);
                if succ_bid >= in_queue.len() || !in_queue[succ_bid] {
                    if succ_bid < in_queue.len() {
                        in_queue[succ_bid] = true;
                    }
                    worklist.push(Reverse(succ_bid));
                }
            }
        }
    }

    LatticeSolution {
        in_states,
        out_states,
    }
}
