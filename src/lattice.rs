//! Path-sensitive, field-sensitive monotone dataflow lattice (Kildall worklist fixed-point solver).
//!
//! Abstract domain per CFG program point:
//!   - `vars[x] = AbstractVar { taint: TaintMask, dynamic_format: bool, secret: bool, canonicalized: bool, container_alias: Option<String>, trace: Vec<TraceStep>, applied_guards: Vec<String>, origin_bits: u128 }`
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
use serde::{Deserialize, Serialize};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};
use std::ops::Bound;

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
    /// Conservative bitmask of parameter indices (`0..128`) whose taint may have contributed to this value.
    /// Zero in non-origin-tracking passes; used by `interproc` to skip provably unreachable parameter seeds.
    pub origin_bits: u128,
}

impl AbstractVar {
    #[inline]
    pub fn is_empty_default(&self) -> bool {
        self.taint.is_empty()
            && !self.dynamic_format
            && !self.secret
            && !self.canonicalized
            && self.container_alias.is_none()
            && self.trace.is_empty()
            && self.applied_guards.is_empty()
            && self.origin_bits == 0
    }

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
            origin_bits: self.origin_bits | other.origin_bits,
        }
    }

    /// In-place join equivalent to `*self = self.join(other)`, returning `true` iff any field changed.
    pub fn join_from(&mut self, other: &Self) -> bool {
        let mut changed = false;

        if self.taint.is_empty() {
            if self.trace != other.trace {
                self.trace.clone_from(&other.trace);
                changed = true;
            }
        } else if self.trace.is_empty() && !other.trace.is_empty() {
            self.trace.clone_from(&other.trace);
            changed = true;
        }

        let new_taint = self.taint.union(other.taint);
        if new_taint != self.taint {
            self.taint = new_taint;
            changed = true;
        }

        let new_dyn = self.dynamic_format || other.dynamic_format;
        if new_dyn != self.dynamic_format {
            self.dynamic_format = new_dyn;
            changed = true;
        }

        let new_secret = self.secret || other.secret;
        if new_secret != self.secret {
            self.secret = new_secret;
            changed = true;
        }

        let new_canon = self.canonicalized && other.canonicalized;
        if new_canon != self.canonicalized {
            self.canonicalized = new_canon;
            changed = true;
        }

        let new_origins = self.origin_bits | other.origin_bits;
        if new_origins != self.origin_bits {
            self.origin_bits = new_origins;
            changed = true;
        }

        if self.container_alias.is_some() && self.container_alias != other.container_alias {
            self.container_alias = None;
            changed = true;
        }

        if !self.applied_guards.is_empty() {
            if other.applied_guards.is_empty() {
                self.applied_guards.clear();
                changed = true;
            } else {
                let before_len = self.applied_guards.len();
                self.applied_guards
                    .retain(|g| other.applied_guards.contains(g));
                if self.applied_guards.len() != before_len {
                    changed = true;
                }
            }
        }

        changed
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

#[inline]
pub(crate) fn is_lock_guard_callee(callee: &str) -> bool {
    let short = callee.rsplit("::").next().unwrap_or(callee);
    matches!(
        short,
        "lock" | "read" | "write" | "try_lock" | "try_read" | "try_write" | "borrow_mut"
    )
}

#[inline]
pub(crate) fn is_arc_clone_callee(callee: &str) -> bool {
    matches!(
        callee,
        "Arc::clone" | "std::sync::Arc::clone" | "alloc::sync::Arc::clone"
    )
}

#[inline]
pub(crate) fn is_canonicalize_callee(callee: &str) -> bool {
    let short = callee.rsplit("::").next().unwrap_or(callee);
    short == "canonicalize"
}

#[inline]
fn is_constant_time_eq_callee(callee: &str) -> bool {
    let short = callee.rsplit("::").next().unwrap_or(callee);
    matches!(
        short,
        "ct_eq" | "ct_ne" | "verify_slices_are_equal" | "verify_slice"
    )
}

/// Zero-allocation helper creating `"{name}."` on the stack for typical identifier lengths.
#[inline]
fn with_dot_prefix<R>(name: &str, f: impl FnOnce(&str) -> R) -> R {
    let n = name.len();
    if n < 128 {
        let mut buf = [0u8; 128];
        buf[..n].copy_from_slice(name.as_bytes());
        buf[n] = b'.';
        // `name` is valid UTF-8 and `b'.'` is ASCII
        let s = std::str::from_utf8(&buf[..=n]).expect("valid utf8 dot prefix");
        f(s)
    } else {
        let mut owned = String::with_capacity(n + 1);
        owned.push_str(name);
        owned.push('.');
        f(&owned)
    }
}

#[derive(Debug, Clone, Eq)]
pub struct AbstractState {
    pub vars: BTreeMap<String, AbstractVar>,
    pub auth_established: bool,
    pub csrf_established: bool,
    pub auth_reasons: Vec<String>,
    /// Fast conservative flag: `false` guarantees zero keys in `vars` contain `'.'`.
    has_dotted_vars: bool,
}

impl PartialEq for AbstractState {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.auth_established == other.auth_established
            && self.csrf_established == other.csrf_established
            && self.vars.len() == other.vars.len()
            && self.auth_reasons == other.auth_reasons
            && self.vars == other.vars
    }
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
            has_dotted_vars: false,
        }
    }

    #[inline]
    pub fn insert_var(&mut self, key: String, val: AbstractVar) {
        if key.as_bytes().contains(&b'.') {
            self.has_dotted_vars = true;
        }
        self.vars.insert(key, val);
    }

    /// Returns true if any field-qualified entries (`"{base}.*"`) exist in this state.
    pub fn has_field_entries(&self, base: &str) -> bool {
        if !self.has_dotted_vars {
            return false;
        }
        with_dot_prefix(base, |prefix| {
            self.vars
                .range::<str, _>((Bound::Included(prefix), Bound::Unbounded))
                .next()
                .is_some_and(|(k, _)| k.starts_with(prefix))
        })
    }

    /// Zero-clone reference lookup with field-sensitive exact match and parent-struct fallback.
    #[inline]
    pub fn resolve_var_ref(&self, name: &str) -> Option<&AbstractVar> {
        if let Some(v) = self.vars.get(name) {
            return Some(v);
        }
        if !name.as_bytes().contains(&b'.') {
            return None;
        }
        let mut cur = name;
        while let Some((parent, _)) = cur.rsplit_once('.') {
            if let Some(v) = self.vars.get(parent) {
                return Some(v);
            }
            cur = parent;
        }
        None
    }

    /// Resolves `name` with field-sensitive exact lookup and parent-struct fallback.
    ///
    /// - If `req.safe_table` is explicitly tracked (e.g. from `let req = Req { sql: tainted, safe_table: "users" }`),
    ///   returns the exact entry for `req.safe_table` (untainted) without over-tainting from sibling fields.
    /// - If `q.email` is not explicitly tracked (e.g. `Query(q)` extractor), walks parent prefix `q`
    ///   and inherits `q`'s taint cleanly.
    pub fn resolve_var(&self, name: &str) -> Option<AbstractVar> {
        self.resolve_var_ref(name).cloned()
    }

    /// Zero-allocation taint & origin-bit resolution for sinks and interprocedural reachability checks.
    #[inline]
    pub fn resolve_var_for_sink_taint(&self, name: &str) -> (TaintMask, u128) {
        let mut taint = TaintMask::EMPTY;
        let mut origins = 0u128;
        if let Some(v) = self.resolve_var_ref(name) {
            taint = v.taint;
            origins = v.origin_bits;
        }
        if self.has_dotted_vars {
            with_dot_prefix(name, |prefix| {
                for (k, v) in self
                    .vars
                    .range::<str, _>((Bound::Included(prefix), Bound::Unbounded))
                {
                    if !k.starts_with(prefix) {
                        break;
                    }
                    taint = taint.union(v.taint);
                    origins |= v.origin_bits;
                }
            });
        }
        (taint, origins)
    }

    /// Zero-allocation exact-field lookup for `"{base}.{field}"` returning `(TaintMask, u128)`.
    #[inline]
    pub fn resolve_field_taint(&self, base: &str, field: &str) -> (TaintMask, u128) {
        let total = base.len() + 1 + field.len();
        if total <= 128 {
            let mut buf = [0u8; 128];
            buf[..base.len()].copy_from_slice(base.as_bytes());
            buf[base.len()] = b'.';
            buf[base.len() + 1..total].copy_from_slice(field.as_bytes());
            let fpath = std::str::from_utf8(&buf[..total]).expect("valid utf8 field path");
            if let Some(v) = self.resolve_var_ref(fpath) {
                return (v.taint, v.origin_bits);
            }
            return (TaintMask::EMPTY, 0);
        }
        let fpath = format!("{base}.{field}");
        if let Some(v) = self.resolve_var_ref(&fpath) {
            (v.taint, v.origin_bits)
        } else {
            (TaintMask::EMPTY, 0)
        }
    }

    /// Resolves `name` at a sink or dynamic formatting site:
    /// - If `name` is a field projection (e.g. `req.safe_table`), resolves ONLY that field (plus its nested subfields if any).
    /// - If `name` is a whole struct/tuple (`req`) that has tainted subfields (`req.sql`), aggregates its subfields
    ///   so passing an entire struct into `format!("{req:?}")` or a sink preserves soundness.
    pub fn resolve_var_for_sink(&self, name: &str) -> Option<AbstractVar> {
        let mut acc = self.resolve_var_ref(name).cloned();
        if !self.has_dotted_vars {
            return acc;
        }
        with_dot_prefix(name, |prefix| {
            for (k, v) in self
                .vars
                .range::<str, _>((Bound::Included(prefix), Bound::Unbounded))
            {
                if !k.starts_with(prefix) {
                    break;
                }
                match acc {
                    Some(ref mut prev) => {
                        prev.join_from(v);
                    }
                    None => {
                        acc = Some(v.clone());
                    }
                }
            }
        });
        acc
    }

    fn collect_subfields(&self, base: &str) -> Vec<(String, AbstractVar)> {
        if !self.has_dotted_vars {
            return Vec::new();
        }
        with_dot_prefix(base, |prefix| {
            self.vars
                .range::<str, _>((Bound::Included(prefix), Bound::Unbounded))
                .take_while(|(k, _)| k.starts_with(prefix))
                .map(|(k, v)| (k[prefix.len()..].to_string(), v.clone()))
                .collect()
        })
    }

    fn clear_subfields(&mut self, base: &str) {
        if !self.has_dotted_vars {
            return;
        }
        let keys: Vec<String> = with_dot_prefix(base, |prefix| {
            self.vars
                .range::<str, _>((Bound::Included(prefix), Bound::Unbounded))
                .take_while(|(k, _)| k.starts_with(prefix))
                .map(|(k, _)| k.clone())
                .collect()
        });
        for k in keys {
            self.vars.remove(&k);
        }
    }

    fn resolve_alias_root(&self, var: &str) -> String {
        let mut cur: &str = var;
        for _ in 0..4 {
            if let Some(next) = self
                .vars
                .get(cur)
                .and_then(|v| v.container_alias.as_deref())
            {
                if next == cur {
                    break;
                }
                cur = next;
            } else {
                break;
            }
        }
        cur.to_string()
    }

    /// Join two reachable states at a CFG merge point:
    /// - Taint/secret: union (may-analysis), soundly reconciling field-qualified entries against parent bindings
    /// - Auth/CSRF/canonicalization/guards: intersection (must-analysis)
    pub fn join(&self, other: &Self) -> Self {
        let mut out = self.clone();
        out.join_from(other);
        out
    }

    /// In-place join equivalent to `*self = self.join(other)`, returning `true` iff state changed.
    pub fn join_from(&mut self, other: &Self) -> bool {
        let mut changed = false;

        let new_auth = self.auth_established && other.auth_established;
        if new_auth != self.auth_established {
            self.auth_established = new_auth;
            changed = true;
        }
        let new_csrf = self.csrf_established && other.csrf_established;
        if new_csrf != self.csrf_established {
            self.csrf_established = new_csrf;
            changed = true;
        }
        if !self.auth_established {
            if !self.auth_reasons.is_empty() {
                self.auth_reasons.clear();
                changed = true;
            }
        } else if self.auth_reasons.is_empty() && !other.auth_reasons.is_empty() {
            self.auth_reasons.clone_from(&other.auth_reasons);
            changed = true;
        }

        if other.vars.is_empty() {
            return changed;
        }
        if self.vars.is_empty() {
            self.vars.clone_from(&other.vars);
            self.has_dotted_vars |= other.has_dotted_vars;
            return true;
        }

        // Fast O(N) single-pass 2-pointer merge when neither state has field-qualified dotted keys
        // (eliminates O(N log N) BTreeMap lookups and `memcmp` binary searches!)
        if !self.has_dotted_vars && !other.has_dotted_vars {
            let mut to_insert: Vec<(String, AbstractVar)> = Vec::new();
            let mut s_iter = self.vars.iter_mut().peekable();
            let mut o_iter = other.vars.iter().peekable();
            while let (Some((sk, _)), Some((ok, _))) = (s_iter.peek(), o_iter.peek()) {
                match sk.cmp(ok) {
                    std::cmp::Ordering::Less => {
                        s_iter.next();
                    }
                    std::cmp::Ordering::Equal => {
                        let (_, sv) = s_iter.next().expect("peeked");
                        let (_, ov) = o_iter.next().expect("peeked");
                        if sv.join_from(ov) {
                            changed = true;
                        }
                    }
                    std::cmp::Ordering::Greater => {
                        let (ok, ov) = o_iter.next().expect("peeked");
                        to_insert.push((ok.clone(), ov.clone()));
                    }
                }
            }
            for (ok, ov) in o_iter {
                to_insert.push((ok.clone(), ov.clone()));
            }
            if !to_insert.is_empty() {
                changed = true;
                for (k, v) in to_insert {
                    self.vars.insert(k, v);
                }
            }
            return changed;
        }

        // General field-sensitive merge when dotted keys exist in either state.
        // First collect keys present in `other.vars` that are missing from `self.vars`
        // BEFORE mutating `self.vars`, so parent-fallback lookups see the pre-join `self`.
        let mut to_insert: Vec<(String, AbstractVar)> = Vec::new();
        for (k, ov) in &other.vars {
            if !self.vars.contains_key(k) {
                let merged = match self.resolve_var_ref(k) {
                    Some(inherited) => inherited.join(ov),
                    None => ov.clone(),
                };
                to_insert.push((k.clone(), merged));
            }
        }

        // Update keys already present in `self.vars` in place (zero map reallocation!)
        for (k, sv) in &mut self.vars {
            if let Some(ov) = other.resolve_var_ref(k) {
                if sv.join_from(ov) {
                    changed = true;
                }
            }
        }

        if !to_insert.is_empty() {
            changed = true;
            self.has_dotted_vars |= other.has_dotted_vars;
            for (k, v) in to_insert {
                self.vars.insert(k, v);
            }
        }

        changed
    }

    pub fn apply_guard_fact(&mut self, fact: &GuardFact) {
        self.apply_guard_fact_opts(fact, true, false);
    }

    pub(crate) fn apply_guard_fact_opts(
        &mut self,
        fact: &GuardFact,
        track_guards: bool,
        prune_empty: bool,
    ) {
        if fact.establishes_auth {
            self.auth_established = true;
            if track_guards && !self.auth_reasons.contains(&fact.reason) {
                self.auth_reasons.push(fact.reason.clone());
            }
        }
        if fact.establishes_csrf {
            self.csrf_established = true;
        }
        let is_canon_starts_with = fact.reason.contains("starts_with");
        if !fact.sanitizes.is_empty() || is_canon_starts_with {
            if let Some(ref var) = fact.target_var {
                let mut entry = self.resolve_var_ref(var).cloned().unwrap_or_default();
                let mut eff_san = fact.sanitizes;
                let canon_promoted = entry.canonicalized && is_canon_starts_with;
                if canon_promoted {
                    eff_san = eff_san.union(TaintMask::PATH.union(TaintMask::ZIP));
                }
                if !eff_san.is_empty() {
                    entry.taint = entry.taint.difference(eff_san);
                    if entry.taint.is_empty() {
                        entry.origin_bits = 0;
                    }
                    let eff_reason: Option<String> = if track_guards {
                        let r = if canon_promoted {
                            "canonicalize() + starts_with() containment guard".to_string()
                        } else {
                            fact.reason.clone()
                        };
                        if !entry.applied_guards.contains(&r) {
                            entry.applied_guards.push(r.clone());
                        }
                        Some(r)
                    } else {
                        None
                    };
                    if prune_empty
                        && entry.is_empty_default()
                        && !var.as_bytes().contains(&b'.')
                    {
                        self.vars.remove(var);
                    } else {
                        self.insert_var(var.clone(), entry);
                    }

                    // Propagate guard to any already-materialized subfields `var.*`
                    if self.has_dotted_vars {
                        let sub_keys: Vec<String> = with_dot_prefix(var, |prefix| {
                            self.vars
                                .range::<str, _>((Bound::Included(prefix), Bound::Unbounded))
                                .take_while(|(k, _)| k.starts_with(prefix))
                                .map(|(k, _)| k.clone())
                                .collect()
                        });
                        for sk in sub_keys {
                            if let Some(sv) = self.vars.get_mut(&sk) {
                                sv.taint = sv.taint.difference(eff_san);
                                if sv.taint.is_empty() {
                                    sv.origin_bits = 0;
                                }
                                if let Some(ref r) = eff_reason {
                                    if !sv.applied_guards.contains(r) {
                                        sv.applied_guards.push(r.clone());
                                    }
                                }
                            }
                        }
                    }
                }
            } else if !fact.sanitizes.is_empty() {
                for entry in self.vars.values_mut() {
                    entry.taint = entry.taint.difference(fact.sanitizes);
                    if entry.taint.is_empty() {
                        entry.origin_bits = 0;
                    }
                    if track_guards && !entry.applied_guards.contains(&fact.reason) {
                        entry.applied_guards.push(fact.reason.clone());
                    }
                }
            }
        }
    }

    pub fn apply_stmt(&mut self, stmt: &IrStmt, summaries: &WorkspaceSummaries) {
        self.apply_stmt_opts_ex(stmt, summaries, true, true, false);
    }

    pub fn apply_stmt_opts(
        &mut self,
        stmt: &IrStmt,
        summaries: &WorkspaceSummaries,
        record_trace: bool,
    ) {
        self.apply_stmt_opts_ex(stmt, summaries, record_trace, true, false);
    }

    pub(crate) fn apply_stmt_opts_ex(
        &mut self,
        stmt: &IrStmt,
        summaries: &WorkspaceSummaries,
        record_trace: bool,
        track_guards: bool,
        prune_empty: bool,
    ) {
        match stmt {
            IrStmt::TaintSource {
                var,
                mask,
                label,
                span,
            } => {
                if var.as_bytes().contains(&b'.') {
                    self.has_dotted_vars = true;
                }
                let entry = self.vars.entry(var.clone()).or_default();
                entry.taint = entry.taint.union(*mask);
                if !entry.taint.is_empty() {
                    entry.origin_bits = u128::MAX;
                }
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
                if !track_guards && !record_trace {
                    return;
                }
                if var.as_bytes().contains(&b'.') {
                    self.has_dotted_vars = true;
                }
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
                let callee_sum = callee.as_deref().and_then(|c| summaries.lookup(c));
                let mut filtered_rhs_buf: Vec<&str> = Vec::new();
                let use_filtered = if let Some(sum) = callee_sum {
                    if let Some(mask) = sum.return_param_mask {
                        if !callee_arg_slots.is_empty()
                            && callee_arg_slots.len() == sum.param_count
                        {
                            for (idx, vars) in callee_arg_slots.iter().enumerate() {
                                if idx < 64 && (mask & (1u64 << idx)) != 0 {
                                    for v in vars {
                                        filtered_rhs_buf.push(v.as_str());
                                    }
                                }
                            }
                            true
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                } else {
                    false
                };
                let effective_len = if use_filtered {
                    filtered_rhs_buf.len()
                } else {
                    rhs_vars.len()
                };
                let first_effective: Option<&str> = if use_filtered {
                    filtered_rhs_buf.first().copied()
                } else {
                    rhs_vars.first().map(|s| s.as_str())
                };

                // Determine whether this assignment preserves field structure (e.g. `let b = a;`,
                // `let g = shared.lock().unwrap();`, `let s = Arc::new(Mutex::new(req));`).
                let preserves_fields = self.has_dotted_vars
                    && !*is_dynamic_format
                    && effective_len == 1
                    && callee
                        .as_deref()
                        .map(is_field_preserving_wrapper)
                        .unwrap_or(true);
                let copied_subfields = if preserves_fields {
                    first_effective
                        .map(|rv| self.collect_subfields(rv))
                        .unwrap_or_default()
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
                let mut combined_origins = 0u128;
                let mut trace: Vec<TraceStep> = Vec::new();
                let mut guards: Vec<String> = Vec::new();

                let include_subfields = !(preserves_fields && !copied_subfields.is_empty());
                let mut fold_rv = |rv: &str| {
                    let sink_owned;
                    let resolved_opt = if include_subfields && self.has_field_entries(rv) {
                        sink_owned = self.resolve_var_for_sink(rv);
                        sink_owned.as_ref()
                    } else {
                        self.resolve_var_ref(rv)
                    };
                    if let Some(v) = resolved_opt {
                        combined_taint = combined_taint.union(v.taint);
                        combined_dyn |= v.dynamic_format;
                        combined_secret |= v.secret;
                        combined_canon |= v.canonicalized;
                        combined_origins |= v.origin_bits;
                        if record_trace && trace.is_empty() && !v.trace.is_empty() {
                            trace = v.trace.clone();
                        }
                        if track_guards && !v.applied_guards.is_empty() {
                            for g in &v.applied_guards {
                                if !guards.contains(g) {
                                    guards.push(g.clone());
                                }
                            }
                        }
                    }
                };
                if use_filtered {
                    for &rv in &filtered_rhs_buf {
                        fold_rv(rv);
                    }
                } else {
                    for rv in rhs_vars {
                        fold_rv(rv.as_str());
                    }
                }

                // Track canonicalize() and constant-time equality return semantics
                if let Some(ref callee_name) = callee {
                    if is_canonicalize_callee(callee_name) {
                        combined_canon = true;
                    }
                    if track_guards && is_constant_time_eq_callee(callee_name) {
                        combined_secret = false;
                    }
                }
                let is_non_secret_meta = track_guards
                    && guard_note
                        .as_deref()
                        .is_some_and(|n| {
                            n.contains("ConstantTimeEq") || n.contains("non-secret metadata")
                        });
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
                if let (Some(callee_name), Some(sum)) = (callee.as_deref(), callee_sum) {
                    if sum.establishes_auth {
                        self.auth_established = true;
                        if track_guards {
                            let r = format!("call to auth verifier `{callee_name}()`");
                            if !self.auth_reasons.contains(&r) {
                                self.auth_reasons.push(r);
                            }
                        }
                    }
                    if sum.establishes_csrf {
                        self.csrf_established = true;
                    }
                    if track_guards && sum.returns_secret && !is_non_secret_meta {
                        combined_secret = true;
                    }
                    if !sum.sanitizes_return.is_empty() {
                        eff_sanitizes = eff_sanitizes.union(sum.sanitizes_return);
                        if track_guards {
                            let note = match &sum.return_proof_basis {
                                Some(basis) => {
                                    format!("validated via `{callee_name}()` ({basis})")
                                }
                                None => format!("validated via `{callee_name}()`"),
                            };
                            if !guards.contains(&note) {
                                guards.push(note);
                            }
                        }
                    }
                    if !sum.param_flows_to_return && !rhs_vars.is_empty() {
                        // Callee does not propagate parameter taint to return value
                        combined_taint = TaintMask::EMPTY;
                        combined_origins = 0;
                    }
                }

                let final_taint = combined_taint.difference(eff_sanitizes);
                if final_taint.is_empty() {
                    combined_origins = 0;
                }
                if track_guards {
                    if let Some(note) = guard_note {
                        if !is_deref_write && !guards.contains(note) {
                            guards.push(note.clone());
                        }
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
                let lhs_is_dotted = lhs.as_bytes().contains(&b'.');
                if !lhs_is_dotted {
                    self.clear_subfields(lhs);
                }

                let assigned = AbstractVar {
                    taint: final_taint,
                    dynamic_format: track_guards && combined_dyn && !final_taint.is_empty(),
                    secret: track_guards && combined_secret,
                    canonicalized: combined_canon,
                    container_alias: next_alias.clone(),
                    trace,
                    applied_guards: guards,
                    origin_bits: combined_origins,
                };

                // Back-propagate mutations made through a Mutex/RwLock guard (or its fields)
                // into the underlying shared container (`*g = tainted`, `g.push_str(&tainted)`, `g.sql = tainted`).
                let need_backprop = if lhs_is_dotted {
                    lhs.split_once('.')
                        .and_then(|(base, field_suffix)| {
                            self.vars
                                .get(base)
                                .and_then(|v| v.container_alias.as_ref())
                                .map(|alias| format!("{alias}.{field_suffix}"))
                        })
                } else {
                    None
                };
                let need_whole_backprop = !lhs_is_dotted
                    && next_alias.is_some()
                    && (is_deref_write || rhs_vars.iter().any(|r| r == lhs) || rhs_vars.len() > 1);

                if prune_empty && !lhs_is_dotted && assigned.is_empty_default() {
                    if self.vars.contains_key(lhs) {
                        self.vars.remove(lhs);
                    }
                } else if need_backprop.is_some() || need_whole_backprop {
                    self.insert_var(lhs.clone(), assigned.clone());
                } else {
                    self.insert_var(lhs.clone(), assigned);
                    // Re-populate preserved subfields and return early (moved `assigned` with zero clone!)
                    for (suffix, mut sub_val) in copied_subfields {
                        if !eff_sanitizes.is_empty() {
                            sub_val.taint = sub_val.taint.difference(eff_sanitizes);
                            if sub_val.taint.is_empty() {
                                sub_val.origin_bits = 0;
                            }
                        }
                        self.insert_var(format!("{lhs}.{suffix}"), sub_val);
                    }
                    return;
                }

                for (suffix, mut sub_val) in copied_subfields {
                    if !eff_sanitizes.is_empty() {
                        sub_val.taint = sub_val.taint.difference(eff_sanitizes);
                        if sub_val.taint.is_empty() {
                            sub_val.origin_bits = 0;
                        }
                    }
                    self.insert_var(format!("{lhs}.{suffix}"), sub_val);
                }

                if let Some(aliased_field) = need_backprop {
                    let mut mirror = assigned;
                    mirror.container_alias = None;
                    self.insert_var(aliased_field, mirror);
                } else if need_whole_backprop {
                    if let Some(alias) = next_alias {
                        let mut mirror = assigned;
                        mirror.container_alias = None;
                        if alias.as_bytes().contains(&b'.') {
                            self.has_dotted_vars = true;
                        }
                        self.vars
                            .entry(alias)
                            .and_modify(|existing| {
                                existing.join_from(&mirror);
                            })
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
                        if track_guards {
                            let r = format!("call to `{callee}()`");
                            if !self.auth_reasons.contains(&r) {
                                self.auth_reasons.push(r);
                            }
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
                                            self.resolve_var_ref(arg).cloned().unwrap_or_default();
                                        entry.taint = entry.taint.difference(ps.clears);
                                        if entry.taint.is_empty() {
                                            entry.origin_bits = 0;
                                        }
                                        if track_guards {
                                            let note = format!(
                                                "checked call `{callee}()` ({})",
                                                ps.reason
                                            );
                                            if !entry.applied_guards.contains(&note) {
                                                entry.applied_guards.push(note);
                                            }
                                        }
                                        if prune_empty
                                            && !arg.as_bytes().contains(&b'.')
                                            && entry.is_empty_default()
                                        {
                                            self.vars.remove(arg);
                                        } else {
                                            self.insert_var(arg.to_string(), entry);
                                        }
                                    }
                                }
                            }
                        } else if !sum.sanitizes_return.is_empty() {
                            for slot in args {
                                for arg in split_arg_slot(slot) {
                                    let mut entry =
                                        self.resolve_var_ref(arg).cloned().unwrap_or_default();
                                    entry.taint = entry.taint.difference(sum.sanitizes_return);
                                    if entry.taint.is_empty() {
                                        entry.origin_bits = 0;
                                    }
                                    if track_guards {
                                        let note = format!("checked call `{callee}()`");
                                        if !entry.applied_guards.contains(&note) {
                                            entry.applied_guards.push(note);
                                        }
                                    }
                                    if prune_empty
                                        && !arg.as_bytes().contains(&b'.')
                                        && entry.is_empty_default()
                                    {
                                        self.vars.remove(arg);
                                    } else {
                                        self.insert_var(arg.to_string(), entry);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            IrStmt::Guard { fact, .. } => {
                self.apply_guard_fact_opts(fact, track_guards, prune_empty);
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

/// Compact dense-Vec solution returned by internal fast solver (zero `BTreeMap` overhead, zero `out_states` cloning).
pub(crate) struct FastLatticeSolution {
    pub in_states: Vec<Option<AbstractState>>,
    pub truncated: bool,
}

/// Returns true if `func` contains any `canonicalize()` or lock/Arc alias call where omitting empty
/// default vars could theoretically affect must-property intersections at CFG joins.
pub(crate) fn func_has_canon_or_alias(func: &FunctionIr) -> bool {
    for b in &func.blocks {
        for s in &b.stmts {
            if let IrStmt::Assign {
                callee: Some(c), ..
            } = s
            {
                if is_canonicalize_callee(c) || is_lock_guard_callee(c) || is_arc_clone_callee(c) {
                    return true;
                }
            }
        }
    }
    false
}

/// Solves the monotone dataflow equations into a compact dense `Vec<Option<AbstractState>>`
/// indexed by `block_idx` (`0..func.blocks.len()`), avoiding `out_states` cloning and
/// unconditional edge cloning via in-place `join_from`.
pub(crate) fn solve_function_lattice_fast(
    func: &FunctionIr,
    cfg: &FunctionCfg,
    summaries: &WorkspaceSummaries,
    entry_state: AbstractState,
    record_trace: bool,
    track_guards: bool,
    prune_empty: bool,
) -> FastLatticeSolution {
    let n = func.blocks.len();
    let entry_idx = cfg.entry_idx();

    // Fast path: single basic block with zero edges — `in_states[entry]` is exact immediately!
    if cfg.is_single_block() {
        let mut in_states = Vec::with_capacity(n);
        in_states.resize_with(n, || None);
        in_states[entry_idx] = Some(entry_state);
        return FastLatticeSolution {
            in_states,
            truncated: false,
        };
    }

    let mut in_states: Vec<Option<AbstractState>> = vec![None; n];
    let mut in_queue: Vec<bool> = vec![false; n];
    let mut worklist: BinaryHeap<Reverse<(BlockId, usize)>> = BinaryHeap::new();

    in_states[entry_idx] = Some(entry_state);
    in_queue[entry_idx] = true;
    worklist.push(Reverse((func.entry, entry_idx)));

    let mut iterations = 0usize;
    let max_iterations = if record_trace {
        (n.max(1) * 16).max(64)
    } else {
        (n.max(1) * 4).clamp(32, 1024)
    };
    let mut truncated = false;

    while let Some(Reverse((_, b_idx))) = worklist.pop() {
        in_queue[b_idx] = false;
        iterations += 1;
        if iterations > max_iterations {
            truncated = true;
            break;
        }
        let block = &func.blocks[b_idx];
        if block.terminates {
            continue;
        }
        let edges = cfg.outgoing_edges_by_idx(b_idx);
        if edges.is_empty() {
            continue;
        }
        let Some(mut state) = in_states[b_idx].clone() else {
            continue;
        };
        for stmt in &block.stmts {
            state.apply_stmt_opts_ex(stmt, summaries, record_trace, track_guards, prune_empty);
        }

        let mut state_opt = Some(state);
        let last_edge = edges.len() - 1;
        for (ei, &(succ_u32, edge_idx_u32)) in edges.iter().enumerate() {
            let succ_idx = succ_u32 as usize;
            let is_last = ei == last_edge;
            let edge_kind = &func.edges[edge_idx_u32 as usize].2;

            let changed = match edge_kind {
                EdgeKind::Unconditional => {
                    if let Some(ref mut prev) = in_states[succ_idx] {
                        prev.join_from(state_opt.as_ref().expect("state present"))
                    } else {
                        let moved = if is_last {
                            state_opt.take().expect("state present")
                        } else {
                            state_opt.as_ref().expect("state present").clone()
                        };
                        in_states[succ_idx] = Some(moved);
                        true
                    }
                }
                EdgeKind::RefineTrue(facts) | EdgeKind::RefineFalse(facts) => {
                    if facts.is_empty() {
                        if let Some(ref mut prev) = in_states[succ_idx] {
                            prev.join_from(state_opt.as_ref().expect("state present"))
                        } else {
                            let moved = if is_last {
                                state_opt.take().expect("state present")
                            } else {
                                state_opt.as_ref().expect("state present").clone()
                            };
                            in_states[succ_idx] = Some(moved);
                            true
                        }
                    } else {
                        let mut edge_state = if is_last {
                            state_opt.take().expect("state present")
                        } else {
                            state_opt.as_ref().expect("state present").clone()
                        };
                        for f in facts {
                            edge_state.apply_guard_fact_opts(f, track_guards, prune_empty);
                        }
                        if let Some(ref mut prev) = in_states[succ_idx] {
                            prev.join_from(&edge_state)
                        } else {
                            in_states[succ_idx] = Some(edge_state);
                            true
                        }
                    }
                }
            };

            if changed && !in_queue[succ_idx] {
                in_queue[succ_idx] = true;
                let succ_bid = if cfg.is_dense() {
                    succ_idx
                } else {
                    cfg.idx_to_block(succ_idx)
                };
                worklist.push(Reverse((succ_bid, succ_idx)));
            }
        }
    }

    FastLatticeSolution {
        in_states,
        truncated,
    }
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
    let fast =
        solve_function_lattice_fast(func, cfg, summaries, entry_state, record_trace, true, false);
    let mut in_states = BTreeMap::new();
    let mut out_states = BTreeMap::new();
    for (idx, st_opt) in fast.in_states.into_iter().enumerate() {
        if let Some(in_st) = st_opt {
            let bid = func.blocks[idx].id;
            let mut out_st = in_st.clone();
            for stmt in &func.blocks[idx].stmts {
                out_st.apply_stmt_opts(stmt, summaries, record_trace);
            }
            in_states.insert(bid, in_st);
            out_states.insert(bid, out_st);
        }
    }
    LatticeSolution {
        in_states,
        out_states,
    }
}
