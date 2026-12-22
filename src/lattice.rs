//! Path-sensitive monotone dataflow lattice (Kildall worklist fixed-point solver).
//!
//! Abstract domain per CFG program point:
//!   - `vars[x] = AbstractVar { taint: TaintMask, dynamic_format: bool, secret: bool, trace: Vec<TraceStep>, guards: Vec<String> }`
//!   - `auth_established: bool` (must-analysis: intersects `&&` across join edges!)
//!   - `csrf_established: bool` (must-analysis: intersects `&&` across join edges!)
//!
//! Key soundness property:
//!   - Taint is a MAY-analysis (`⊔ = bitwise OR`): a variable is safe at a sink only if NO feasible path carries taint.
//!   - Auth/CSRF is a MUST-analysis (`⊓ = boolean AND`): a route is proved auth-guarded only if EVERY feasible path from entry establishes auth.
//!   - Guard refinement edges (`RefineTrue` / `RefineFalse`) mathematically narrow taint on guarded branches (`T' = T \ G`).

use crate::cfg::FunctionCfg;
use crate::interproc::WorkspaceSummaries;
use crate::ir::{BlockId, EdgeKind, FunctionIr, GuardFact, IrStmt, SourceSpan, TaintMask};
use petgraph::visit::EdgeRef;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, VecDeque};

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
        Self {
            taint: self.taint.union(other.taint),
            dynamic_format: self.dynamic_format || other.dynamic_format,
            secret: self.secret || other.secret,
            trace,
            applied_guards,
        }
    }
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

    /// Join two reachable states at a CFG merge point:
    /// - Taint/secret: union (may-analysis)
    /// - Auth/CSRF: intersection (must-analysis)
    pub fn join(&self, other: &Self) -> Self {
        let mut vars = self.vars.clone();
        for (k, ov) in &other.vars {
            vars.entry(k.clone())
                .and_modify(|sv| *sv = sv.join(ov))
                .or_insert_with(|| ov.clone());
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
        if !fact.sanitizes.is_empty() {
            if let Some(ref var) = fact.target_var {
                let entry = self.vars.entry(var.clone()).or_default();
                entry.taint = entry.taint.difference(fact.sanitizes);
                if !entry.applied_guards.contains(&fact.reason) {
                    entry.applied_guards.push(fact.reason.clone());
                }
            } else {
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
        match stmt {
            IrStmt::TaintSource {
                var,
                mask,
                label,
                span,
            } => {
                let entry = self.vars.entry(var.clone()).or_default();
                entry.taint = entry.taint.union(*mask);
                if entry.trace.len() < 8 {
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
                if entry.trace.len() < 8 {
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
                is_dynamic_format,
                sanitizes,
                guard_note,
                span,
            } => {
                let mut combined_taint = TaintMask::EMPTY;
                let mut combined_dyn = *is_dynamic_format;
                let mut combined_secret = false;
                let mut trace = Vec::new();
                let mut guards = Vec::new();

                for rv in rhs_vars {
                    if let Some(v) = self.vars.get(rv) {
                        combined_taint = combined_taint.union(v.taint);
                        combined_dyn |= v.dynamic_format;
                        combined_secret |= v.secret;
                        if trace.is_empty() && !v.trace.is_empty() {
                            trace = v.trace.clone();
                        }
                        for g in &v.applied_guards {
                            if !guards.contains(g) {
                                guards.push(g.clone());
                            }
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
                        if sum.returns_secret {
                            combined_secret = true;
                        }
                        if !sum.sanitizes_return.is_empty() {
                            eff_sanitizes = eff_sanitizes.union(sum.sanitizes_return);
                            let note = format!("validated via `{callee_name}()`");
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
                    if !guards.contains(note) {
                        guards.push(note.clone());
                    }
                }
                if !final_taint.is_empty() && trace.len() < 8 {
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

                self.vars.insert(
                    lhs.clone(),
                    AbstractVar {
                        taint: final_taint,
                        dynamic_format: combined_dyn && !final_taint.is_empty(),
                        secret: combined_secret,
                        trace,
                        applied_guards: guards,
                    },
                );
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
                    if *checked_error && !sum.sanitizes_return.is_empty() {
                        for arg in args {
                            if let Some(v) = self.vars.get_mut(arg) {
                                v.taint = v.taint.difference(sum.sanitizes_return);
                                let note = format!("checked call `{callee}()`");
                                if !v.applied_guards.contains(&note) {
                                    v.applied_guards.push(note);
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
    let mut in_states: BTreeMap<BlockId, AbstractState> = BTreeMap::new();
    let mut out_states: BTreeMap<BlockId, AbstractState> = BTreeMap::new();
    let mut worklist: VecDeque<BlockId> = VecDeque::new();

    in_states.insert(func.entry, AbstractState::entry_for(func));
    worklist.push_back(func.entry);

    let block_map: BTreeMap<BlockId, usize> = func
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();

    let mut iterations = 0usize;
    let max_iterations = (func.blocks.len().max(1) * 16).max(64);

    while let Some(bid) = worklist.pop_front() {
        iterations += 1;
        if iterations > max_iterations {
            break;
        }
        let Some(cur_in) = in_states.get(&bid).cloned() else {
            continue;
        };
        let Some(&b_idx) = block_map.get(&bid) else {
            continue;
        };
        let block = &func.blocks[b_idx];
        let mut state = cur_in;
        for stmt in &block.stmts {
            state.apply_stmt(stmt, summaries);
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
                worklist.push_back(succ_bid);
            }
        }
    }

    LatticeSolution {
        in_states,
        out_states,
    }
}
