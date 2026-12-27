//! Control-Flow Graph (CFG) construction, Lengauer-Tarjan Dominator/Post-Dominator Trees and minimal witness paths.

use crate::ir::{BlockId, EdgeKind, FunctionIr, IrStmt, RuleId, TaintMask};
use petgraph::algo::dominators::{simple_fast, Dominators};
use petgraph::graph::{DiGraph, NodeIndex};
use petgraph::Direction;
use std::collections::{HashMap, HashSet, VecDeque};

pub struct FunctionCfg {
    pub graph: DiGraph<BlockId, EdgeKind>,
    pub block_to_node: HashMap<BlockId, NodeIndex>,
    pub entry_node: NodeIndex,
    pub dominators: Dominators<NodeIndex>,
    rev_block_to_node: HashMap<BlockId, NodeIndex>,
    post_dominators: Dominators<NodeIndex>,
}

impl FunctionCfg {
    pub fn build(func: &FunctionIr) -> Self {
        let mut graph = DiGraph::<BlockId, EdgeKind>::new();
        let mut block_to_node = HashMap::with_capacity(func.blocks.len());
        for b in &func.blocks {
            let idx = graph.add_node(b.id);
            block_to_node.insert(b.id, idx);
        }
        for (from, to, kind) in &func.edges {
            if let (Some(&u), Some(&v)) = (block_to_node.get(from), block_to_node.get(to)) {
                graph.add_edge(u, v, kind.clone());
            }
        }
        let entry_node = *block_to_node
            .get(&func.entry)
            .expect("function CFG must contain entry block");
        let dominators = simple_fast(&graph, entry_node);

        // Build reversed CFG with a single synthetic exit node for post-dominator queries
        let mut rev_graph = DiGraph::<Option<BlockId>, ()>::new();
        let synthetic_exit = rev_graph.add_node(None);
        let mut rev_block_to_node = HashMap::with_capacity(func.blocks.len());
        for b in &func.blocks {
            let idx = rev_graph.add_node(Some(b.id));
            rev_block_to_node.insert(b.id, idx);
        }
        for (from, to, _) in &func.edges {
            if let (Some(&u), Some(&v)) = (rev_block_to_node.get(from), rev_block_to_node.get(to)) {
                rev_graph.add_edge(v, u, ());
            }
        }
        for b in &func.blocks {
            if let Some(&u) = block_to_node.get(&b.id) {
                let is_exit = b.terminates || graph.neighbors(u).next().is_none();
                if is_exit {
                    if let Some(&ru) = rev_block_to_node.get(&b.id) {
                        rev_graph.add_edge(synthetic_exit, ru, ());
                    }
                }
            }
        }
        let post_dominators = simple_fast(&rev_graph, synthetic_exit);

        Self {
            graph,
            block_to_node,
            entry_node,
            dominators,
            rev_block_to_node,
            post_dominators,
        }
    }

    /// Returns true if block `dom` dominates block `target` along all paths from entry.
    pub fn dominates(&self, dom: BlockId, target: BlockId) -> bool {
        let (Some(&d_idx), Some(&t_idx)) =
            (self.block_to_node.get(&dom), self.block_to_node.get(&target))
        else {
            return false;
        };
        if let Some(mut iter) = self.dominators.dominators(t_idx) {
            return iter.any(|n| n == d_idx);
        }
        false
    }

    /// Returns true if `dom` strictly dominates `target` (`dom != target` and `dom` dominates `target`).
    pub fn strictly_dominates(&self, dom: BlockId, target: BlockId) -> bool {
        dom != target && self.dominates(dom, target)
    }

    /// Returns true if `post_dom` post-dominates `node` along all paths from `node` to function exit.
    pub fn post_dominates(&self, post_dom: BlockId, node: BlockId) -> bool {
        let (Some(&p_idx), Some(&n_idx)) = (
            self.rev_block_to_node.get(&post_dom),
            self.rev_block_to_node.get(&node),
        ) else {
            return false;
        };
        if let Some(mut iter) = self.post_dominators.dominators(n_idx) {
            return iter.any(|n| n == p_idx);
        }
        false
    }

    /// Returns true if `target` is reachable from `entry` in the CFG.
    pub fn is_reachable(&self, target: BlockId) -> bool {
        let Some(&t_idx) = self.block_to_node.get(&target) else {
            return false;
        };
        self.dominators.dominators(t_idx).is_some()
    }

    /// Returns true if `target` is reachable from `start` without entering any block in `blocked`.
    pub fn can_reach_without(
        &self,
        start: BlockId,
        target: BlockId,
        blocked: &HashSet<BlockId>,
    ) -> bool {
        if blocked.contains(&start) {
            return false;
        }
        if start == target {
            return true;
        }
        let mut visited = HashSet::new();
        let mut queue = VecDeque::new();
        visited.insert(start);
        queue.push_back(start);
        while let Some(cur) = queue.pop_front() {
            if let Some(&u) = self.block_to_node.get(&cur) {
                for v in self.graph.neighbors(u) {
                    let next = self.graph[v];
                    if next == target {
                        return !blocked.contains(&next);
                    }
                    if !blocked.contains(&next) && visited.insert(next) {
                        queue.push_back(next);
                    }
                }
            }
        }
        false
    }

    /// Returns direct CFG successor blocks of `block`.
    pub fn successors(&self, block: BlockId) -> Vec<BlockId> {
        let Some(&u) = self.block_to_node.get(&block) else {
            return Vec::new();
        };
        self.graph
            .neighbors_directed(u, Direction::Outgoing)
            .map(|n| self.graph[n])
            .collect()
    }

    /// Returns direct CFG predecessor blocks of `block`.
    pub fn predecessors(&self, block: BlockId) -> Vec<BlockId> {
        let Some(&u) = self.block_to_node.get(&block) else {
            return Vec::new();
        };
        self.graph
            .neighbors_directed(u, Direction::Incoming)
            .map(|n| self.graph[n])
            .collect()
    }

    /// Returns true if `target` is reachable from `start` without traversing any edge in
    /// `blocked_edges` (represented as `(from, to)`) or entering any block in `blocked_blocks`.
    pub fn can_reach_without_guards(
        &self,
        start: BlockId,
        target: BlockId,
        blocked_edges: &HashSet<(BlockId, BlockId)>,
        blocked_blocks: &HashSet<BlockId>,
    ) -> bool {
        if blocked_blocks.contains(&start) {
            return false;
        }
        if start == target {
            return true;
        }
        let mut visited = HashSet::new();
        let mut queue = VecDeque::new();
        visited.insert(start);
        queue.push_back(start);
        while let Some(cur) = queue.pop_front() {
            if let Some(&u) = self.block_to_node.get(&cur) {
                for v in self.graph.neighbors(u) {
                    let next = self.graph[v];
                    if blocked_edges.contains(&(cur, next)) || blocked_blocks.contains(&next) {
                        continue;
                    }
                    if next == target {
                        return true;
                    }
                    if visited.insert(next) {
                        queue.push_back(next);
                    }
                }
            }
        }
        false
    }

    /// Returns the shortest CFG block path from `entry` to `target` that avoids any block in `blocked`.
    /// Used to construct concrete counterexample paths when an auth/sanitizer guard fails to dominate a sink.
    pub fn find_unguarded_witness_path(
        &self,
        target: BlockId,
        blocked: &HashSet<BlockId>,
    ) -> Option<Vec<BlockId>> {
        let start = *self.graph.node_weight(self.entry_node)?;
        if blocked.contains(&start) {
            return None;
        }
        let mut visited = HashSet::new();
        let mut parent: HashMap<BlockId, BlockId> = HashMap::new();
        let mut queue = VecDeque::new();
        visited.insert(start);
        queue.push_back(start);

        while let Some(cur) = queue.pop_front() {
            if cur == target {
                let mut path = vec![cur];
                let mut p = cur;
                while let Some(&prev) = parent.get(&p) {
                    path.push(prev);
                    p = prev;
                }
                path.reverse();
                return Some(path);
            }
            if let Some(&u) = self.block_to_node.get(&cur) {
                for v in self.graph.neighbors(u) {
                    let next = self.graph[v];
                    if !blocked.contains(&next) && visited.insert(next) {
                        parent.insert(next, cur);
                        queue.push_back(next);
                    }
                }
            }
        }
        None
    }
}

/// Returns true if `sink_name` is a path-preparation step (`PathBuf::join`, `PathBuf::push`,
/// `*::canonicalize`) that performs no file read/write on its own and is idiomatically followed
/// by a `canonicalize() + starts_with()` containment check before I/O.
pub fn is_path_prep_sink(sink_name: &str) -> bool {
    matches!(
        sink_name,
        "PathBuf::join"
            | "PathBuf::push"
            | "PathBuf::join (archive entry)"
            | "PathBuf::push (archive entry)"
            | "canonicalize"
            | ".canonicalize()"
    ) || sink_name.ends_with("::canonicalize")
}

/// Proves via edge-blocking CFG reachability whether a path-preparation sink (`join`/`canonicalize`)
/// in `sink_block` at statement index `stmt_idx` is strictly post-guarded by a `starts_with()`
/// containment check before ANY filesystem I/O sink or normal return exit can be reached.
pub fn path_prep_sink_is_post_guarded(
    func: &FunctionIr,
    cfg: &FunctionCfg,
    sink_block: BlockId,
    stmt_idx: usize,
    sink_name: &str,
) -> bool {
    if !is_path_prep_sink(sink_name) {
        return false;
    }

    let mut guard_edges: HashSet<(BlockId, BlockId)> = HashSet::new();
    let mut guard_blocks: HashSet<BlockId> = HashSet::new();
    let mut intra_block_guarded = false;

    for (from, to, edge) in &func.edges {
        if let EdgeKind::RefineTrue(facts) | EdgeKind::RefineFalse(facts) = edge {
            if facts
                .iter()
                .any(|f| f.reason.contains("starts_with") || f.sanitizes.intersects(TaintMask::PATH))
            {
                // Only count guards reachable from `sink_block`
                if cfg.can_reach_without(sink_block, *from, &HashSet::new()) {
                    guard_edges.insert((*from, *to));
                }
            }
        }
    }

    for b in &func.blocks {
        if !cfg.is_reachable(b.id) {
            continue;
        }
        if b.id == sink_block {
            // Check intra-block order: if a raw I/O sink appears AFTER `stmt_idx` BEFORE any guard, fail immediately
            for s in b.stmts.iter().skip(stmt_idx + 1) {
                match s {
                    IrStmt::Guard { fact, .. }
                        if fact.reason.contains("starts_with")
                            || fact.sanitizes.intersects(TaintMask::PATH) =>
                    {
                        intra_block_guarded = true;
                        break;
                    }
                    IrStmt::Sink {
                        rule,
                        sink_name: sname,
                        statically_safe_reason: None,
                        ..
                    } if matches!(rule, RuleId::PathTraversal | RuleId::ZipSlipTraversal)
                        && !is_path_prep_sink(sname) =>
                    {
                        return false;
                    }
                    _ => {}
                }
            }
        } else if b.stmts.iter().any(|s| {
            matches!(
                s,
                IrStmt::Guard { fact, .. }
                    if fact.reason.contains("starts_with")
                        || fact.sanitizes.intersects(TaintMask::PATH)
            )
        }) && cfg.can_reach_without(sink_block, b.id, &HashSet::new())
        {
            guard_blocks.insert(b.id);
        }
    }

    if intra_block_guarded {
        return true;
    }
    if guard_edges.is_empty() && guard_blocks.is_empty() {
        return false;
    }

    // Verify NO raw filesystem I/O sink and NO normal return exit is reachable from `sink_block`
    // without traversing a containment guard edge/block.
    for b in &func.blocks {
        if !cfg.is_reachable(b.id) {
            continue;
        }
        let has_raw_io_sink = b.stmts.iter().any(|s| {
            matches!(
                s,
                IrStmt::Sink {
                    rule: RuleId::PathTraversal | RuleId::ZipSlipTraversal,
                    sink_name: sname,
                    statically_safe_reason: None,
                    ..
                } if !is_path_prep_sink(sname)
            )
        });
        if has_raw_io_sink
            && b.id != sink_block
            && cfg.can_reach_without_guards(sink_block, b.id, &guard_edges, &guard_blocks)
        {
            return false;
        }
        let is_normal_return = b
            .stmts
            .iter()
            .any(|s| matches!(s, IrStmt::Return { .. }))
            || (!b.terminates && cfg.successors(b.id).is_empty());
        if is_normal_return
            && b.id != sink_block
            && cfg.can_reach_without_guards(sink_block, b.id, &guard_edges, &guard_blocks)
        {
            return false;
        }
    }

    true
}
