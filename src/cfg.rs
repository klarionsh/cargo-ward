//! Control-Flow Graph (CFG) construction, Lengauer-Tarjan Dominator Trees and minimal witness paths.

use crate::ir::{BlockId, EdgeKind, FunctionIr};
use petgraph::algo::dominators::{simple_fast, Dominators};
use petgraph::graph::{DiGraph, NodeIndex};
use std::collections::{HashMap, HashSet, VecDeque};

pub struct FunctionCfg {
    pub graph: DiGraph<BlockId, EdgeKind>,
    pub block_to_node: HashMap<BlockId, NodeIndex>,
    pub entry_node: NodeIndex,
    pub dominators: Dominators<NodeIndex>,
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
        Self {
            graph,
            block_to_node,
            entry_node,
            dominators,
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

    /// Returns true if `target` is reachable from `entry` in the CFG.
    pub fn is_reachable(&self, target: BlockId) -> bool {
        let Some(&t_idx) = self.block_to_node.get(&target) else {
            return false;
        };
        self.dominators.dominators(t_idx).is_some()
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
