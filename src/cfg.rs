//! Control-Flow Graph (CFG) construction, lazy Lengauer-Tarjan Dominator/Post-Dominator Trees and minimal witness paths.

use crate::ir::{BlockId, EdgeKind, FunctionIr, IrStmt, RuleId, TaintMask};
use petgraph::algo::dominators::{simple_fast, Dominators};
use petgraph::graph::{DiGraph, NodeIndex};
use std::collections::{HashMap, HashSet, VecDeque};
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::OnceLock;

/// Zero-dependency FxHasher (rapid non-cryptographic hash for internal analysis maps/sets).
#[derive(Default)]
pub(crate) struct FxHasher {
    hash: u64,
}

const FX_K: u64 = 0x517cc1b727220a95;

impl FxHasher {
    #[inline]
    fn add_word(&mut self, word: u64) {
        self.hash = (self.hash.rotate_left(5) ^ word).wrapping_mul(FX_K);
    }
}

impl Hasher for FxHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut chunks = bytes.chunks_exact(8);
        for c in chunks.by_ref() {
            let word = u64::from_ne_bytes([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]]);
            self.add_word(word);
        }
        let rem = chunks.remainder();
        if rem.len() >= 4 {
            let word = u32::from_ne_bytes([rem[0], rem[1], rem[2], rem[3]]) as u64;
            self.add_word(word);
            for &b in &rem[4..] {
                self.add_word(b as u64);
            }
        } else {
            for &b in rem {
                self.add_word(b as u64);
            }
        }
    }

    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.add_word(i as u64);
    }

    #[inline]
    fn write_u16(&mut self, i: u16) {
        self.add_word(i as u64);
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.add_word(i as u64);
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.add_word(i);
    }

    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.add_word(i as u64);
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }
}

pub(crate) type FxBuildHasher = BuildHasherDefault<FxHasher>;
pub(crate) type FxHashMap<K, V> = HashMap<K, V, FxBuildHasher>;
pub(crate) type FxHashSet<K> = HashSet<K, FxBuildHasher>;

#[inline]
pub(crate) fn fx_map_with_capacity<K, V>(cap: usize) -> FxHashMap<K, V> {
    HashMap::with_capacity_and_hasher(cap, FxBuildHasher::default())
}

#[inline]
pub(crate) fn fx_set_with_capacity<K>(cap: usize) -> FxHashSet<K> {
    HashSet::with_capacity_and_hasher(cap, FxBuildHasher::default())
}

/// Compact CSR-backed CFG with zero-allocation single-block fast path and lazy
/// Lengauer-Tarjan dominator / post-dominator construction (`OnceLock`).
pub struct FunctionCfg {
    /// When `Some(entry)`, the function has a single basic block with zero edges.
    single_entry: Option<BlockId>,
    dense_ids: bool,
    num_blocks: usize,
    entry_idx: u32,
    block_ids: Vec<BlockId>,
    sparse_id_to_idx: FxHashMap<BlockId, u32>,
    terminates: Vec<bool>,
    /// CSR offsets into `out_edges` (length `num_blocks + 1` for multi-block CFGs).
    out_offsets: Vec<u32>,
    /// Flat outgoing edges `(target_block_idx, index_into_func_edges)`.
    out_edges: Vec<(u32, u32)>,
    /// Reachability bitmap computed by a single linear DFS from `entry_idx`.
    reachable: Vec<bool>,
    /// Lazily built forward dominator tree (only computed if `dominates` / `strictly_dominates` is queried).
    dominators: OnceLock<Dominators<NodeIndex>>,
    /// Lazily built reverse post-dominator tree (only computed if `post_dominates` is queried).
    post_dominators: OnceLock<Dominators<NodeIndex>>,
}

impl FunctionCfg {
    pub fn build(func: &FunctionIr) -> Self {
        let n = func.blocks.len();
        if n == 1 && func.edges.is_empty() {
            assert_eq!(
                func.blocks[0].id, func.entry,
                "function CFG must contain entry block"
            );
            return Self {
                single_entry: Some(func.entry),
                dense_ids: func.entry == 0,
                num_blocks: 1,
                entry_idx: 0,
                block_ids: Vec::new(),
                sparse_id_to_idx: FxHashMap::default(),
                terminates: Vec::new(),
                out_offsets: Vec::new(),
                out_edges: Vec::new(),
                reachable: Vec::new(),
                dominators: OnceLock::new(),
                post_dominators: OnceLock::new(),
            };
        }

        let dense_ids = func.blocks.iter().enumerate().all(|(i, b)| b.id == i);
        let mut block_ids = Vec::new();
        let mut sparse_id_to_idx = FxHashMap::default();
        if !dense_ids {
            block_ids.reserve(n);
            sparse_id_to_idx = fx_map_with_capacity(n);
            for (i, b) in func.blocks.iter().enumerate() {
                block_ids.push(b.id);
                sparse_id_to_idx.insert(b.id, i as u32);
            }
        }

        let lookup = |bid: BlockId| -> Option<usize> {
            if dense_ids {
                if bid < n {
                    Some(bid)
                } else {
                    None
                }
            } else {
                sparse_id_to_idx.get(&bid).map(|&i| i as usize)
            }
        };

        let entry_idx = lookup(func.entry).expect("function CFG must contain entry block") as u32;

        // Build CSR outgoing adjacency arrays in two linear passes (zero `EdgeKind` clones!)
        let mut out_offsets = vec![0u32; n + 1];
        for (from, to, _) in &func.edges {
            if let (Some(u), Some(_)) = (lookup(*from), lookup(*to)) {
                out_offsets[u + 1] += 1;
            }
        }
        for i in 0..n {
            out_offsets[i + 1] += out_offsets[i];
        }
        let total_edges = out_offsets[n] as usize;
        let mut out_edges = vec![(0u32, 0u32); total_edges];
        let mut cursor = out_offsets[..n].to_vec();
        for (edge_idx, (from, to, _)) in func.edges.iter().enumerate() {
            if let (Some(u), Some(v)) = (lookup(*from), lookup(*to)) {
                let pos = cursor[u] as usize;
                out_edges[pos] = (v as u32, edge_idx as u32);
                cursor[u] += 1;
            }
        }

        // Single linear DFS for reachability from entry
        let mut reachable = vec![false; n];
        let mut stack = Vec::with_capacity(n.min(64));
        reachable[entry_idx as usize] = true;
        stack.push(entry_idx as usize);
        while let Some(u) = stack.pop() {
            let start = out_offsets[u] as usize;
            let end = out_offsets[u + 1] as usize;
            for &(v, _) in &out_edges[start..end] {
                let vi = v as usize;
                if !reachable[vi] {
                    reachable[vi] = true;
                    stack.push(vi);
                }
            }
        }

        let terminates = func.blocks.iter().map(|b| b.terminates).collect();

        Self {
            single_entry: None,
            dense_ids,
            num_blocks: n,
            entry_idx,
            block_ids,
            sparse_id_to_idx,
            terminates,
            out_offsets,
            out_edges,
            reachable,
            dominators: OnceLock::new(),
            post_dominators: OnceLock::new(),
        }
    }

    #[inline]
    pub(crate) fn block_idx(&self, bid: BlockId) -> Option<usize> {
        if let Some(entry) = self.single_entry {
            return if bid == entry { Some(0) } else { None };
        }
        if self.dense_ids {
            if bid < self.num_blocks {
                Some(bid)
            } else {
                None
            }
        } else {
            self.sparse_id_to_idx.get(&bid).map(|&i| i as usize)
        }
    }

    #[inline]
    pub(crate) fn idx_to_block(&self, idx: usize) -> BlockId {
        if let Some(entry) = self.single_entry {
            return entry;
        }
        if self.dense_ids {
            idx
        } else {
            self.block_ids[idx]
        }
    }

    #[inline]
    pub(crate) fn is_dense(&self) -> bool {
        self.dense_ids
    }

    #[inline]
    pub(crate) fn num_blocks(&self) -> usize {
        self.num_blocks
    }

    #[inline]
    pub(crate) fn entry_idx(&self) -> usize {
        self.entry_idx as usize
    }

    #[inline]
    pub(crate) fn is_single_block(&self) -> bool {
        self.single_entry.is_some()
    }

    #[inline]
    pub(crate) fn outgoing_edges_by_idx(&self, idx: usize) -> &[(u32, u32)] {
        if self.single_entry.is_some() {
            return &[];
        }
        let start = self.out_offsets[idx] as usize;
        let end = self.out_offsets[idx + 1] as usize;
        &self.out_edges[start..end]
    }

    #[inline]
    pub(crate) fn has_successors(&self, block: BlockId) -> bool {
        if self.single_entry.is_some() {
            return false;
        }
        let Some(u) = self.block_idx(block) else {
            return false;
        };
        self.out_offsets[u] < self.out_offsets[u + 1]
    }

    #[inline]
    pub(crate) fn is_reachable_idx(&self, idx: usize) -> bool {
        if self.single_entry.is_some() {
            return idx == 0;
        }
        self.reachable.get(idx).copied().unwrap_or(false)
    }

    fn get_dominators(&self) -> &Dominators<NodeIndex> {
        self.dominators.get_or_init(|| {
            let mut graph = DiGraph::<(), ()>::with_capacity(self.num_blocks, self.out_edges.len());
            for _ in 0..self.num_blocks {
                graph.add_node(());
            }
            for u in 0..self.num_blocks {
                let start = self.out_offsets[u] as usize;
                let end = self.out_offsets[u + 1] as usize;
                let u_node = NodeIndex::new(u);
                for &(v, _) in &self.out_edges[start..end] {
                    graph.add_edge(u_node, NodeIndex::new(v as usize), ());
                }
            }
            simple_fast(&graph, NodeIndex::new(self.entry_idx as usize))
        })
    }

    fn get_post_dominators(&self) -> &Dominators<NodeIndex> {
        self.post_dominators.get_or_init(|| {
            // Node 0 = synthetic exit; node (i + 1) = block index i
            let mut rev_graph =
                DiGraph::<(), ()>::with_capacity(self.num_blocks + 1, self.out_edges.len() + 4);
            let synthetic_exit = rev_graph.add_node(());
            for _ in 0..self.num_blocks {
                rev_graph.add_node(());
            }
            for u in 0..self.num_blocks {
                let start = self.out_offsets[u] as usize;
                let end = self.out_offsets[u + 1] as usize;
                let ru = NodeIndex::new(u + 1);
                for &(v, _) in &self.out_edges[start..end] {
                    rev_graph.add_edge(NodeIndex::new(v as usize + 1), ru, ());
                }
                let is_exit = self.terminates[u] || start == end;
                if is_exit {
                    rev_graph.add_edge(synthetic_exit, ru, ());
                }
            }
            simple_fast(&rev_graph, synthetic_exit)
        })
    }

    /// Returns true if block `dom` dominates block `target` along all paths from entry.
    pub fn dominates(&self, dom: BlockId, target: BlockId) -> bool {
        if let Some(entry) = self.single_entry {
            return dom == entry && target == entry;
        }
        let (Some(d_idx), Some(t_idx)) = (self.block_idx(dom), self.block_idx(target)) else {
            return false;
        };
        if !self.reachable[t_idx] {
            return false;
        }
        if d_idx == t_idx || d_idx == self.entry_idx as usize {
            return true;
        }
        let d_node = NodeIndex::new(d_idx);
        let t_node = NodeIndex::new(t_idx);
        if let Some(mut iter) = self.get_dominators().dominators(t_node) {
            return iter.any(|n| n == d_node);
        }
        false
    }

    /// Returns true if `dom` strictly dominates `target` (`dom != target` and `dom` dominates `target`).
    pub fn strictly_dominates(&self, dom: BlockId, target: BlockId) -> bool {
        dom != target && self.dominates(dom, target)
    }

    /// Returns true if `post_dom` post-dominates `node` along all paths from `node` to function exit.
    pub fn post_dominates(&self, post_dom: BlockId, node: BlockId) -> bool {
        if let Some(entry) = self.single_entry {
            return post_dom == entry && node == entry;
        }
        let (Some(p_idx), Some(n_idx)) = (self.block_idx(post_dom), self.block_idx(node)) else {
            return false;
        };
        let p_node = NodeIndex::new(p_idx + 1);
        let n_node = NodeIndex::new(n_idx + 1);
        if let Some(mut iter) = self.get_post_dominators().dominators(n_node) {
            return iter.any(|n| n == p_node);
        }
        false
    }

    /// Returns true if `target` is reachable from `entry` in the CFG.
    #[inline]
    pub fn is_reachable(&self, target: BlockId) -> bool {
        if let Some(entry) = self.single_entry {
            return target == entry;
        }
        let Some(t_idx) = self.block_idx(target) else {
            return false;
        };
        self.reachable[t_idx]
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
        let (Some(s_idx), Some(t_idx)) = (self.block_idx(start), self.block_idx(target)) else {
            return false;
        };
        if s_idx == t_idx {
            return true;
        }
        if self.single_entry.is_some() {
            return false;
        }
        let mut visited = vec![false; self.num_blocks];
        let mut stack = Vec::with_capacity(self.num_blocks.min(32));
        visited[s_idx] = true;
        stack.push(s_idx);
        while let Some(u) = stack.pop() {
            for &(v, _) in self.outgoing_edges_by_idx(u) {
                let vi = v as usize;
                let next_bid = self.idx_to_block(vi);
                if vi == t_idx {
                    return !blocked.contains(&next_bid);
                }
                if !visited[vi] && !blocked.contains(&next_bid) {
                    visited[vi] = true;
                    stack.push(vi);
                }
            }
        }
        false
    }

    /// Returns direct CFG successor blocks of `block`.
    pub fn successors(&self, block: BlockId) -> Vec<BlockId> {
        let Some(u) = self.block_idx(block) else {
            return Vec::new();
        };
        self.outgoing_edges_by_idx(u)
            .iter()
            .map(|&(v, _)| self.idx_to_block(v as usize))
            .collect()
    }

    /// Returns direct CFG predecessor blocks of `block`.
    pub fn predecessors(&self, block: BlockId) -> Vec<BlockId> {
        if self.single_entry.is_some() {
            return Vec::new();
        }
        let Some(t_idx) = self.block_idx(block) else {
            return Vec::new();
        };
        let t_u32 = t_idx as u32;
        let mut preds = Vec::new();
        for u in 0..self.num_blocks {
            for &(v, _) in self.outgoing_edges_by_idx(u) {
                if v == t_u32 {
                    preds.push(self.idx_to_block(u));
                }
            }
        }
        preds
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
        let (Some(s_idx), Some(t_idx)) = (self.block_idx(start), self.block_idx(target)) else {
            return false;
        };
        if s_idx == t_idx {
            return true;
        }
        if self.single_entry.is_some() {
            return false;
        }
        let mut visited = vec![false; self.num_blocks];
        let mut stack = Vec::with_capacity(self.num_blocks.min(32));
        visited[s_idx] = true;
        stack.push(s_idx);
        while let Some(u) = stack.pop() {
            let cur_bid = self.idx_to_block(u);
            for &(v, _) in self.outgoing_edges_by_idx(u) {
                let vi = v as usize;
                let next_bid = self.idx_to_block(vi);
                if blocked_edges.contains(&(cur_bid, next_bid)) || blocked_blocks.contains(&next_bid)
                {
                    continue;
                }
                if vi == t_idx {
                    return true;
                }
                if !visited[vi] {
                    visited[vi] = true;
                    stack.push(vi);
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
        let start = self.idx_to_block(self.entry_idx as usize);
        if blocked.contains(&start) {
            return None;
        }
        let t_idx = self.block_idx(target)?;
        let s_idx = self.entry_idx as usize;
        if s_idx == t_idx {
            return Some(vec![start]);
        }
        if self.single_entry.is_some() {
            return None;
        }
        let mut visited = vec![false; self.num_blocks];
        let mut parent = vec![u32::MAX; self.num_blocks];
        let mut queue = VecDeque::new();
        visited[s_idx] = true;
        queue.push_back(s_idx);

        while let Some(u) = queue.pop_front() {
            if u == t_idx {
                let mut path = vec![self.idx_to_block(u)];
                let mut p = u;
                while parent[p] != u32::MAX {
                    p = parent[p] as usize;
                    path.push(self.idx_to_block(p));
                }
                path.reverse();
                return Some(path);
            }
            for &(v, _) in self.outgoing_edges_by_idx(u) {
                let vi = v as usize;
                let next_bid = self.idx_to_block(vi);
                if !visited[vi] && !blocked.contains(&next_bid) {
                    visited[vi] = true;
                    parent[vi] = u as u32;
                    queue.push_back(vi);
                }
            }
        }
        None
    }

    /// Computes reachability bitmap starting from `start_idx` in O(V+E).
    fn reachable_from_idx(&self, start_idx: usize) -> Vec<bool> {
        let mut visited = vec![false; self.num_blocks];
        let mut stack = Vec::with_capacity(self.num_blocks.min(32));
        visited[start_idx] = true;
        stack.push(start_idx);
        while let Some(u) = stack.pop() {
            for &(v, _) in self.outgoing_edges_by_idx(u) {
                let vi = v as usize;
                if !visited[vi] {
                    visited[vi] = true;
                    stack.push(vi);
                }
            }
        }
        visited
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
        || sink_name.ends_with("PathBuf::join")
        || sink_name.ends_with("PathBuf::push")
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

    let Some(sink_idx) = cfg.block_idx(sink_block) else {
        return false;
    };

    // Fast intra-block check first: if guarded or immediately followed by raw I/O in `sink_block`,
    // we decide in O(block_stmts) with zero heap allocations!
    if let Some(sb) = func.blocks.get(sink_idx).filter(|b| b.id == sink_block) {
        for s in sb.stmts.iter().skip(stmt_idx + 1) {
            match s {
                IrStmt::Guard { fact, .. }
                    if fact.reason.contains("starts_with")
                        || fact.sanitizes.intersects(TaintMask::PATH) =>
                {
                    return true;
                }
                IrStmt::Sink {
                    rule,
                    sink_name: sname,
                    statically_safe_reason: None,
                    ..
                } if matches!(
                    rule,
                    RuleId::PathTraversal
                        | RuleId::ZipSlipTraversal
                        | RuleId::McpWorkspaceEscape
                        | RuleId::McpJsonRpcArgsToFsTraversal
                ) && !is_path_prep_sink(sname) =>
                {
                    return false;
                }
                _ => {}
            }
        }
    } else if let Some(sb) = func.blocks.iter().find(|b| b.id == sink_block) {
        for s in sb.stmts.iter().skip(stmt_idx + 1) {
            match s {
                IrStmt::Guard { fact, .. }
                    if fact.reason.contains("starts_with")
                        || fact.sanitizes.intersects(TaintMask::PATH) =>
                {
                    return true;
                }
                IrStmt::Sink {
                    rule,
                    sink_name: sname,
                    statically_safe_reason: None,
                    ..
                } if matches!(
                    rule,
                    RuleId::PathTraversal
                        | RuleId::ZipSlipTraversal
                        | RuleId::McpWorkspaceEscape
                        | RuleId::McpJsonRpcArgsToFsTraversal
                ) && !is_path_prep_sink(sname) =>
                {
                    return false;
                }
                _ => {}
            }
        }
    }

    if cfg.is_single_block() || cfg.outgoing_edges_by_idx(sink_idx).is_empty() {
        return false;
    }

    // Single O(V+E) DFS from `sink_idx` instead of per-edge / per-block BFS
    let reach_from_sink = cfg.reachable_from_idx(sink_idx);

    let mut guard_edges: FxHashSet<(u32, u32)> = FxHashSet::default();
    for (from, to, edge) in &func.edges {
        if let EdgeKind::RefineTrue(facts) | EdgeKind::RefineFalse(facts) = edge {
            if facts
                .iter()
                .any(|f| f.reason.contains("starts_with") || f.sanitizes.intersects(TaintMask::PATH))
            {
                if let (Some(fi), Some(ti)) = (cfg.block_idx(*from), cfg.block_idx(*to)) {
                    if reach_from_sink[fi] {
                        guard_edges.insert((fi as u32, ti as u32));
                    }
                }
            }
        }
    }

    let mut guard_blocks = vec![false; cfg.num_blocks()];
    let mut has_guard_block = false;
    for (bi, b) in func.blocks.iter().enumerate() {
        if bi == sink_idx || !cfg.is_reachable_idx(bi) || !reach_from_sink[bi] {
            continue;
        }
        if b.stmts.iter().any(|s| {
            matches!(
                s,
                IrStmt::Guard { fact, .. }
                    if fact.reason.contains("starts_with")
                        || fact.sanitizes.intersects(TaintMask::PATH)
            )
        }) {
            guard_blocks[bi] = true;
            has_guard_block = true;
        }
    }

    if guard_edges.is_empty() && !has_guard_block {
        return false;
    }

    // Single O(V+E) guard-avoiding DFS from `sink_idx`: fail if ANY raw I/O sink or normal return
    // in a reachable block (`bi != sink_idx`) can be reached without passing through a guard.
    let mut visited = vec![false; cfg.num_blocks()];
    let mut stack = Vec::with_capacity(cfg.num_blocks().min(32));
    visited[sink_idx] = true;
    stack.push(sink_idx);

    while let Some(u) = stack.pop() {
        for &(v, _) in cfg.outgoing_edges_by_idx(u) {
            let vi = v as usize;
            if guard_blocks[vi] || guard_edges.contains(&(u as u32, v)) {
                continue;
            }
            if !visited[vi] {
                visited[vi] = true;
                if vi != sink_idx && cfg.is_reachable_idx(vi) {
                    let b = &func.blocks[vi];
                    let has_raw_io_sink = b.stmts.iter().any(|s| {
                        matches!(
                            s,
                            IrStmt::Sink {
                                rule:
                                    RuleId::PathTraversal
                                        | RuleId::ZipSlipTraversal
                                        | RuleId::McpWorkspaceEscape
                                        | RuleId::McpJsonRpcArgsToFsTraversal,
                                sink_name: sname,
                                statically_safe_reason: None,
                                ..
                            } if !is_path_prep_sink(sname)
                        )
                    });
                    if has_raw_io_sink {
                        return false;
                    }
                    let is_normal_return = b
                        .stmts
                        .iter()
                        .any(|s| matches!(s, IrStmt::Return { .. }))
                        || (!b.terminates && cfg.outgoing_edges_by_idx(vi).is_empty());
                    if is_normal_return {
                        return false;
                    }
                }
                stack.push(vi);
            }
        }
    }

    true
}
