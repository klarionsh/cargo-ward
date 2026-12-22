//! Lossless Rust AST frontend (`syn` 2.x) lowering source files into `ProgramIr`.
//!
//! Zero code execution, zero `cargo build` required, zero external network calls.
//! Preserves exact line/column spans via `proc-macro2` span-locations.

use crate::ir::{
    BasicBlock, BlockId, EdgeKind, FunctionIr, GuardFact, HardcodedSecretIr, IrStmt, ProgramIr,
    RouteIr, RuleId, SourceSpan, TaintMask,
};
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use syn::spanned::Spanned;
use syn::{
    Attribute, BinOp, Block, Expr, ExprCall, ExprIf, ExprLit, ExprMatch, ExprMethodCall, FnArg,
    Item, ItemFn, ItemImpl, ItemMod, Lit, Pat, Stmt, Type,
};
use walkdir::WalkDir;

pub fn parse_workspace(root: &Path) -> ProgramIr {
    let mut program = ProgramIr::default();
    let mut const_paths: HashMap<String, String> = HashMap::new();
    let mut parsed_files: Vec<(PathBuf, syn::File)> = Vec::new();

    for entry in WalkDir::new(root)
        .follow_links(false)
        .into_iter()
        .filter_entry(|e| !is_ignored_dir(e.file_name().to_str().unwrap_or("")))
        .filter_map(Result::ok)
    {
        if !entry.file_type().is_file() {
            continue;
        }
        let path = entry.path();
        if path.extension().and_then(|s| s.to_str()) != Some("rs") {
            continue;
        }
        let Ok(src) = std::fs::read_to_string(path) else {
            continue;
        };
        let rel = path
            .strip_prefix(root)
            .unwrap_or(path)
            .display()
            .to_string();
        let hash = hex::encode(Sha256::digest(src.as_bytes()));
        program.file_hashes.insert((rel, hash));

        match syn::parse_file(&src) {
            Ok(ast) => {
                program.files_parsed += 1;
                collect_const_strings(&ast.items, "", &mut const_paths);
                parsed_files.push((path.to_path_buf(), ast));
            }
            Err(err) => {
                program
                    .parse_errors
                    .push(format!("{}: {}", path.display(), err));
            }
        }
    }

    for (file_path, ast) in parsed_files {
        let mut ctx = FileLoweringCtx {
            file: file_path,
            const_paths: &const_paths,
            program: &mut program,
        };
        ctx.visit_items(&ast.items, "", false);
    }

    program
}

fn is_ignored_dir(name: &str) -> bool {
    matches!(
        name,
        "target" | ".git" | "node_modules" | ".venv" | "dist" | "build" | "vendor"
    )
}

fn collect_const_strings(items: &[Item], prefix: &str, out: &mut HashMap<String, String>) {
    for item in items {
        match item {
            Item::Const(c) => {
                if let Expr::Lit(ExprLit {
                    lit: Lit::Str(s), ..
                }) = &*c.expr
                {
                    let val = s.value();
                    let name = c.ident.to_string();
                    out.insert(name.clone(), val.clone());
                    if !prefix.is_empty() {
                        out.insert(format!("{prefix}::{name}"), val);
                    }
                }
            }
            Item::Mod(ItemMod {
                ident,
                content: Some((_, sub_items)),
                ..
            }) => {
                let next = if prefix.is_empty() {
                    ident.to_string()
                } else {
                    format!("{prefix}::{ident}")
                };
                collect_const_strings(sub_items, &next, out);
            }
            _ => {}
        }
    }
}

struct FileLoweringCtx<'a> {
    file: PathBuf,
    const_paths: &'a HashMap<String, String>,
    program: &'a mut ProgramIr,
}

impl<'a> FileLoweringCtx<'a> {
    fn span_of<T: Spanned>(&self, node: &T) -> SourceSpan {
        let s = node.span().start();
        SourceSpan {
            file: self.file.clone(),
            line: s.line,
            col: s.column + 1,
        }
    }

    fn visit_items(&mut self, items: &[Item], mod_prefix: &str, in_test_mod: bool) {
        for item in items {
            match item {
                Item::Mod(m) => {
                    let is_test = in_test_mod || has_test_attr(&m.attrs);
                    if let Some((_, ref sub)) = m.content {
                        let next = if mod_prefix.is_empty() {
                            m.ident.to_string()
                        } else {
                            format!("{mod_prefix}::{}", m.ident)
                        };
                        self.visit_items(sub, &next, is_test);
                    }
                }
                Item::Fn(f) => {
                    let is_test = in_test_mod || has_test_attr(&f.attrs);
                    self.lower_item_fn(f, mod_prefix, is_test);
                }
                Item::Impl(ItemImpl {
                    self_ty, items, attrs, ..
                }) => {
                    let is_test = in_test_mod || has_test_attr(attrs);
                    let ty_name = type_short_name(self_ty);
                    let next = if mod_prefix.is_empty() {
                        ty_name
                    } else {
                        format!("{mod_prefix}::{ty_name}")
                    };
                    for ii in items {
                        if let syn::ImplItem::Fn(m) = ii {
                            let m_test = is_test || has_test_attr(&m.attrs);
                            self.lower_fn_parts(
                                &m.sig.ident.to_string(),
                                &next,
                                &m.attrs,
                                &m.sig.inputs,
                                &m.block,
                                m_test,
                                self.span_of(&m.sig.ident),
                            );
                        }
                    }
                }
                Item::Const(c) if !in_test_mod && !has_test_attr(&c.attrs) => {
                    self.check_hardcoded_secret_expr(&c.ident.to_string(), &c.expr);
                }
                Item::Static(st) if !in_test_mod && !has_test_attr(&st.attrs) => {
                    self.check_hardcoded_secret_expr(&st.ident.to_string(), &st.expr);
                }
                _ => {}
            }
        }
    }

    fn check_hardcoded_secret_expr(&mut self, ident_name: &str, expr: &Expr) {
        if let Expr::Lit(ExprLit {
            lit: Lit::Str(ls), ..
        }) = expr
        {
            let val = ls.value();
            if let Some(kind) = detect_hardcoded_secret_literal(ident_name, &val) {
                let preview = if val.len() > 14 {
                    format!("{}...", &val[..10])
                } else {
                    "***".into()
                };
                self.program.hardcoded_secrets.push(HardcodedSecretIr {
                    kind: kind.into(),
                    snippet: format!("{ident_name} = \"{preview}\""),
                    span: self.span_of(ls),
                });
            }
        }
    }

    fn lower_item_fn(&mut self, f: &ItemFn, mod_prefix: &str, is_test: bool) {
        let name = f.sig.ident.to_string();
        // Extract Actix/Rocket attribute routes (e.g. `#[post("/api/users")]`)
        if !is_test {
            for attr in &f.attrs {
                if let Some((method, path)) = parse_route_attribute(attr) {
                    self.program.routes.push(RouteIr {
                        method,
                        path,
                        handler_symbol: name.clone(),
                        middleware_auth: false,
                        middleware_csrf: false,
                        span: self.span_of(attr),
                    });
                }
            }
        }
        self.lower_fn_parts(
            &name,
            mod_prefix,
            &f.attrs,
            &f.sig.inputs,
            &f.block,
            is_test,
            self.span_of(&f.sig.ident),
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_fn_parts(
        &mut self,
        name: &str,
        mod_prefix: &str,
        _attrs: &[Attribute],
        inputs: &syn::punctuated::Punctuated<FnArg, syn::Token![,]>,
        block: &Block,
        is_test: bool,
        span: SourceSpan,
    ) {
        let qualified_name = if mod_prefix.is_empty() {
            name.to_string()
        } else {
            format!("{mod_prefix}::{name}")
        };

        let mut builder = CfgBuilder::new(self.file.clone(), self.const_paths);
        let entry = builder.new_block();
        let mut params = Vec::new();
        let mut is_handler_like = false;
        let mut has_auth_extractor = false;

        for arg in inputs {
            if let FnArg::Typed(pt) = arg {
                let ty_str = type_to_compact_string(&pt.ty);
                let bound_vars = collect_pat_idents(&pt.pat);
                for v in &bound_vars {
                    params.push(v.clone());
                }
                if is_auth_extractor_type(&ty_str) {
                    has_auth_extractor = true;
                    is_handler_like = true;
                }
                if is_web_source_type(&ty_str) {
                    is_handler_like = true;
                    for v in &bound_vars {
                        builder.push_stmt(
                            entry,
                            IrStmt::TaintSource {
                                var: v.clone(),
                                mask: TaintMask::ALL_INPUT,
                                label: format!("HTTP extractor `{ty_str}`"),
                                span: self.span_of(pt),
                            },
                        );
                    }
                } else {
                    // Tag parameters that represent cryptographic secrets/HMACs/tokens
                    for v in &bound_vars {
                        if is_secret_var_name(v) {
                            builder.push_stmt(
                                entry,
                                IrStmt::SecretSource {
                                    var: v.clone(),
                                    label: format!("secret parameter `{v}`"),
                                    span: self.span_of(pt),
                                },
                            );
                        }
                    }
                }
            }
        }

        // Lower function body into CFG blocks + extract Axum routes & secrets
        builder.is_handler_like = is_handler_like;
        builder.is_test = is_test;
        let _exit = builder.lower_block(entry, block);

        if !is_test {
            self.program.routes.extend(builder.discovered_routes);
            self.program
                .hardcoded_secrets
                .extend(builder.hardcoded_secrets);
        }

        self.program.functions.push(FunctionIr {
            name: name.to_string(),
            qualified_name,
            file: self.file.clone(),
            span,
            params,
            is_handler_like,
            is_test,
            has_auth_extractor,
            entry,
            blocks: builder.blocks,
            edges: builder.edges,
        });
    }
}

struct CfgBuilder<'a> {
    file: PathBuf,
    const_paths: &'a HashMap<String, String>,
    blocks: Vec<BasicBlock>,
    edges: Vec<(BlockId, BlockId, EdgeKind)>,
    discovered_routes: Vec<RouteIr>,
    hardcoded_secrets: Vec<HardcodedSecretIr>,
    is_handler_like: bool,
    is_test: bool,
    in_unsafe: bool,
}

impl<'a> CfgBuilder<'a> {
    fn new(file: PathBuf, const_paths: &'a HashMap<String, String>) -> Self {
        Self {
            file,
            const_paths,
            blocks: Vec::new(),
            edges: Vec::new(),
            discovered_routes: Vec::new(),
            hardcoded_secrets: Vec::new(),
            is_handler_like: false,
            is_test: false,
            in_unsafe: false,
        }
    }

    fn span_of<T: Spanned>(&self, node: &T) -> SourceSpan {
        let s = node.span().start();
        SourceSpan {
            file: self.file.clone(),
            line: s.line,
            col: s.column + 1,
        }
    }

    fn new_block(&mut self) -> BlockId {
        let id = self.blocks.len();
        self.blocks.push(BasicBlock {
            id,
            stmts: Vec::new(),
            terminates: false,
        });
        id
    }

    fn push_stmt(&mut self, bid: BlockId, stmt: IrStmt) {
        if !self.blocks[bid].terminates {
            self.blocks[bid].stmts.push(stmt);
        }
    }

    fn add_edge(&mut self, from: BlockId, to: BlockId, kind: EdgeKind) {
        if !self.blocks[from].terminates {
            self.edges.push((from, to, kind));
        }
    }

    fn lower_block(&mut self, mut cur: BlockId, block: &Block) -> BlockId {
        let len = block.stmts.len();
        for (idx, stmt) in block.stmts.iter().enumerate() {
            if self.blocks[cur].terminates {
                break;
            }
            let is_last = idx + 1 == len;
            match stmt {
                Stmt::Local(local) => {
                    let lhs_vars = collect_pat_idents(&local.pat);
                    if let Some(ref init) = local.init {
                        // First check for `let Some(x) = ... else { return ...; }`
                        if let Some((_, ref diverge_expr)) = init.diverge {
                            let diverge_bid = self.new_block();
                            let cont_bid = self.new_block();
                            let facts = extract_let_else_facts(&local.pat, &init.expr);
                            self.add_edge(cur, diverge_bid, EdgeKind::Unconditional);
                            let d_end = self.lower_expr(diverge_bid, diverge_expr);
                            self.blocks[d_end].terminates = true;
                            self.add_edge(cur, cont_bid, EdgeKind::RefineTrue(facts));
                            cur = cont_bid;
                        }
                        cur = self.lower_assignment(cur, &lhs_vars, &init.expr, self.span_of(local));
                    }
                }
                Stmt::Expr(expr, semi) => {
                    cur = self.lower_expr(cur, expr);
                    if is_last && semi.is_none() {
                        let vars = collect_expr_idents(expr);
                        if !vars.is_empty() {
                            self.push_stmt(
                                cur,
                                IrStmt::Return {
                                    vars,
                                    span: self.span_of(expr),
                                },
                            );
                        }
                    }
                }
                Stmt::Macro(m) => {
                    self.inspect_macro(cur, &m.mac);
                }
                Stmt::Item(_) => {}
            }
        }
        cur
    }

    fn lower_assignment(
        &mut self,
        mut cur: BlockId,
        lhs_vars: &[String],
        rhs: &Expr,
        span: SourceSpan,
    ) -> BlockId {
        // Check for hardcoded secrets in local `let secret = "..."`
        if !self.is_test && lhs_vars.len() == 1 {
            if let Expr::Lit(ExprLit {
                lit: Lit::Str(ls), ..
            }) = rhs
            {
                let val = ls.value();
                if let Some(kind) = detect_hardcoded_secret_literal(&lhs_vars[0], &val) {
                    let preview = if val.len() > 14 {
                        format!("{}...", &val[..10])
                    } else {
                        "***".into()
                    };
                    self.hardcoded_secrets.push(HardcodedSecretIr {
                        kind: kind.into(),
                        snippet: format!("{} = \"{preview}\"", lhs_vars[0]),
                        span: self.span_of(ls),
                    });
                }
            }
        }

        // First lower subexpressions inside RHS so sinks/branches/routers are recorded
        cur = self.lower_expr(cur, rhs);

        let rhs_vars = collect_expr_idents(rhs);
        let is_dyn = expr_is_dynamic_format(rhs);
        let callee = expr_primary_callee(rhs);
        let (sanitizes, guard_note) = infer_expr_sanitization(rhs);

        for lhs in lhs_vars {
            if is_secret_var_name(lhs) {
                self.push_stmt(
                    cur,
                    IrStmt::SecretSource {
                        var: lhs.clone(),
                        label: format!("secret binding `{lhs}`"),
                        span: span.clone(),
                    },
                );
            }
            // Special check: `std::env::args()` introduces untrusted input (CLI file paths are intentional in local CLIs,
            // so exclude PATH from CLI args while keeping SQLi/CMD/SSRF/REDIRECT checks active).
            if expr_is_env_args(rhs) {
                self.push_stmt(
                    cur,
                    IrStmt::TaintSource {
                        var: lhs.clone(),
                        mask: TaintMask::ALL_INPUT.difference(TaintMask::PATH),
                        label: "CLI argument (`std::env::args`)".into(),
                        span: span.clone(),
                    },
                );
                continue;
            }
            self.push_stmt(
                cur,
                IrStmt::Assign {
                    lhs: lhs.clone(),
                    rhs_vars: rhs_vars.clone(),
                    callee: callee.clone(),
                    is_dynamic_format: is_dyn,
                    sanitizes,
                    guard_note: guard_note.clone(),
                    span: span.clone(),
                },
            );
        }
        cur
    }

    fn lower_expr(&mut self, mut cur: BlockId, expr: &Expr) -> BlockId {
        if self.blocks[cur].terminates {
            return cur;
        }
        match expr {
            Expr::Block(eb) => self.lower_block(cur, &eb.block),
            Expr::Async(ea) => self.lower_block(cur, &ea.block),
            Expr::Unsafe(eu) => {
                let prev = self.in_unsafe;
                self.in_unsafe = true;
                let out = self.lower_block(cur, &eu.block);
                self.in_unsafe = prev;
                out
            }
            Expr::If(ExprIf {
                cond,
                then_branch,
                else_branch,
                ..
            }) => {
                cur = self.lower_expr(cur, cond);
                let (true_facts, false_facts) = extract_condition_guards(cond);

                let then_bid = self.new_block();
                let merge_bid = self.new_block();

                self.add_edge(cur, then_bid, EdgeKind::RefineTrue(true_facts));
                let then_end = self.lower_block(then_bid, then_branch);
                if !self.blocks[then_end].terminates {
                    self.add_edge(then_end, merge_bid, EdgeKind::Unconditional);
                }

                if let Some((_, else_expr)) = else_branch {
                    let else_bid = self.new_block();
                    self.add_edge(cur, else_bid, EdgeKind::RefineFalse(false_facts));
                    let else_end = self.lower_expr(else_bid, else_expr);
                    if !self.blocks[else_end].terminates {
                        self.add_edge(else_end, merge_bid, EdgeKind::Unconditional);
                    }
                    if self.blocks[then_end].terminates && self.blocks[else_end].terminates {
                        self.blocks[merge_bid].terminates = true;
                    }
                } else {
                    self.add_edge(cur, merge_bid, EdgeKind::RefineFalse(false_facts));
                }
                merge_bid
            }
            Expr::Match(ExprMatch { expr: scrut, arms, .. }) => {
                cur = self.lower_expr(cur, scrut);
                let merge_bid = self.new_block();
                let mut all_term = !arms.is_empty();
                for arm in arms {
                    let arm_bid = self.new_block();
                    let arm_facts = extract_match_arm_facts(scrut, &arm.pat);
                    self.add_edge(cur, arm_bid, EdgeKind::RefineTrue(arm_facts));
                    let arm_end = self.lower_expr(arm_bid, &arm.body);
                    if !self.blocks[arm_end].terminates {
                        all_term = false;
                        self.add_edge(arm_end, merge_bid, EdgeKind::Unconditional);
                    }
                }
                if all_term {
                    self.blocks[merge_bid].terminates = true;
                }
                merge_bid
            }
            Expr::While(ew) => {
                cur = self.lower_expr(cur, &ew.cond);
                let body_bid = self.new_block();
                let exit_bid = self.new_block();
                self.add_edge(cur, body_bid, EdgeKind::Unconditional);
                self.add_edge(cur, exit_bid, EdgeKind::Unconditional);
                let b_end = self.lower_block(body_bid, &ew.body);
                self.add_edge(b_end, exit_bid, EdgeKind::Unconditional);
                exit_bid
            }
            Expr::ForLoop(ef) => {
                cur = self.lower_expr(cur, &ef.expr);
                let body_bid = self.new_block();
                let exit_bid = self.new_block();
                self.add_edge(cur, body_bid, EdgeKind::Unconditional);
                self.add_edge(cur, exit_bid, EdgeKind::Unconditional);
                // Propagate iterable taint into loop binding
                let lhs_vars = collect_pat_idents(&ef.pat);
                let rhs_vars = collect_expr_idents(&ef.expr);
                for v in lhs_vars {
                    self.push_stmt(
                        body_bid,
                        IrStmt::Assign {
                            lhs: v,
                            rhs_vars: rhs_vars.clone(),
                            callee: None,
                            is_dynamic_format: false,
                            sanitizes: TaintMask::EMPTY,
                            guard_note: None,
                            span: self.span_of(&ef.pat),
                        },
                    );
                }
                let b_end = self.lower_block(body_bid, &ef.body);
                self.add_edge(b_end, exit_bid, EdgeKind::Unconditional);
                exit_bid
            }
            Expr::Loop(el) => {
                let body_bid = self.new_block();
                let exit_bid = self.new_block();
                self.add_edge(cur, body_bid, EdgeKind::Unconditional);
                let b_end = self.lower_block(body_bid, &el.body);
                self.add_edge(b_end, exit_bid, EdgeKind::Unconditional);
                exit_bid
            }
            Expr::Return(er) => {
                if let Some(ref inner) = er.expr {
                    cur = self.lower_expr(cur, inner);
                    let vars = collect_expr_idents(inner);
                    self.push_stmt(
                        cur,
                        IrStmt::Return {
                            vars,
                            span: self.span_of(er),
                        },
                    );
                }
                self.blocks[cur].terminates = true;
                cur
            }
            Expr::Try(et) => {
                // `expr?` — if `expr` is a call to a validator/auth helper, emit checked call
                cur = self.lower_expr(cur, &et.expr);
                if let Some((callee, args)) = extract_call_and_args(&et.expr) {
                    self.push_stmt(
                        cur,
                        IrStmt::Call {
                            callee: callee.clone(),
                            args: args.clone(),
                            checked_error: true,
                            span: self.span_of(et),
                        },
                    );
                    if let Some(fact) = infer_checked_call_guard(&callee, &args) {
                        self.push_stmt(
                            cur,
                            IrStmt::Guard {
                                fact,
                                span: self.span_of(et),
                            },
                        );
                    }
                }
                cur
            }
            Expr::Await(ea) => self.lower_expr(cur, &ea.base),
            Expr::Reference(er) => self.lower_expr(cur, &er.expr),
            Expr::Paren(ep) => self.lower_expr(cur, &ep.expr),
            Expr::Unary(eu) => self.lower_expr(cur, &eu.expr),
            Expr::Cast(ec) => self.lower_expr(cur, &ec.expr),
            Expr::Assign(ea) => {
                let lhs = collect_expr_idents(&ea.left);
                self.lower_assignment(cur, &lhs, &ea.right, self.span_of(ea))
            }
            Expr::Binary(eb) => {
                cur = self.lower_expr(cur, &eb.left);
                cur = self.lower_expr(cur, &eb.right);
                if matches!(eb.op, BinOp::Eq(_) | BinOp::Ne(_)) {
                    let lhs_is_meta = expr_is_length_or_literal(&eb.left) || expr_is_non_secret_field(&eb.left);
                    let rhs_is_meta = expr_is_length_or_literal(&eb.right) || expr_is_non_secret_field(&eb.right);
                    if !lhs_is_meta && !rhs_is_meta {
                        let lhs_vars = collect_expr_idents(&eb.left);
                        let rhs_vars = collect_expr_idents(&eb.right);
                        if !lhs_vars.is_empty() && !rhs_vars.is_empty() {
                            self.push_stmt(
                                cur,
                                IrStmt::EqualityCheck {
                                    lhs_vars,
                                    rhs_vars,
                                    snippet: compact_expr_snippet(expr),
                                    span: self.span_of(eb),
                                },
                            );
                        }
                    }
                }
                cur
            }
            Expr::Index(ei) => {
                cur = self.lower_expr(cur, &ei.expr);
                cur = self.lower_expr(cur, &ei.index);
                // String-literal indexing (`serde_json::Value["key"]`) and chained Value array lookups
                // (`val["items"]["data"][0]`) return `&Value::Null` and never panic in Rust.
                if self.is_handler_like
                    && !self.is_test
                    && !expr_is_string_literal(&ei.index)
                    && !expr_is_json_index_chain(&ei.expr)
                {
                    let mut vars = collect_expr_idents(&ei.expr);
                    vars.extend(collect_expr_idents(&ei.index));
                    if !vars.is_empty() {
                        self.push_stmt(
                            cur,
                            IrStmt::Sink {
                                rule: RuleId::RemotePanicDos,
                                sink_name: format!("slice/index `{}`", compact_expr_snippet(expr)),
                                arg_vars: vars,
                                statically_safe_reason: None,
                                span: self.span_of(ei),
                            },
                        );
                    }
                }
                cur
            }
            Expr::Call(ec) => {
                cur = self.lower_call_expr(cur, ec);
                cur
            }
            Expr::MethodCall(emc) => {
                cur = self.lower_method_call_expr(cur, emc);
                cur
            }
            Expr::Macro(em) => {
                self.inspect_macro(cur, &em.mac);
                cur
            }
            Expr::Tuple(et) => {
                for e in &et.elems {
                    cur = self.lower_expr(cur, e);
                }
                cur
            }
            Expr::Struct(es) => {
                for f in &es.fields {
                    cur = self.lower_expr(cur, &f.expr);
                }
                cur
            }
            Expr::Closure(ec) => self.lower_expr(cur, &ec.body),
            _ => cur,
        }
    }

    fn lower_call_expr(&mut self, mut cur: BlockId, ec: &ExprCall) -> BlockId {
        for arg in &ec.args {
            cur = self.lower_expr(cur, arg);
        }
        let callee = expr_path_string(&ec.func);
        let all_arg_vars: Vec<String> = ec.args.iter().flat_map(collect_expr_idents).collect();
        let span = self.span_of(ec);

        // Emit call for interprocedural auth/CSRF tracking
        if !callee.is_empty() {
            self.push_stmt(
                cur,
                IrStmt::Call {
                    callee: callee.clone(),
                    args: all_arg_vars.clone(),
                    checked_error: false,
                    span: span.clone(),
                },
            );
        }

        // Check security sinks by canonical Rust path
        let short = callee.rsplit("::").next().unwrap_or(&callee);

        // 1. SQL Injection sinks
        if matches!(
            callee.as_str(),
            "sqlx::raw_sql"
                | "sqlx::query"
                | "sqlx::query_as"
                | "sqlx::query_scalar"
                | "diesel::sql_query"
                | "raw_sql"
                | "sql_query"
        ) {
            if let Some(first_arg) = ec.args.first() {
                if expr_is_string_literal(first_arg) {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::SqlInjection,
                            sink_name: callee.clone(),
                            arg_vars: Vec::new(),
                            statically_safe_reason: Some(
                                "compile-time literal SQL query string".into(),
                            ),
                            span,
                        },
                    );
                } else {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::SqlInjection,
                            sink_name: callee.clone(),
                            arg_vars: collect_expr_idents(first_arg),
                            statically_safe_reason: None,
                            span,
                        },
                    );
                }
            }
            return cur;
        }

        // 2. Path traversal / filesystem sinks
        if matches!(
            callee.as_str(),
            "fs::read"
                | "fs::read_to_string"
                | "fs::write"
                | "fs::remove_file"
                | "fs::remove_dir_all"
                | "fs::metadata"
                | "std::fs::read"
                | "std::fs::read_to_string"
                | "std::fs::write"
                | "std::fs::remove_file"
                | "tokio::fs::read"
                | "tokio::fs::read_to_string"
                | "tokio::fs::write"
                | "tokio::fs::remove_file"
                | "File::open"
                | "File::create"
                | "std::fs::File::open"
                | "tokio::fs::File::open"
        ) {
            if let Some(first_arg) = ec.args.first() {
                if !expr_is_string_literal(first_arg) {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::PathTraversal,
                            sink_name: callee.clone(),
                            arg_vars: collect_expr_idents(first_arg),
                            statically_safe_reason: None,
                            span,
                        },
                    );
                }
            }
            return cur;
        }

        // 3. OS Command Injection sinks
        if matches!(
            callee.as_str(),
            "Command::new" | "std::process::Command::new" | "tokio::process::Command::new"
        ) {
            if let Some(first_arg) = ec.args.first() {
                if !expr_is_string_literal(first_arg) {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::CommandInjection,
                            sink_name: callee.clone(),
                            arg_vars: collect_expr_idents(first_arg),
                            statically_safe_reason: None,
                            span,
                        },
                    );
                }
            }
            return cur;
        }

        // 4. SSRF sinks
        if matches!(
            callee.as_str(),
            "reqwest::get"
                | "TcpStream::connect"
                | "std::net::TcpStream::connect"
                | "tokio::net::TcpStream::connect"
                | "UdpSocket::connect"
        ) {
            if let Some(first_arg) = ec.args.first() {
                if !expr_is_string_literal(first_arg) {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::Ssrf,
                            sink_name: callee.clone(),
                            arg_vars: collect_expr_idents(first_arg),
                            statically_safe_reason: None,
                            span,
                        },
                    );
                }
            }
            return cur;
        }

        // 5. Open Redirect sinks
        if matches!(
            callee.as_str(),
            "Redirect::to"
                | "Redirect::permanent"
                | "Redirect::temporary"
                | "axum::response::Redirect::to"
        ) {
            if let Some(first_arg) = ec.args.first() {
                if expr_is_string_literal(first_arg) || expr_is_safe_relative_format(first_arg) {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::OpenRedirect,
                            sink_name: callee.clone(),
                            arg_vars: Vec::new(),
                            statically_safe_reason: Some(
                                "compile-time fixed relative-path prefix (cannot alter scheme or host)".into(),
                            ),
                            span,
                        },
                    );
                } else {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::OpenRedirect,
                            sink_name: callee.clone(),
                            arg_vars: collect_expr_idents(first_arg),
                            statically_safe_reason: None,
                            span,
                        },
                    );
                }
            }
            return cur;
        }

        // 6. Unbounded binary deserialization (bincode OOM DoS on untrusted bytes)
        if matches!(
            callee.as_str(),
            "bincode::deserialize"
                | "bincode::deserialize_from"
                | "bincode::serde::decode_from_slice"
        ) {
            if let Some(first_arg) = ec.args.first() {
                if !expr_is_string_literal(first_arg) {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::UnboundedDeserialization,
                            sink_name: callee.clone(),
                            arg_vars: collect_expr_idents(first_arg),
                            statically_safe_reason: None,
                            span,
                        },
                    );
                }
            }
            return cur;
        }

        // 7. Permissive CORS (`CorsLayer::permissive()`)
        if callee == "CorsLayer::permissive" || callee == "tower_http::cors::CorsLayer::permissive" {
            self.push_stmt(
                cur,
                IrStmt::ConfigFinding {
                    rule: RuleId::PermissiveCors,
                    detail: "CorsLayer::permissive() allows any origin, method and header.".into(),
                    witness: "Cross-origin requests from arbitrary untrusted domains are permitted.".into(),
                    span,
                },
            );
            return cur;
        }

        // 8. Unsafe memory sinks when inside `unsafe { ... }`
        if self.in_unsafe
            && matches!(
                short,
                "from_raw_parts"
                    | "from_raw_parts_mut"
                    | "transmute"
                    | "copy_nonoverlapping"
                    | "write_bytes"
            )
        {
            self.push_stmt(
                cur,
                IrStmt::Sink {
                    rule: RuleId::UnsafeTaintedReach,
                    sink_name: format!("unsafe {callee}"),
                    arg_vars: all_arg_vars,
                    statically_safe_reason: None,
                    span,
                },
            );
        }

        cur
    }

    fn lower_method_call_expr(&mut self, mut cur: BlockId, emc: &ExprMethodCall) -> BlockId {
        // Detect Axum Router chains before recursing
        let method = emc.method.to_string();
        let routes_before = self.discovered_routes.len();
        if method == "route" && emc.args.len() >= 2 {
            self.extract_axum_route(emc);
        }

        cur = self.lower_expr(cur, &emc.receiver);
        for arg in &emc.args {
            cur = self.lower_expr(cur, arg);
        }

        // Propagate Axum `.route_layer(...)` / `.layer(...)` auth middleware to routes in this builder chain
        if matches!(method.as_str(), "route_layer" | "layer") && !emc.args.is_empty() {
            let layer_txt = compact_expr_snippet(&emc.args[0]).to_ascii_lowercase();
            let is_auth_layer = layer_txt.contains("auth")
                || layer_txt.contains("session")
                || layer_txt.contains("jwt")
                || layer_txt.contains("bearer");
            if is_auth_layer {
                for r in &mut self.discovered_routes[routes_before..] {
                    r.middleware_auth = true;
                }
            }
        }

        // Propagate Axum `.nest("/prefix", sub_router)` prefix onto nested routes
        if method == "nest" && emc.args.len() >= 2 {
            if let Some(prefix) = resolve_route_path_expr(&emc.args[0], self.const_paths) {
                let p_trim = prefix.trim_end_matches('/');
                if !p_trim.is_empty() {
                    // Only prefix routes discovered inside the 2nd arg (the nested sub-router)
                    for r in &mut self.discovered_routes[routes_before..] {
                        if !r.path.starts_with(p_trim) {
                            r.path = format!("{p_trim}{}", r.path);
                        }
                    }
                }
            }
        }

        // Detect `allow_origin(Any)` combined with `allow_credentials(true)`
        if method == "allow_credentials" && !emc.args.is_empty() {
            let arg_txt = compact_expr_snippet(&emc.args[0]).to_ascii_lowercase();
            let recv_txt = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
            if arg_txt.contains("true")
                && (recv_txt.contains("allow_origin(any") || recv_txt.contains("permissive"))
            {
                self.push_stmt(
                    cur,
                    IrStmt::ConfigFinding {
                        rule: RuleId::PermissiveCors,
                        detail: "CORS allows wildcard origin (`Any`) together with `allow_credentials(true)`.".into(),
                        witness: "Any external origin can send authenticated cross-site requests with cookies/credentials.".into(),
                        span: self.span_of(emc),
                    },
                );
            }
        }

        let span = self.span_of(emc);
        let recv_vars = collect_expr_idents(&emc.receiver);
        let arg_vars: Vec<String> = emc.args.iter().flat_map(collect_expr_idents).collect();

        // Emit method call for interprocedural tracking
        self.push_stmt(
            cur,
            IrStmt::Call {
                callee: method.clone(),
                args: arg_vars.clone(),
                checked_error: false,
                span: span.clone(),
            },
        );

        // 1. Rust's infamous `PathBuf::join(tainted)` / `PathBuf::push(tainted)` absolute-path overwrite trap
        if matches!(method.as_str(), "join" | "push") && emc.args.len() == 1 {
            let recv_text = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
            let looks_like_path = recv_text.contains("path")
                || recv_text.contains("dir")
                || recv_text.contains("root")
                || recv_text.contains("base")
                || recv_text.contains("upload")
                || recv_text.contains("file");
            if looks_like_path && !expr_is_string_literal(&emc.args[0]) {
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::PathTraversal,
                        sink_name: format!("PathBuf::{method}"),
                        arg_vars: collect_expr_idents(&emc.args[0]),
                        statically_safe_reason: None,
                        span,
                    },
                );
                return cur;
            }
        }

        // 2. Dynamic SQL execution methods (`conn.execute(&tainted)`, `execute_batch`, `simple_query`, `query_raw`)
        if matches!(
            method.as_str(),
            "execute_batch" | "simple_query" | "query_raw" | "raw_sql"
        ) {
            if let Some(first_arg) = emc.args.first() {
                if expr_is_string_literal(first_arg) {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::SqlInjection,
                            sink_name: format!(".{method}()"),
                            arg_vars: Vec::new(),
                            statically_safe_reason: Some("static literal SQL statement".into()),
                            span,
                        },
                    );
                } else {
                    self.push_stmt(
                        cur,
                        IrStmt::Sink {
                            rule: RuleId::SqlInjection,
                            sink_name: format!(".{method}()"),
                            arg_vars: collect_expr_idents(first_arg),
                            statically_safe_reason: None,
                            span,
                        },
                    );
                }
                return cur;
            }
        }

        // 3. Shell-mode Command injection (`Command::new("sh").arg("-c").arg(tainted)`)
        if matches!(method.as_str(), "arg" | "args") && !emc.args.is_empty() {
            let chain_txt = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
            let is_shell_cmd = chain_txt.contains("command::new")
                && (chain_txt.contains("\"sh\"")
                    || chain_txt.contains("\"bash\"")
                    || chain_txt.contains("\"zsh\"")
                    || chain_txt.contains("\"cmd\"")
                    || chain_txt.contains("\"powershell\"")
                    || chain_txt.contains("\"-c\"")
                    || chain_txt.contains("\"/c\""));
            if is_shell_cmd && !expr_is_string_literal(&emc.args[0]) {
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::CommandInjection,
                        sink_name: format!("Command::shell.{method}()"),
                        arg_vars: collect_expr_idents(&emc.args[0]),
                        statically_safe_reason: None,
                        span,
                    },
                );
                return cur;
            }
        }

        // 4. Outbound HTTP client SSRF (`client.get/post/put/delete/request(tainted)`)
        if matches!(
            method.as_str(),
            "get" | "post" | "put" | "patch" | "delete" | "request"
        ) && !emc.args.is_empty()
        {
            let recv_txt = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
            let is_http_client = recv_txt.contains("client")
                || recv_txt.contains("http")
                || recv_txt.contains("reqwest");
            let url_arg_idx = if method == "request" && emc.args.len() >= 2 {
                1
            } else {
                0
            };
            if is_http_client && !expr_is_string_literal(&emc.args[url_arg_idx]) {
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::Ssrf,
                        sink_name: format!("HttpClient::{method}()"),
                        arg_vars: collect_expr_idents(&emc.args[url_arg_idx]),
                        statically_safe_reason: None,
                        span,
                    },
                );
                return cur;
            }
        }

        // 5. Remote panic DoS via `.unwrap()` / `.expect()` directly on tainted expressions inside handlers
        if self.is_handler_like
            && !self.is_test
            && matches!(method.as_str(), "unwrap" | "expect")
            && !recv_vars.is_empty()
        {
            let recv_txt = compact_expr_snippet(&emc.receiver).to_ascii_lowercase();
            // Skip infallible static/system constructors
            if !recv_txt.contains("systemtime")
                && !recv_txt.contains("from_static")
                && !recv_txt.contains("serde_json::to_")
            {
                self.push_stmt(
                    cur,
                    IrStmt::Sink {
                        rule: RuleId::RemotePanicDos,
                        sink_name: format!(".{method}() on untrusted value"),
                        arg_vars: recv_vars,
                        statically_safe_reason: None,
                        span,
                    },
                );
                return cur;
            }
        }

        // 6. Unsafe slice/vec operations (`get_unchecked`, `set_len`) inside `unsafe`
        if self.in_unsafe
            && matches!(
                method.as_str(),
                "get_unchecked" | "get_unchecked_mut" | "set_len"
            )
        {
            let mut vars = recv_vars;
            vars.extend(arg_vars);
            self.push_stmt(
                cur,
                IrStmt::Sink {
                    rule: RuleId::UnsafeTaintedReach,
                    sink_name: format!("unsafe .{method}()"),
                    arg_vars: vars,
                    statically_safe_reason: None,
                    span,
                },
            );
        }

        cur
    }

    fn inspect_macro(&mut self, cur: BlockId, mac: &syn::Macro) {
        let name = mac
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        if matches!(name.as_str(), "assert" | "debug_assert") {
            if let Ok(cond) = syn::parse2::<Expr>(mac.tokens.clone()) {
                let (true_facts, _) = extract_condition_guards(&cond);
                for fact in true_facts {
                    self.push_stmt(
                        cur,
                        IrStmt::Guard {
                            fact,
                            span: self.span_of(mac),
                        },
                    );
                }
            }
        }
    }

    fn extract_axum_route(&mut self, emc: &ExprMethodCall) {
        let raw_path = resolve_route_path_expr(&emc.args[0], self.const_paths);
        let Some(path) = raw_path else {
            return;
        };
        let mut pairs = Vec::new();
        collect_axum_method_handlers(&emc.args[1], &mut pairs);
        let span = self.span_of(emc);
        for (method, handler_symbol) in pairs {
            self.discovered_routes.push(RouteIr {
                method,
                path: path.clone(),
                handler_symbol,
                middleware_auth: false,
                middleware_csrf: false,
                span: span.clone(),
            });
        }
    }
}

fn resolve_route_path_expr(expr: &Expr, consts: &HashMap<String, String>) -> Option<String> {
    match expr {
        Expr::Lit(ExprLit {
            lit: Lit::Str(s), ..
        }) => Some(s.value()),
        Expr::Path(ep) => {
            let full = ep
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect::<Vec<_>>()
                .join("::");
            if let Some(v) = consts.get(&full) {
                return Some(v.clone());
            }
            let short = ep.path.segments.last()?.ident.to_string();
            consts.get(&short).cloned()
        }
        _ => None,
    }
}

fn collect_axum_method_handlers(expr: &Expr, out: &mut Vec<(String, String)>) {
    match expr {
        Expr::Call(ec) => {
            let fname = expr_path_string(&ec.func);
            let short = fname.rsplit("::").next().unwrap_or(&fname);
            let method = match short {
                "get" => Some("GET"),
                "post" => Some("POST"),
                "put" => Some("PUT"),
                "patch" => Some("PATCH"),
                "delete" => Some("DELETE"),
                "head" => Some("HEAD"),
                "options" => Some("OPTIONS"),
                _ => None,
            };
            if let (Some(m), Some(arg0)) = (method, ec.args.first()) {
                let handler = expr_path_string(arg0);
                if !handler.is_empty() {
                    out.push((m.to_string(), handler));
                }
            }
        }
        Expr::MethodCall(emc) => {
            collect_axum_method_handlers(&emc.receiver, out);
            let short = emc.method.to_string();
            let method = match short.as_str() {
                "get" => Some("GET"),
                "post" => Some("POST"),
                "put" => Some("PUT"),
                "patch" => Some("PATCH"),
                "delete" => Some("DELETE"),
                "head" => Some("HEAD"),
                "options" => Some("OPTIONS"),
                _ => None,
            };
            if let (Some(m), Some(arg0)) = (method, emc.args.first()) {
                let handler = expr_path_string(arg0);
                if !handler.is_empty() {
                    out.push((m.to_string(), handler));
                }
            }
        }
        _ => {}
    }
}

fn parse_route_attribute(attr: &Attribute) -> Option<(String, String)> {
    let seg = attr.path().segments.last()?.ident.to_string();
    let method = match seg.as_str() {
        "get" => "GET",
        "post" => "POST",
        "put" => "PUT",
        "patch" => "PATCH",
        "delete" => "DELETE",
        _ => return None,
    };
    let lit: Lit = attr.parse_args().ok()?;
    if let Lit::Str(s) = lit {
        Some((method.to_string(), s.value()))
    } else {
        None
    }
}

fn has_test_attr(attrs: &[Attribute]) -> bool {
    for a in attrs {
        let p = a
            .path()
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect::<Vec<_>>()
            .join("::");
        if p == "test" || p.ends_with("::test") {
            return true;
        }
        if p == "cfg" {
            let tokens = a.meta.require_list().ok().map(|l| l.tokens.to_string());
            if tokens.as_deref().map(|t| t.contains("test")).unwrap_or(false) {
                return true;
            }
        }
    }
    false
}

fn is_web_source_type(ty: &str) -> bool {
    ty.contains("Query<")
        || ty.contains("Path<")
        || ty.contains("Json<")
        || ty.contains("Form<")
        || ty.contains("RawQuery")
        || ty.contains("HeaderMap")
        || ty.contains("Multipart")
        || ty.contains("Bytes")
        || ty.contains("HttpRequest")
        || ty.starts_with("Request")
        || ty.contains("::Request")
}

fn is_auth_extractor_type(ty: &str) -> bool {
    let lower = ty.to_ascii_lowercase();
    lower.contains("authsession")
        || lower.contains("authenticateduser")
        || lower.contains("adminuser")
        || lower.contains("requireauth")
        || lower.contains("currentuser")
        || lower.contains("jwtclaims")
        || lower.contains("sessionuser")
}

fn is_secret_var_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    if lower.ends_with("_len") || lower.ends_with("_count") || lower == "secret_count" {
        return false;
    }
    lower.contains("hmac")
        || lower.contains("signature")
        || lower.contains("expected_mac")
        || lower.contains("provided_mac")
        || lower.contains("token_hash")
        || lower.contains("secret_hash")
        || lower.contains("api_secret")
        || lower.contains("webhook_secret")
        || lower.contains("edge_secret")
        || lower == "expected_sig"
        || lower == "provided_sig"
        || lower == "secret"
}

fn detect_hardcoded_secret_literal(ident: &str, val: &str) -> Option<&'static str> {
    if val.len() < 16 {
        return None;
    }
    if val.starts_with("sk_live_") || val.starts_with("rk_live_") {
        return Some("Stripe live secret key");
    }
    if val.starts_with("AKIA") && val.len() == 20 && val.chars().all(|c| c.is_ascii_alphanumeric()) {
        return Some("AWS IAM access key ID");
    }
    if val.starts_with("ghp_") && val.len() >= 36 {
        return Some("GitHub personal access token");
    }
    if val.starts_with("-----BEGIN RSA PRIVATE KEY-----")
        || val.starts_with("-----BEGIN EC PRIVATE KEY-----")
        || val.starts_with("-----BEGIN OPENSSH PRIVATE KEY-----")
    {
        return Some("Embedded private key PEM");
    }
    let lower = ident.to_ascii_lowercase();
    if (lower.contains("aws_secret") || lower.contains("stripe_secret") || lower.contains("jwt_secret"))
        && !val.contains("example")
        && !val.contains("dummy")
        && !val.contains("test")
        && !val.contains("placeholder")
        && val.len() >= 24
    {
        return Some("Hardcoded API/JWT secret");
    }
    None
}

fn extract_condition_guards(cond: &Expr) -> (Vec<GuardFact>, Vec<GuardFact>) {
    // Handles `!expr` by swapping true/false guard sets
    if let Expr::Unary(syn::ExprUnary {
        op: syn::UnOp::Not(_),
        expr,
        ..
    }) = cond
    {
        let (t, f) = extract_condition_guards(expr);
        return (f, t);
    }

    // Handles `a && b` (both hold on true branch)
    if let Expr::Binary(syn::ExprBinary {
        left,
        op: BinOp::And(_),
        right,
        ..
    }) = cond
    {
        let (mut lt, _) = extract_condition_guards(left);
        let (rt, _) = extract_condition_guards(right);
        lt.extend(rt);
        return (lt, Vec::new());
    }

    // Handles `a || b` (on false branch, BOTH !a and !b hold!)
    if let Expr::Binary(syn::ExprBinary {
        left,
        op: BinOp::Or(_),
        right,
        ..
    }) = cond
    {
        let (_, mut lf) = extract_condition_guards(left);
        let (_, rf) = extract_condition_guards(right);
        lf.extend(rf);
        return (Vec::new(), lf);
    }

    let txt = compact_expr_snippet(cond).to_ascii_lowercase();
    let vars = collect_expr_idents(cond);
    let mut true_facts = Vec::new();
    let mut false_facts = Vec::new();

    // Path traversal / canonicalize containment checks
    if txt.contains("starts_with(") && (txt.contains("base") || txt.contains("root") || txt.contains("dir")) {
        for v in &vars {
            true_facts.push(GuardFact {
                target_var: Some(v.clone()),
                sanitizes: TaintMask::PATH,
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating `starts_with(base)` containment check".into(),
            });
        }
    }
    if txt.contains("contains(\"..\")") || txt.contains("contains(\"/\")") || txt.contains("is_absolute()") {
        for v in &vars {
            false_facts.push(GuardFact {
                target_var: Some(v.clone()),
                sanitizes: TaintMask::PATH,
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating traversal/absolute-path rejection".into(),
            });
        }
    }

    // Open redirect guard (`starts_with('/') && !starts_with("//")`)
    if txt.contains("starts_with('/')") || txt.contains("starts_with(\"/\")") {
        for v in &vars {
            true_facts.push(GuardFact {
                target_var: Some(v.clone()),
                sanitizes: TaintMask::REDIRECT,
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating relative-path redirect guard".into(),
            });
        }
    }

    // SSRF / egress IP guard
    if txt.contains("is_globally_routable")
        || txt.contains("is_allowed_egress")
        || txt.contains("validate_siem")
        || txt.contains("validate_url")
        || txt.contains("validate_origin")
    {
        for v in &vars {
            true_facts.push(GuardFact {
                target_var: Some(v.clone()),
                sanitizes: TaintMask::SSRF,
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating SSRF/egress IP validator".into(),
            });
        }
    }

    // Bounds / UTF-8 char-boundary check clears PANIC and UNSAFE_MEM
    // Handles both positive guards (`if v.len() >= 3 { v[2] }`) and negated early-return guards
    // (`if v.len() < 5 || !v.ends_with(".pdf") { return Err(...); }` / `if parts.len() != 3 { return ...; }`).
    if txt.contains("is_char_boundary") || txt.contains(".len()") {
        let is_negated_bounds = match cond {
            Expr::Binary(eb) => matches!(eb.op, BinOp::Lt(_) | BinOp::Le(_) | BinOp::Ne(_)),
            _ => false,
        };
        let target_vec = if is_negated_bounds {
            &mut false_facts
        } else {
            &mut true_facts
        };
        for v in &vars {
            target_vec.push(GuardFact {
                target_var: Some(v.clone()),
                sanitizes: TaintMask::PANIC.union(TaintMask::UNSAFE_MEM),
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating length/char-boundary bounds check".into(),
            });
        }
    }

    // Auth / CSRF guard calls in `if` conditions
    if txt.contains("verify_csrf") || txt.contains("require_csrf") {
        true_facts.push(GuardFact {
            target_var: None,
            sanitizes: TaintMask::EMPTY,
            establishes_auth: false,
            establishes_csrf: true,
            reason: "dominating CSRF origin check".into(),
        });
    }
    if txt.contains("resolve_session")
        || txt.contains("authenticate")
        || txt.contains("verify_jwt")
        || txt.contains("verify_token")
        || txt.contains("verify_stripe_signature")
    {
        true_facts.push(GuardFact {
            target_var: None,
            sanitizes: TaintMask::EMPTY,
            establishes_auth: true,
            establishes_csrf: false,
            reason: "dominating authentication check".into(),
        });
    }

    // Generic `is_safe*` / `is_valid*` / `allowlist` validator functions
    if txt.contains("is_safe") || txt.contains("is_valid") || txt.contains("allowlist") {
        for v in &vars {
            true_facts.push(GuardFact {
                target_var: Some(v.clone()),
                sanitizes: TaintMask::PATH
                    .union(TaintMask::CMD)
                    .union(TaintMask::SSRF)
                    .union(TaintMask::REDIRECT),
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating allowlist/validation predicate".into(),
            });
        }
    }

    (true_facts, false_facts)
}

fn extract_let_else_facts(pat: &Pat, expr: &Expr) -> Vec<GuardFact> {
    let mut facts = Vec::new();
    let txt = compact_expr_snippet(expr).to_ascii_lowercase();
    let pat_txt = compact_pat_snippet(pat).to_ascii_lowercase();
    if txt.contains("resolve_session")
        || txt.contains("authenticate")
        || txt.contains("auth_fleet")
        || txt.contains("require_auth")
        || txt.contains("verify_token")
        || pat_txt.contains("auth")
    {
        facts.push(GuardFact {
            target_var: None,
            sanitizes: TaintMask::EMPTY,
            establishes_auth: true,
            establishes_csrf: false,
            reason: "dominating `let ... else` session/auth extraction".into(),
        });
    }
    if txt.contains("validate_siem") || txt.contains("validate_url") || txt.contains("validate_origin")
    {
        for v in collect_expr_idents(expr) {
            facts.push(GuardFact {
                target_var: Some(v),
                sanitizes: TaintMask::SSRF,
                establishes_auth: false,
                establishes_csrf: false,
                reason: "dominating `let ... else` URL validation".into(),
            });
        }
    }
    facts
}

fn extract_match_arm_facts(scrut: &Expr, pat: &Pat) -> Vec<GuardFact> {
    let ptxt = compact_pat_snippet(pat);
    if ptxt.starts_with("Ok(") || ptxt.starts_with("Some(") {
        return extract_let_else_facts(pat, scrut);
    }
    Vec::new()
}

fn infer_checked_call_guard(callee: &str, args: &[String]) -> Option<GuardFact> {
    let lower = callee.to_ascii_lowercase();
    if lower.contains("resolve_session")
        || lower.contains("authenticate")
        || lower.contains("require_auth")
        || lower.contains("verify_stripe_signature")
    {
        return Some(GuardFact {
            target_var: None,
            sanitizes: TaintMask::EMPTY,
            establishes_auth: true,
            establishes_csrf: false,
            reason: format!("checked `?` call to `{callee}`"),
        });
    }
    if lower.contains("validate_siem") || lower.contains("validate_url") || lower.contains("validate_origin") {
        return Some(GuardFact {
            target_var: args.first().cloned(),
            sanitizes: TaintMask::SSRF,
            establishes_auth: false,
            establishes_csrf: false,
            reason: format!("checked `?` SSRF validator `{callee}`"),
        });
    }
    None
}

fn infer_expr_sanitization(expr: &Expr) -> (TaintMask, Option<String>) {
    let txt = compact_expr_snippet(expr).to_ascii_lowercase();
    // Safe typed parsing eliminates injection classes (though `.unwrap()` itself is checked separately)
    if txt.contains("uuid::parse_str")
        || txt.contains(".parse::<u")
        || txt.contains(".parse::<i")
        || txt.contains(".parse::<bool")
        || txt.contains(".parse::<f")
    {
        return (
            TaintMask::SQLI
                .union(TaintMask::PATH)
                .union(TaintMask::CMD)
                .union(TaintMask::SSRF)
                .union(TaintMask::REDIRECT),
            Some("strict scalar/UUID type parsing".into()),
        );
    }
    if txt.contains(".file_name()") {
        return (
            TaintMask::PATH,
            Some("Path::file_name() strips directory components".into()),
        );
    }
    if txt.contains("safe_return_to") || expr_is_safe_relative_format(expr) {
        return (
            TaintMask::REDIRECT,
            Some("fixed relative-path prefix or safe_return_to()".into()),
        );
    }
    if txt.contains("sha256") || txt.contains("hex::encode") {
        return (TaintMask::ALL_INPUT, Some("cryptographic hash/hex encoding".into()));
    }
    (TaintMask::EMPTY, None)
}

fn expr_is_env_args(expr: &Expr) -> bool {
    let txt = compact_expr_snippet(expr).to_ascii_lowercase();
    txt.contains("env::args")
}

fn expr_is_string_literal(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(ExprLit {
            lit: Lit::Str(_), ..
        }) => true,
        Expr::Reference(er) => expr_is_string_literal(&er.expr),
        Expr::Paren(ep) => expr_is_string_literal(&ep.expr),
        _ => false,
    }
}

fn expr_is_json_index_chain(expr: &Expr) -> bool {
    match expr {
        Expr::Index(ei) => expr_is_string_literal(&ei.index) || expr_is_json_index_chain(&ei.expr),
        Expr::Reference(er) => expr_is_json_index_chain(&er.expr),
        Expr::Paren(ep) => expr_is_json_index_chain(&ep.expr),
        _ => false,
    }
}

fn expr_is_length_or_literal(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(_) => true,
        Expr::MethodCall(emc) => matches!(
            emc.method.to_string().as_str(),
            "len" | "is_empty" | "count" | "starts_with" | "ends_with" | "contains"
        ),
        Expr::Reference(er) => expr_is_length_or_literal(&er.expr),
        Expr::Paren(ep) => expr_is_length_or_literal(&ep.expr),
        _ => false,
    }
}

/// Returns true if the expression accesses a non-secret metadata field (e.g. `.id`, `.active_ws_id`, `.user_id`).
fn expr_is_non_secret_field(expr: &Expr) -> bool {
    match expr {
        Expr::Field(ef) => {
            if let syn::Member::Named(id) = &ef.member {
                let s = id.to_string();
                return s == "id"
                    || s.ends_with("_id")
                    || s.ends_with("_at")
                    || s.ends_with("_ms")
                    || s == "role"
                    || s == "email"
                    || s == "name"
                    || s == "status"
                    || s == "kind"
                    || s == "mode";
            }
            false
        }
        Expr::Reference(er) => expr_is_non_secret_field(&er.expr),
        Expr::Paren(ep) => expr_is_non_secret_field(&ep.expr),
        _ => false,
    }
}

/// Proves that `format!("/some/fixed/path?...")` starts with a single `/` followed by a fixed ASCII path
/// character (not `/` and not `{`), making scheme/host open-redirect hijacking impossible.
fn expr_is_safe_relative_format(expr: &Expr) -> bool {
    match expr {
        Expr::Reference(er) => expr_is_safe_relative_format(&er.expr),
        Expr::Paren(ep) => expr_is_safe_relative_format(&ep.expr),
        Expr::Macro(em) => {
            let is_fmt = em
                .mac
                .path
                .segments
                .last()
                .map(|s| s.ident == "format")
                .unwrap_or(false);
            if !is_fmt {
                return false;
            }
            if let Some(proc_macro2::TokenTree::Literal(lit)) = em.mac.tokens.clone().into_iter().next() {
                if let Ok(ls) = syn::parse2::<syn::LitStr>(proc_macro2::TokenStream::from(
                    proc_macro2::TokenTree::Literal(lit),
                )) {
                    let s = ls.value();
                    let bytes = s.as_bytes();
                    return bytes.len() >= 2
                        && bytes[0] == b'/'
                        && bytes[1] != b'/'
                        && bytes[1] != b'{'
                        && bytes[1] != b'\\';
                }
            }
            false
        }
        _ => false,
    }
}

fn expr_is_dynamic_format(expr: &Expr) -> bool {
    match expr {
        Expr::Macro(em) => em
            .mac
            .path
            .segments
            .last()
            .map(|s| s.ident == "format")
            .unwrap_or(false),
        Expr::Binary(eb) => matches!(eb.op, BinOp::Add(_)),
        Expr::Reference(er) => expr_is_dynamic_format(&er.expr),
        Expr::Paren(ep) => expr_is_dynamic_format(&ep.expr),
        _ => false,
    }
}

fn expr_primary_callee(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Call(ec) => {
            let p = expr_path_string(&ec.func);
            if p.is_empty() { None } else { Some(p) }
        }
        Expr::MethodCall(emc) => Some(emc.method.to_string()),
        Expr::Try(et) => expr_primary_callee(&et.expr),
        Expr::Await(ea) => expr_primary_callee(&ea.base),
        Expr::Reference(er) => expr_primary_callee(&er.expr),
        Expr::Paren(ep) => expr_primary_callee(&ep.expr),
        _ => None,
    }
}

fn extract_call_and_args(expr: &Expr) -> Option<(String, Vec<String>)> {
    match expr {
        Expr::Call(ec) => Some((
            expr_path_string(&ec.func),
            ec.args.iter().flat_map(collect_expr_idents).collect(),
        )),
        Expr::MethodCall(emc) => Some((
            emc.method.to_string(),
            emc.args.iter().flat_map(collect_expr_idents).collect(),
        )),
        Expr::Await(ea) => extract_call_and_args(&ea.base),
        _ => None,
    }
}

fn expr_path_string(expr: &Expr) -> String {
    match expr {
        Expr::Path(ep) => ep
            .path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect::<Vec<_>>()
            .join("::"),
        _ => String::new(),
    }
}

fn collect_pat_idents(pat: &Pat) -> Vec<String> {
    let mut out = Vec::new();
    fn walk(p: &Pat, out: &mut Vec<String>) {
        match p {
            Pat::Ident(pi) => out.push(pi.ident.to_string()),
            Pat::TupleStruct(pts) => {
                for el in &pts.elems {
                    walk(el, out);
                }
            }
            Pat::Tuple(pt) => {
                for el in &pt.elems {
                    walk(el, out);
                }
            }
            Pat::Struct(ps) => {
                for f in &ps.fields {
                    walk(&f.pat, out);
                }
            }
            Pat::Reference(pr) => walk(&pr.pat, out),
            Pat::Type(pt) => walk(&pt.pat, out),
            Pat::Slice(ps) => {
                for el in &ps.elems {
                    walk(el, out);
                }
            }
            _ => {}
        }
    }
    walk(pat, &mut out);
    out
}

fn collect_expr_idents(expr: &Expr) -> Vec<String> {
    let mut set = HashSet::new();
    let mut out = Vec::new();
    fn walk(e: &Expr, set: &mut HashSet<String>, out: &mut Vec<String>) {
        match e {
            Expr::Path(ep) => {
                if ep.path.segments.len() == 1 {
                    let s = ep.path.segments[0].ident.to_string();
                    if set.insert(s.clone()) {
                        out.push(s);
                    }
                }
            }
            Expr::Field(ef) => {
                // Track base struct variable so `query.email` inherits taint of `query`
                walk(&ef.base, set, out);
            }
            Expr::Call(ec) => {
                for a in &ec.args {
                    walk(a, set, out);
                }
            }
            Expr::MethodCall(emc) => {
                walk(&emc.receiver, set, out);
                for a in &emc.args {
                    walk(a, set, out);
                }
            }
            Expr::Binary(eb) => {
                walk(&eb.left, set, out);
                walk(&eb.right, set, out);
            }
            Expr::Unary(eu) => walk(&eu.expr, set, out),
            Expr::Reference(er) => walk(&er.expr, set, out),
            Expr::Try(et) => walk(&et.expr, set, out),
            Expr::Await(ea) => walk(&ea.base, set, out),
            Expr::Paren(ep) => walk(&ep.expr, set, out),
            Expr::Cast(ec) => walk(&ec.expr, set, out),
            Expr::Index(ei) => {
                walk(&ei.expr, set, out);
                walk(&ei.index, set, out);
            }
            Expr::Macro(em) => {
                // Extract variable references inside `format!("... {x}", y)`
                extract_macro_idents(&em.mac.tokens, set, out);
            }
            Expr::Tuple(et) => {
                for el in &et.elems {
                    walk(el, set, out);
                }
            }
            _ => {}
        }
    }
    walk(expr, &mut set, &mut out);
    out
}

fn extract_macro_idents(
    tokens: &proc_macro2::TokenStream,
    set: &mut HashSet<String>,
    out: &mut Vec<String>,
) {
    for tt in tokens.clone() {
        match tt {
            proc_macro2::TokenTree::Ident(id) => {
                let s = id.to_string();
                if set.insert(s.clone()) {
                    out.push(s);
                }
            }
            proc_macro2::TokenTree::Literal(lit) => {
                let raw = lit.to_string();
                // Extract inline `{var}` captures in Rust format strings
                let bytes = raw.as_bytes();
                let mut i = 0;
                while i + 2 < bytes.len() {
                    if bytes[i] == b'{' && bytes[i + 1] != b'{' {
                        let start = i + 1;
                        let mut j = start;
                        while j < bytes.len()
                            && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_')
                        {
                            j += 1;
                        }
                        if j > start && j < bytes.len() && (bytes[j] == b'}' || bytes[j] == b':') {
                            if let Ok(name) = std::str::from_utf8(&bytes[start..j]) {
                                if set.insert(name.to_string()) {
                                    out.push(name.to_string());
                                }
                            }
                        }
                        i = j;
                    } else {
                        i += 1;
                    }
                }
            }
            proc_macro2::TokenTree::Group(g) => {
                extract_macro_idents(&g.stream(), set, out);
            }
            _ => {}
        }
    }
}

fn type_to_compact_string(ty: &Type) -> String {
    use proc_macro2::TokenStream;
    let mut ts = TokenStream::new();
    quote_tokens_minimal(ty, &mut ts);
    ts.to_string().replace(' ', "")
}

fn quote_tokens_minimal(ty: &Type, out: &mut proc_macro2::TokenStream) {
    match ty {
        Type::Path(tp) => {
            let s = tp
                .path
                .segments
                .iter()
                .map(|seg| {
                    let mut part = seg.ident.to_string();
                    if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                        part.push('<');
                        let inner: Vec<String> = ab
                            .args
                            .iter()
                            .filter_map(|a| match a {
                                syn::GenericArgument::Type(t) => Some(type_to_compact_string(t)),
                                _ => None,
                            })
                            .collect();
                        part.push_str(&inner.join(","));
                        part.push('>');
                    }
                    part
                })
                .collect::<Vec<_>>()
                .join("::");
            if let Ok(parsed) = s.parse::<proc_macro2::TokenStream>() {
                out.extend(parsed);
            }
        }
        Type::Reference(tr) => quote_tokens_minimal(&tr.elem, out),
        _ => {}
    }
}

fn type_short_name(ty: &Type) -> String {
    match ty {
        Type::Path(tp) => tp
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_else(|| "Impl".into()),
        _ => "Impl".into(),
    }
}

fn compact_expr_snippet(expr: &Expr) -> String {
    use syn::visit::Visit;
    struct SnippetVisitor(String);
    impl<'ast> Visit<'ast> for SnippetVisitor {
        fn visit_expr_path(&mut self, i: &'ast syn::ExprPath) {
            if self.0.len() < 96 {
                if !self.0.is_empty() && !self.0.ends_with(['.', ':', '(', '!', ',', ' ']) {
                    self.0.push(' ');
                }
                let joined = i
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect::<Vec<_>>()
                    .join("::");
                self.0.push_str(&joined);
            }
        }
        fn visit_ident(&mut self, i: &'ast syn::Ident) {
            if self.0.len() < 96 {
                if !self.0.is_empty() && !self.0.ends_with(['.', ':', '(', '!']) {
                    self.0.push(' ');
                }
                self.0.push_str(&i.to_string());
            }
        }
        fn visit_lit_str(&mut self, i: &'ast syn::LitStr) {
            if self.0.len() < 96 {
                self.0.push('"');
                self.0.push_str(&i.value().chars().take(24).collect::<String>());
                self.0.push('"');
            }
        }
        fn visit_lit_char(&mut self, i: &'ast syn::LitChar) {
            if self.0.len() < 96 {
                self.0.push('\'');
                self.0.push(i.value());
                self.0.push('\'');
            }
        }
        fn visit_expr_method_call(&mut self, i: &'ast ExprMethodCall) {
            self.visit_expr(&i.receiver);
            self.0.push('.');
            self.0.push_str(&i.method.to_string());
            self.0.push('(');
            for (idx, a) in i.args.iter().enumerate() {
                if idx > 0 {
                    self.0.push(',');
                }
                self.visit_expr(a);
            }
            self.0.push(')');
        }
        fn visit_expr_call(&mut self, i: &'ast ExprCall) {
            self.visit_expr(&i.func);
            self.0.push('(');
            for (idx, a) in i.args.iter().enumerate() {
                if idx > 0 {
                    self.0.push(',');
                }
                self.visit_expr(a);
            }
            self.0.push(')');
        }
        fn visit_expr_binary(&mut self, i: &'ast syn::ExprBinary) {
            self.visit_expr(&i.left);
            match i.op {
                BinOp::Eq(_) => self.0.push_str(" == "),
                BinOp::Ne(_) => self.0.push_str(" != "),
                BinOp::And(_) => self.0.push_str(" && "),
                BinOp::Or(_) => self.0.push_str(" || "),
                _ => self.0.push(' '),
            }
            self.visit_expr(&i.right);
        }
        fn visit_expr_index(&mut self, i: &'ast syn::ExprIndex) {
            self.visit_expr(&i.expr);
            self.0.push('[');
            self.visit_expr(&i.index);
            self.0.push(']');
        }
    }
    let mut v = SnippetVisitor(String::new());
    v.visit_expr(expr);
    v.0
}

fn compact_pat_snippet(pat: &Pat) -> String {
    match pat {
        Pat::Ident(pi) => pi.ident.to_string(),
        Pat::TupleStruct(pts) => {
            let name = pts
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default();
            let inner = pts
                .elems
                .iter()
                .map(compact_pat_snippet)
                .collect::<Vec<_>>()
                .join(",");
            format!("{name}({inner})")
        }
        _ => String::new(),
    }
}
