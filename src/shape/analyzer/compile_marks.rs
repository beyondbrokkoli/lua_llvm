//! Card F6a Stage 2: the pre-expansion marking pass. After the
//! shape-walk fixpoint has stamped `fn_def_sites` (so every bound
//! fn literal's resolution chain is final) and before the checker's
//! first `expand_call`, this pass builds the STATIC call graph over
//! the program's fn literals, finds the recursion SCCs (self-loops
//! and cycles of length >= 2), and stamps the compiled marks per the
//! `CompilePlan`:
//!
//! - `Auto`: every fn in a recursion SCC plus its transitive callees
//!   is compiled; every call site whose callee is compiled is routed
//!   to a direct call. Root/expansion calls to non-recursive helpers
//!   stay inline-expanded — zero drift on the sealed locks.
//! - `Compiled`: every static-call-reachable user fn compiles (a
//!   never-called fn literal stays uncompiled).
//! - `Inline`: nothing marks; W5 stays verbatim.
//!
//! `CompilePlan.overrides` applies per fn node after the mode's rule.

use super::*;
use crate::ast::{Expr, NodeId, Stmt};
use crate::surface::{CompileMode, CompilePlan};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Default, Clone)]
pub(super) struct CompileMarks {
    pub compiled_fns: BTreeSet<NodeId>,
    pub compiled_calls: BTreeSet<NodeId>,
    pub compiled_scc: BTreeMap<NodeId, NodeId>,
    /// Card F6b Stage 2b: each inner closure's parent fn literal — the
    /// static "this env will mint inside a compiled frame" detector
    /// the capture walls read. Keyed by AST node ids only (N1–N4);
    /// never dumped.
    pub fn_parents: BTreeMap<NodeId, NodeId>,
}

/// One fn literal: its node, params, and body (the AST registry the
/// graph scans — independent of the shape walk's own registration).
struct FnEntry {
    body: Vec<Stmt>,
}

struct FnCollector {
    fns: BTreeMap<NodeId, FnEntry>,
    depth: usize,
    /// Root-level call sites: `(site id, callee name)`.
    root_calls: Vec<(NodeId, String)>,
    /// The enclosing literal stack and the child→parent map: an inner
    /// closure's parent fn, so the capture walls can see "this fn's
    /// env will mint inside a compiled frame" statically.
    stack: Vec<NodeId>,
    parents: BTreeMap<NodeId, NodeId>,
}

impl crate::visit::Visitor for FnCollector {
    type Break = std::convert::Infallible;

    fn visit_function(
        &mut self,
        _params: &[String],
        body: &[Stmt],
        id: NodeId,
    ) -> Result<(), Self::Break> {
        self.fns.insert(
            id,
            FnEntry {
                body: body.to_vec(),
            },
        );
        if let Some(&parent) = self.stack.last() {
            self.parents.insert(id, parent);
        }
        self.stack.push(id);
        self.depth += 1;
        let _ = crate::visit::walk_stmts(self, body);
        self.depth -= 1;
        self.stack.pop();
        Ok(())
    }

    fn visit_call(&mut self, callee: &Expr, args: &[Expr], id: NodeId) -> Result<(), Self::Break> {
        if self.depth == 0
            && let Expr::Identifier { name, .. } = callee
        {
            self.root_calls.push((id, name.clone()));
        }
        crate::visit::walk_expr(self, callee)?;
        // Round 2 (audit fix 2): the arguments are part of the walked
        // subtree — a root-level nested call (`fact(fact(3))`,
        // `helper(fact(5))`) must reach this visitor, or its site never
        // lands in `calls` and a compiled callee spuriously refuses W5.
        for a in args {
            crate::visit::walk_expr(self, a)?;
        }
        Ok(())
    }
}

/// Per-fn call scan: one fn body's call sites with their resolved
/// callee fn nodes. Nested fn literals are skipped — their calls
/// belong to the nested fn's own scan. Card F6b Stage 2b (the Ruling
/// 4 lift): the body's OWN fn-literal bindings join the resolution as
/// a local chain overlay — an inner closure's call site inside the
/// body resolves to the inner fn, so the inner closures of a compiled
/// fn mark compiled and ride the compiled route (the once-guard body
/// check, the capture-channel walls, the fat dispatch) like every
/// other compiled callee. The overlay fills as the walk proceeds (a
/// call before its binding resolves past it, the chain's own law).
struct EdgeScanner<'a> {
    chain: &'a BTreeMap<String, Option<NodeId>>,
    root_fns: &'a BTreeMap<String, NodeId>,
    /// The body's own fn-literal bindings, innermost-first resolution
    /// against the creation chain.
    locals: BTreeMap<String, NodeId>,
    /// `(site id, callee fn node)` for every name-resolved call.
    out: Vec<(NodeId, NodeId)>,
}

impl<'a> crate::visit::Visitor for EdgeScanner<'a> {
    type Break = std::convert::Infallible;

    fn visit_function(
        &mut self,
        _params: &[String],
        _body: &[Stmt],
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        Ok(())
    }

    fn visit_local_decl(
        &mut self,
        names: &[String],
        exprs: &[Expr],
        _loc: crate::ast::Loc,
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        for (name, expr) in names.iter().zip(exprs.iter()) {
            if let Expr::Function { .. } = expr {
                self.locals.insert(name.clone(), expr.id());
            }
        }
        for e in exprs {
            crate::visit::walk_expr(self, e)?;
        }
        Ok(())
    }

    fn visit_call(&mut self, callee: &Expr, args: &[Expr], id: NodeId) -> Result<(), Self::Break> {
        if let Expr::Identifier { name, .. } = callee {
            let resolved = self
                .locals
                .get(name)
                .copied()
                .or_else(|| self.chain.get(name).and_then(|c| *c))
                .or_else(|| self.root_fns.get(name).copied());
            if let Some(ptr) = resolved {
                self.out.push((id, ptr));
            }
        }
        for a in args {
            crate::visit::walk_expr(self, a)?;
        }
        Ok(())
    }
}

/// Kosaraju SCC over the static call graph. Every fn maps to its
/// component's representative (the smallest member node id).
fn strongly_connected(
    edges: &BTreeMap<NodeId, BTreeSet<NodeId>>,
    all: &BTreeSet<NodeId>,
) -> (BTreeMap<NodeId, NodeId>, Vec<BTreeSet<NodeId>>) {
    let mut order: Vec<NodeId> = Vec::new();
    let mut seen: BTreeSet<NodeId> = BTreeSet::new();
    for &start in all {
        if seen.contains(&start) {
            continue;
        }
        seen.insert(start);
        let mut stack: Vec<(NodeId, Vec<NodeId>)> = vec![(
            start,
            edges
                .get(&start)
                .cloned()
                .unwrap_or_default()
                .into_iter()
                .collect(),
        )];
        while let Some((node, kids)) = stack.pop() {
            let mut pushed = false;
            let mut kids = kids;
            while let Some(k) = kids.pop() {
                if !seen.contains(&k) {
                    seen.insert(k);
                    let k_kids = edges
                        .get(&k)
                        .cloned()
                        .unwrap_or_default()
                        .into_iter()
                        .collect();
                    stack.push((node, kids));
                    stack.push((k, k_kids));
                    pushed = true;
                    break;
                }
            }
            if !pushed {
                order.push(node);
            }
        }
    }

    let mut redges: BTreeMap<NodeId, BTreeSet<NodeId>> = BTreeMap::new();
    for (f, callees) in edges {
        for c in callees {
            redges.entry(*c).or_default().insert(*f);
        }
    }

    let mut rep: BTreeMap<NodeId, NodeId> = BTreeMap::new();
    let mut components: Vec<BTreeSet<NodeId>> = Vec::new();
    let mut seen2: BTreeSet<NodeId> = BTreeSet::new();
    for &n in order.iter().rev() {
        if seen2.contains(&n) {
            continue;
        }
        let mut comp: BTreeSet<NodeId> = BTreeSet::new();
        comp.insert(n);
        let mut queue: Vec<NodeId> = vec![n];
        while let Some(x) = queue.pop() {
            if let Some(kids) = redges.get(&x) {
                for &k in kids {
                    // The seen2 guard is load-bearing: a node the
                    // reverse sweep already componented must not be
                    // re-swallowed (the {16} then {9,16} leak).
                    if !seen2.contains(&k) && comp.insert(k) {
                        queue.push(k);
                    }
                }
            }
        }
        let r = *comp.iter().min().expect("a component is never empty");
        for m in &comp {
            rep.insert(*m, r);
        }
        seen2.extend(comp.iter().copied());
        components.push(comp);
    }
    (rep, components)
}

pub(super) fn compute(a: &Analyzer, ctx: &AnalysisContext<'_>, plan: &CompilePlan) -> CompileMarks {
    let mut marks = CompileMarks::default();
    if plan.mode == CompileMode::Inline {
        return marks;
    }

    // The fn literal registry + root-level call sites.
    let mut collector = FnCollector {
        fns: BTreeMap::new(),
        depth: 0,
        root_calls: Vec::new(),
        stack: Vec::new(),
        parents: BTreeMap::new(),
    };
    let _ = crate::visit::walk_stmts(&mut collector, ctx.ast);

    // The root fn homes: depth-0 bindings carrying a fn (the chain
    // builder excludes them, so the edge scan reads them here).
    let root_fns: BTreeMap<String, NodeId> = a
        .walk
        .scopes
        .first()
        .map(|scope| {
            scope
                .iter()
                .filter_map(|(n, b)| b.fn_ptr.map(|p| (n.clone(), p)))
                .collect()
        })
        .unwrap_or_default();

    // The static call graph + every name-resolved call site.
    let mut edges: BTreeMap<NodeId, BTreeSet<NodeId>> = BTreeMap::new();
    let mut calls: BTreeMap<NodeId, NodeId> = BTreeMap::new();
    for (&fn_node, entry) in &collector.fns {
        let chain = a.fn_def_sites.get(&fn_node).cloned().unwrap_or_default();
        let mut scanner = EdgeScanner {
            chain: &chain,
            root_fns: &root_fns,
            locals: BTreeMap::new(),
            out: Vec::new(),
        };
        let _ = crate::visit::walk_stmts(&mut scanner, &entry.body);
        for (site, callee) in scanner.out {
            edges.entry(fn_node).or_default().insert(callee);
            calls.insert(site, callee);
        }
    }
    for (site, name) in &collector.root_calls {
        if let Some(&callee) = root_fns.get(name) {
            calls.insert(*site, callee);
        }
    }

    let all: BTreeSet<NodeId> = collector.fns.keys().copied().collect();
    let (scc, components) = strongly_connected(&edges, &all);

    // The recursion members: components that are cyclic — a cycle of
    // length >= 2, or a self-loop.
    let mut scc_members: BTreeSet<NodeId> = BTreeSet::new();
    for comp in &components {
        let cyclic = comp.len() >= 2
            || comp
                .iter()
                .any(|m| edges.get(m).is_some_and(|c| c.contains(m)));
        if cyclic {
            scc_members.extend(comp.iter().copied());
        }
    }
    for m in &scc_members {
        marks
            .compiled_scc
            .insert(*m, scc.get(m).copied().unwrap_or(*m));
    }
    marks.fn_parents = collector.parents.clone();

    match plan.mode {
        CompileMode::Inline => {}
        CompileMode::Auto => {
            // SCC members plus their transitive callees: every call
            // site inside a compiled body targets a compiled fn, so
            // the lowerer's CallDirect symbols always exist.
            let mut work: Vec<NodeId> = scc_members.iter().copied().collect();
            while let Some(f) = work.pop() {
                if !marks.compiled_fns.insert(f) {
                    continue;
                }
                if let Some(callees) = edges.get(&f) {
                    work.extend(callees.iter().copied());
                }
            }
        }
        CompileMode::Compiled => {
            // Every static-call-reachable user fn compiles; a fn
            // literal nobody calls stays uncompiled (its parameters
            // never fixed a signature).
            for callee in calls.values() {
                marks.compiled_fns.insert(*callee);
            }
        }
    }

    // Per-fn overrides (the internal seam — no source annotation).
    for (node, mode) in &plan.overrides {
        match mode {
            CompileMode::Inline => {
                marks.compiled_fns.remove(node);
            }
            CompileMode::Auto | CompileMode::Compiled => {
                marks.compiled_fns.insert(*node);
            }
        }
    }

    // The call sites: every site whose callee is compiled routes to a
    // direct call. (Under Auto this covers both audit rules at once —
    // an SCC member's site marks by callee membership, and a site
    // inside a compiled body always targets a transitive callee.)
    for (site, callee) in &calls {
        if marks.compiled_fns.contains(callee) {
            marks.compiled_calls.insert(*site);
        }
    }
    marks
}
