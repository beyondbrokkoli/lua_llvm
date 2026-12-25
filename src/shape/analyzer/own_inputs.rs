// Card O7c: the builder's read-only input seam, split out of
// own_build.rs as a pure move (zero behavior change). `OwnInputs`
// (and its `gather`), the per-instance `Prep` precompute, and the AST
// indexers/scopers the solve reads at setup: the call-callee index,
// the scope maps, the break floors, the gated-arm census, the
// creation captures, the index-key lanes, and the constructor-alloc
// collection. The solve itself lives in `own_build.rs`; the verdict
// derivations live in `own_derive.rs`.

use super::BindingKey;
use super::own::{AllocId, CellId};
use crate::analysis::AnalysisContext;
use crate::ast::{Expr, NodeId, Stmt};
use crate::shape::analyzer::CtorKey;
use crate::shape::facts::{InstanceId, InstanceInfo, KeyLane};
use crate::surface::Surface;
use std::collections::{BTreeMap, BTreeSet};

/// The builder's read-only input seam — everything the solve may
/// see, borrowed at Step 5.5 while both the converged `Analyzer`
/// evidence and the complete checker exports are alive. The bare
/// `usize` site indexes cross into `AllocId`s at the `ctor_alloc`
/// boundary and never appear inside the solve.
pub struct OwnInputs<'a> {
    pub ast: &'a [Stmt],
    pub sites: &'a BTreeMap<NodeId, usize>,
    pub origins: &'a BTreeMap<NodeId, NodeId>,
    pub ctor_lines: &'a [usize],
    pub instances: &'a BTreeMap<InstanceId, InstanceInfo>,
    pub fn_body_depths: &'a BTreeMap<NodeId, usize>,
    pub fn_capture_depths: &'a BTreeMap<NodeId, BTreeMap<String, usize>>,
    pub fn_capture_gens: &'a BTreeMap<NodeId, BTreeMap<String, u64>>,
    /// Card P3g: the declaring owner per captured name (capturer keyed).
    pub fn_capture_owners: &'a BTreeMap<NodeId, BTreeMap<String, Option<NodeId>>>,
    pub env_faces: &'a BTreeMap<NodeId, BTreeMap<String, crate::shape::Ty>>,
    pub env_face_depths: &'a BTreeMap<NodeId, BTreeMap<String, usize>>,
    pub env_face_gens: &'a BTreeMap<NodeId, BTreeMap<String, u64>>,
    pub ref_keys: &'a BTreeMap<NodeId, BindingKey>,
    pub bind_keys: &'a BTreeMap<(NodeId, String), BindingKey>,
    pub surface: Surface,
    /// O5: the walk's edge rows — the arbitration's fallback side.
    /// Where the derivation reproduces a statement's rows exactly
    /// (the measured-equivalence rules), the derived verdicts render;
    /// where it has no cover (the four measured classes: the
    /// loop-fixpoint self-displacement, the interproc-alias blind
    /// events, the captured-rebind overwrites, the ffi-mint rows),
    /// these rows transport verbatim.
    pub legacy_ret_frees: &'a BTreeMap<NodeId, Vec<crate::shape::DoExitFree>>,
    pub legacy_break_frees: &'a BTreeMap<NodeId, Vec<crate::shape::DoExitFree>>,
    pub legacy_ret_keep_frees: &'a BTreeMap<NodeId, Vec<crate::shape::DoExitFree>>,
    pub site_names: &'a BTreeMap<usize, String>,
    /// O5 (PF-4): the call expression → its callee's name.
    pub call_callee: &'a BTreeMap<NodeId, String>,
    /// O7: the Step-4 deferrals (the walk's recorded would-be
    /// refusals — the adjudication's inputs).
    pub step4_deferrals: &'a [super::own_facts::Step4Deferral],
    /// O7: the ghost→site bridge (the owner row's site evidence).
    pub ghost_site: &'a BTreeMap<usize, usize>,
    /// Card P1: the self-returning call rebinds (per statement, the
    /// rebound names) — the assignment transfer reads this to conserve
    /// the strict face's ownership instead of the demoted borrow.
    pub self_rebinds: &'a BTreeMap<NodeId, BTreeSet<String>>,
}

impl<'a> OwnInputs<'a> {
    /// The callee name at a call expression, if it was an identifier
    /// call (the displacement refusals' wordings name it).
    pub fn call_callee_name(&self, call: &NodeId) -> Option<&'a String> {
        self.call_callee.get(call)
    }
}

impl<'a> OwnInputs<'a> {
    /// Gathers the seam at Step 5.5: the analysis context (ast,
    /// sites, origins, ctor lines), the analyzer's converged evidence
    /// (the binding keys, the capture census, the surface), and the
    /// checker's complete exports (the instances and the env faces).
    pub(super) fn gather(
        ctx: &'a AnalysisContext<'a>,
        a: &'a super::Analyzer,
        chk: &'a super::checker::CheckFacts,
        call_callee: &'a BTreeMap<NodeId, String>,
    ) -> OwnInputs<'a> {
        OwnInputs {
            ast: ctx.ast,
            sites: &ctx.sites,
            origins: &ctx.origins,
            ctor_lines: &ctx.ctor_lines,
            instances: &chk.instances,
            fn_body_depths: &a.fn_body_depths,
            fn_capture_depths: &a.fn_capture_depths,
            fn_capture_gens: &a.fn_capture_gens,
            fn_capture_owners: &a.fn_capture_owners,
            env_faces: &chk.env_faces,
            env_face_depths: &chk.env_face_depths,
            env_face_gens: &chk.env_face_gens,
            ref_keys: &a.holds.ref_keys,
            bind_keys: &a.holds.bind_keys,
            surface: a.surface,
            legacy_ret_frees: &a.own.ret_path_frees,
            legacy_break_frees: &a.own.break_path_frees,
            legacy_ret_keep_frees: &a.own.ret_path_keep_frees,
            site_names: &chk.site_names,
            call_callee,
            step4_deferrals: &a.step4_deferrals,
            ghost_site: &a.lattice.ghost_site,
            self_rebinds: &a.own.self_rebinds,
        }
    }
}

/// One instance's precomputed solve context.
pub(super) struct Prep<'a> {
    pub(super) stmts: BTreeMap<NodeId, &'a Stmt>,
    pub(super) param_keys: Vec<BindingKey>,
    pub(super) param_cells: BTreeMap<usize, CellId>,
    pub(super) owned_keys: BTreeSet<BindingKey>,
    pub(super) summary_allocs: BTreeSet<AllocId>,
    pub(super) local_allocs: BTreeSet<AllocId>,
    pub(super) conditional: BTreeSet<NodeId>,
}

/// O5 scratch: per instance, per break statement, the crossed scopes'
/// floor — the innermost enclosing loop's body scope depth (the
/// binding keys' declaring-depth space; the legacy `plan_break_exits`
/// iterates `loop_scope_entries.last()..`). Mirrors the walk's scope
/// pushes: a Do block, a While body and each If arm push one scope.
/// Nested fn literals are other instances' territory — skipped.
pub(super) fn break_floors_of(
    inputs: &OwnInputs<'_>,
    info: &InstanceInfo,
    body: &[Stmt],
) -> BTreeMap<NodeId, usize> {
    let _ = inputs;
    let start = info
        .fn_node
        .and_then(|f| inputs.fn_body_depths.get(&f).copied())
        .unwrap_or(0);
    let mut out = BTreeMap::new();
    walk_break_floors(body, start, &mut Vec::new(), &mut out);
    out
}

fn walk_break_floors(
    body: &[Stmt],
    depth: usize,
    loops: &mut Vec<usize>,
    out: &mut BTreeMap<NodeId, usize>,
) {
    for stmt in body {
        match stmt {
            Stmt::While { body, .. } => {
                loops.push(depth + 1);
                walk_break_floors(body, depth + 1, loops, out);
                loops.pop();
            }
            Stmt::Do { body, .. } => walk_break_floors(body, depth + 1, loops, out),
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                walk_break_floors(then_body, depth + 1, loops, out);
                walk_break_floors(else_body, depth + 1, loops, out);
            }
            Stmt::Break { id, .. } => {
                if let Some(&floor) = loops.last() {
                    out.insert(*id, floor);
                }
            }
            _ => {}
        }
    }
}

/// O5 (PF-4): the walk's `arm_depth` mirror — the statements inside a
/// While body or an If arm (Do blocks do not bump `arm_depth`; nested
/// fn literals are other instances' territory). A store on a gated
/// statement is a `may-displace` fact — the walk's policy never
/// refuses it, so the heal never touches its call sites.
pub(super) fn gated_of(
    inputs: &OwnInputs<'_>,
    info: &InstanceInfo,
    body: &[Stmt],
) -> BTreeSet<NodeId> {
    let _ = (inputs, info);
    let mut out = BTreeSet::new();
    walk_gated(body, false, &mut out);
    out
}

fn walk_gated(body: &[Stmt], gated: bool, out: &mut BTreeSet<NodeId>) {
    for stmt in body {
        if gated {
            out.insert(stmt.id());
        }
        match stmt {
            Stmt::While { body, .. } => walk_gated(body, true, out),
            Stmt::Do { body, .. } => walk_gated(body, gated, out),
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                walk_gated(then_body, true, out);
                walk_gated(else_body, true, out);
            }
            _ => {}
        }
    }
}

/// Indexes a body: every call expression → its enclosing statement
/// (nested fn bodies are other instances' territory — their calls map
/// in their own instance's walk).
pub(super) fn index_call_stmts(body: &[Stmt], call_stmt: &mut BTreeMap<NodeId, NodeId>) {
    for stmt in body {
        index_call_stmt(stmt, stmt.id(), call_stmt);
    }
}

/// O5 (PF-4): indexes every call's callee name (identifier callees;
/// the dotted routes never carried a displacement refusal).
pub fn index_call_callees_root(ast: &[Stmt]) -> BTreeMap<NodeId, String> {
    let mut map = BTreeMap::new();
    index_call_callees(ast, &mut map);
    map
}

fn index_call_callees(body: &[Stmt], map: &mut BTreeMap<NodeId, String>) {
    for stmt in body {
        match stmt {
            Stmt::LocalDecl { exprs, .. } | Stmt::Print { exprs, .. } => {
                for e in exprs {
                    index_call_callee(e, map);
                }
            }
            Stmt::Assignment { expr, .. } | Stmt::Expr { expr, .. } => index_call_callee(expr, map),
            Stmt::IndexAssign {
                obj, key, value, ..
            } => {
                index_call_callee(obj, map);
                index_call_callee(key, map);
                index_call_callee(value, map);
            }
            Stmt::While {
                condition, body, ..
            } => {
                index_call_callee(condition, map);
                index_call_callees(body, map);
            }
            Stmt::Do { body, .. } => index_call_callees(body, map),
            Stmt::If {
                condition,
                then_body,
                else_body,
                ..
            } => {
                index_call_callee(condition, map);
                index_call_callees(then_body, map);
                index_call_callees(else_body, map);
            }
            Stmt::Return { value, .. } => {
                if let Some(e) = value {
                    index_call_callee(e, map);
                }
            }
            Stmt::Break { .. } => {}
        }
    }
}

fn index_call_callee(expr: &Expr, map: &mut BTreeMap<NodeId, String>) {
    match expr {
        Expr::Call {
            id, callee, args, ..
        } => {
            if let Expr::Identifier { name, .. } = callee.as_ref() {
                map.insert(*id, name.to_string());
            }
            index_call_callee(callee, map);
            for a in args {
                index_call_callee(a, map);
            }
        }
        Expr::TableCtor { entries, .. } => {
            for (k, v) in entries {
                if let CtorKey::Expr(ke) = k {
                    index_call_callee(ke, map);
                }
                index_call_callee(v, map);
            }
        }
        Expr::Index { obj, key, .. } => {
            index_call_callee(obj, map);
            index_call_callee(key, map);
        }
        Expr::BinaryOp { left, right, .. } => {
            index_call_callee(left, map);
            index_call_callee(right, map);
        }
        Expr::UnaryOp { expr, .. } => index_call_callee(expr, map),
        Expr::Field { obj, .. } => index_call_callee(obj, map),
        _ => {}
    }
}

fn index_call_stmt(stmt: &Stmt, enclosing: NodeId, call_stmt: &mut BTreeMap<NodeId, NodeId>) {
    match stmt {
        Stmt::LocalDecl { exprs, .. } => {
            for e in exprs {
                index_call_expr(e, enclosing, call_stmt);
            }
        }
        Stmt::Assignment { expr, .. } => index_call_expr(expr, enclosing, call_stmt),
        Stmt::IndexAssign {
            obj, key, value, ..
        } => {
            index_call_expr(obj, enclosing, call_stmt);
            index_call_expr(key, enclosing, call_stmt);
            index_call_expr(value, enclosing, call_stmt);
        }
        Stmt::While {
            condition, body, ..
        } => {
            index_call_expr(condition, enclosing, call_stmt);
            index_call_stmts(body, call_stmt);
        }
        Stmt::Do { body, .. } => index_call_stmts(body, call_stmt),
        Stmt::If {
            condition,
            then_body,
            else_body,
            ..
        } => {
            index_call_expr(condition, enclosing, call_stmt);
            index_call_stmts(then_body, call_stmt);
            index_call_stmts(else_body, call_stmt);
        }
        Stmt::Print { exprs, .. } => {
            for e in exprs {
                index_call_expr(e, enclosing, call_stmt);
            }
        }
        Stmt::Expr { expr, .. } => index_call_expr(expr, enclosing, call_stmt),
        Stmt::Return { value, .. } => {
            if let Some(e) = value {
                index_call_expr(e, enclosing, call_stmt);
            }
        }
        Stmt::Break { .. } => {}
    }
}

fn index_call_expr(expr: &Expr, enclosing: NodeId, call_stmt: &mut BTreeMap<NodeId, NodeId>) {
    match expr {
        Expr::Call {
            id, callee, args, ..
        } => {
            call_stmt.insert(*id, enclosing);
            index_call_expr(callee, enclosing, call_stmt);
            for a in args {
                index_call_expr(a, enclosing, call_stmt);
            }
        }
        Expr::TableCtor { entries, .. } => {
            for (_, e) in entries {
                index_call_expr(e, enclosing, call_stmt);
            }
        }
        Expr::Field { obj, .. } => index_call_expr(obj, enclosing, call_stmt),
        Expr::Index { obj, key, .. } => {
            index_call_expr(obj, enclosing, call_stmt);
            index_call_expr(key, enclosing, call_stmt);
        }
        Expr::UnaryOp { expr, .. } => index_call_expr(expr, enclosing, call_stmt),
        Expr::BinaryOp { left, right, .. } => {
            index_call_expr(left, enclosing, call_stmt);
            index_call_expr(right, enclosing, call_stmt);
        }
        // A nested fn body is another instance's territory.
        Expr::Function { .. } => {}
        _ => {}
    }
}

/// Per instance, per statement: the bindings in scope there. The
/// parameters and the captures ride the whole body; a declared binding
/// joins its block's scope from its declaration onward; the block
/// bodies (do/while/if arms) each scope their own declarations. The
/// nested fn bodies are other instances' territory (their statements
/// never appear in this body).
pub(super) fn scope_map_of(
    inputs: &OwnInputs<'_>,
    info: &InstanceInfo,
    body: &[Stmt],
) -> BTreeMap<NodeId, BTreeSet<BindingKey>> {
    let mut base: BTreeSet<BindingKey> =
        instance_capture_keys(inputs, info).into_values().collect();
    if let Some(f) = info.fn_node {
        let depth = inputs.fn_body_depths.get(&f).copied().unwrap_or(0);
        for p in &info.params {
            base.insert(BindingKey {
                depth,
                name: p.as_str().into(),
                generation: 0,
            });
        }
    }
    let mut out = BTreeMap::new();
    let mut stack: Vec<BTreeSet<BindingKey>> = vec![base];
    walk_scope_stmts(inputs, body, &mut stack, &mut out);
    out
}

fn walk_scope_stmts(
    inputs: &OwnInputs<'_>,
    body: &[Stmt],
    stack: &mut Vec<BTreeSet<BindingKey>>,
    out: &mut BTreeMap<NodeId, BTreeSet<BindingKey>>,
) {
    for stmt in body {
        let mut set: BTreeSet<BindingKey> = BTreeSet::new();
        for scope in stack.iter() {
            set.extend(scope.iter().cloned());
        }
        out.insert(stmt.id(), set);
        match stmt {
            Stmt::LocalDecl { names, id, .. } => {
                for name in names {
                    if let Some(key) = inputs.bind_keys.get(&(*id, name.clone())) {
                        stack
                            .last_mut()
                            .expect("the body's scope is always stacked")
                            .insert(key.clone());
                    }
                }
            }
            Stmt::Assignment { name, id, .. } => {
                if let Some(key) = inputs.bind_keys.get(&(*id, name.clone())) {
                    stack
                        .last_mut()
                        .expect("the body's scope is always stacked")
                        .insert(key.clone());
                }
            }
            _ => {}
        }
        match stmt {
            Stmt::While { body: inner, .. } => {
                stack.push(BTreeSet::new());
                walk_scope_stmts(inputs, inner, stack, out);
                stack.pop();
            }
            Stmt::Do { body: inner, .. } => {
                stack.push(BTreeSet::new());
                walk_scope_stmts(inputs, inner, stack, out);
                stack.pop();
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                stack.push(BTreeSet::new());
                walk_scope_stmts(inputs, then_body, stack, out);
                stack.pop();
                stack.push(BTreeSet::new());
                walk_scope_stmts(inputs, else_body, stack, out);
                stack.pop();
            }
            _ => {}
        }
    }
}

/// The capture census the solver reads at creation sites: per fn
/// expression node, the creator-chain `BindingKey` per captured name.
pub(super) fn build_creation_captures(
    inputs: &OwnInputs<'_>,
) -> BTreeMap<NodeId, BTreeMap<String, BindingKey>> {
    let mut out = BTreeMap::new();
    for (fn_node, depths) in inputs.fn_capture_depths {
        let gens = inputs.fn_capture_gens.get(fn_node);
        let mut map = BTreeMap::new();
        for (name, depth) in depths {
            let generation = gens.and_then(|g| g.get(name).copied()).unwrap_or(0);
            map.insert(
                name.clone(),
                BindingKey {
                    depth: *depth,
                    name: name.as_str().into(),
                    generation,
                },
            );
        }
        out.insert(*fn_node, map);
    }
    out
}

/// The per-instance `index_key_lanes` joined into one view — the
/// lane of an index key is a property of the key expression's type,
/// and the monomorphism law keeps every instance of a body in
/// agreement, so the join cannot conflict.
pub(super) fn join_index_key_lanes(inputs: &OwnInputs<'_>) -> BTreeMap<NodeId, KeyLane> {
    let mut out = BTreeMap::new();
    for info in inputs.instances.values() {
        for (node, lane) in &info.index_key_lanes {
            out.insert(*node, *lane);
        }
    }
    out
}

pub(super) fn instance_capture_keys(
    inputs: &OwnInputs<'_>,
    info: &InstanceInfo,
) -> BTreeMap<String, BindingKey> {
    let Some(fn_node) = info.fn_node else {
        return BTreeMap::new();
    };
    let Some(depths) = inputs.fn_capture_depths.get(&fn_node) else {
        return BTreeMap::new();
    };
    let gens = inputs.fn_capture_gens.get(&fn_node);
    depths
        .iter()
        .map(|(name, depth)| {
            (
                name.clone(),
                BindingKey {
                    depth: *depth,
                    name: name.as_str().into(),
                    generation: gens.and_then(|g| g.get(name).copied()).unwrap_or(0),
                },
            )
        })
        .collect()
}

/// Builds one instance's precomputes: the statement index, the
/// conditional-statement set, the loop-nested (summary) and local
/// allocations, the parameter keys, and the owned-key set.
pub(super) fn build_prep<'a>(
    inputs: &OwnInputs<'a>,
    info: &'a InstanceInfo,
    param_cells: &BTreeMap<usize, CellId>,
) -> Prep<'a> {
    let body: &'a [Stmt] = match info.fn_node {
        None => inputs.ast,
        Some(_) => &info.body,
    };
    let mut stmts = BTreeMap::new();
    let mut conditional = BTreeSet::new();
    let mut summary_allocs = BTreeSet::new();
    let mut local_allocs = BTreeSet::new();
    index_body(
        inputs,
        body,
        false,
        &mut stmts,
        &mut conditional,
        &mut summary_allocs,
        &mut local_allocs,
    );
    let param_keys: Vec<BindingKey> = match info.fn_node {
        None => Vec::new(),
        Some(f) => {
            let depth = inputs.fn_body_depths.get(&f).copied().unwrap_or(0);
            info.params
                .iter()
                .map(|p| BindingKey {
                    depth,
                    name: p.as_str().into(),
                    generation: 0,
                })
                .collect()
        }
    };
    let owned_keys = owned_keys_of(inputs, &stmts, &param_keys);
    Prep {
        stmts,
        param_keys,
        param_cells: param_cells.clone(),
        owned_keys,
        summary_allocs,
        local_allocs,
        conditional,
    }
}

/// Indexes the body: every statement (skipping nested fn bodies —
/// another instance's territory), whether it sits in a loop's
/// extent, and every ctor allocation's summary-ness.
#[allow(clippy::too_many_arguments)]
fn index_body<'a>(
    inputs: &OwnInputs<'_>,
    body: &'a [Stmt],
    in_loop: bool,
    stmts: &mut BTreeMap<NodeId, &'a Stmt>,
    conditional: &mut BTreeSet<NodeId>,
    summary_allocs: &mut BTreeSet<AllocId>,
    local_allocs: &mut BTreeSet<AllocId>,
) {
    for stmt in body {
        let id = stmt.id();
        stmts.insert(id, stmt);
        if in_loop {
            conditional.insert(id);
        }
        collect_ctor_allocs(inputs, stmt, summary_allocs, local_allocs, in_loop);
        match stmt {
            Stmt::While { body, .. } => {
                index_body(
                    inputs,
                    body,
                    true,
                    stmts,
                    conditional,
                    summary_allocs,
                    local_allocs,
                );
            }
            Stmt::Do { body, .. } => {
                index_body(
                    inputs,
                    body,
                    in_loop,
                    stmts,
                    conditional,
                    summary_allocs,
                    local_allocs,
                );
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                index_body(
                    inputs,
                    then_body,
                    in_loop,
                    stmts,
                    conditional,
                    summary_allocs,
                    local_allocs,
                );
                index_body(
                    inputs,
                    else_body,
                    in_loop,
                    stmts,
                    conditional,
                    summary_allocs,
                    local_allocs,
                );
            }
            _ => {}
        }
    }
}

/// The ctor allocations an expression names (its own and its
/// nested entries' — a nested ctor is an entry of the outer one and
/// is its own allocation).
fn collect_ctor_allocs(
    inputs: &OwnInputs<'_>,
    stmt: &Stmt,
    summary_allocs: &mut BTreeSet<AllocId>,
    local_allocs: &mut BTreeSet<AllocId>,
    in_loop: bool,
) {
    match stmt {
        Stmt::LocalDecl { exprs, .. } => {
            for e in exprs {
                collect_ctor_allocs_expr(inputs, e, summary_allocs, local_allocs, in_loop);
            }
        }
        Stmt::Assignment { expr, .. } => {
            collect_ctor_allocs_expr(inputs, expr, summary_allocs, local_allocs, in_loop);
        }
        Stmt::IndexAssign {
            obj, key, value, ..
        } => {
            collect_ctor_allocs_expr(inputs, obj, summary_allocs, local_allocs, in_loop);
            collect_ctor_allocs_expr(inputs, key, summary_allocs, local_allocs, in_loop);
            collect_ctor_allocs_expr(inputs, value, summary_allocs, local_allocs, in_loop);
        }
        Stmt::While {
            condition, body, ..
        } => {
            collect_ctor_allocs_expr(inputs, condition, summary_allocs, local_allocs, true);
            for s in body {
                collect_ctor_allocs(inputs, s, summary_allocs, local_allocs, true);
            }
        }
        Stmt::Do { body, .. } => {
            for s in body {
                collect_ctor_allocs(inputs, s, summary_allocs, local_allocs, in_loop);
            }
        }
        Stmt::If {
            condition,
            then_body,
            else_body,
            ..
        } => {
            collect_ctor_allocs_expr(inputs, condition, summary_allocs, local_allocs, in_loop);
            for s in then_body {
                collect_ctor_allocs(inputs, s, summary_allocs, local_allocs, in_loop);
            }
            for s in else_body {
                collect_ctor_allocs(inputs, s, summary_allocs, local_allocs, in_loop);
            }
        }
        Stmt::Print { exprs, .. } => {
            for e in exprs {
                collect_ctor_allocs_expr(inputs, e, summary_allocs, local_allocs, in_loop);
            }
        }
        Stmt::Expr { expr, .. } => {
            collect_ctor_allocs_expr(inputs, expr, summary_allocs, local_allocs, in_loop);
        }
        Stmt::Return { value, .. } => {
            if let Some(e) = value {
                collect_ctor_allocs_expr(inputs, e, summary_allocs, local_allocs, in_loop);
            }
        }
        Stmt::Break { .. } => {}
    }
}

fn collect_ctor_allocs_expr(
    inputs: &OwnInputs<'_>,
    expr: &Expr,
    summary_allocs: &mut BTreeSet<AllocId>,
    local_allocs: &mut BTreeSet<AllocId>,
    in_loop: bool,
) {
    match expr {
        Expr::TableCtor { id, entries, .. } => {
            if let Some(alloc) = ctor_alloc_of(inputs, *id) {
                if in_loop {
                    summary_allocs.insert(alloc);
                }
                local_allocs.insert(alloc);
            }
            for (_, e) in entries {
                collect_ctor_allocs_expr(inputs, e, summary_allocs, local_allocs, in_loop);
            }
        }
        Expr::Field { obj, .. } => {
            collect_ctor_allocs_expr(inputs, obj, summary_allocs, local_allocs, in_loop)
        }
        Expr::Index { obj, key, .. } => {
            collect_ctor_allocs_expr(inputs, obj, summary_allocs, local_allocs, in_loop);
            collect_ctor_allocs_expr(inputs, key, summary_allocs, local_allocs, in_loop);
        }
        Expr::UnaryOp { expr, .. } => {
            collect_ctor_allocs_expr(inputs, expr, summary_allocs, local_allocs, in_loop)
        }
        Expr::BinaryOp { left, right, .. } => {
            collect_ctor_allocs_expr(inputs, left, summary_allocs, local_allocs, in_loop);
            collect_ctor_allocs_expr(inputs, right, summary_allocs, local_allocs, in_loop);
        }
        Expr::Call { callee, args, .. } => {
            collect_ctor_allocs_expr(inputs, callee, summary_allocs, local_allocs, in_loop);
            for a in args {
                collect_ctor_allocs_expr(inputs, a, summary_allocs, local_allocs, in_loop);
            }
        }
        Expr::Identifier { .. }
        | Expr::Integer { .. }
        | Expr::Float { .. }
        | Expr::Boolean { .. }
        | Expr::String { .. }
        | Expr::Nil { .. }
        | Expr::SysAllocCount { .. }
        | Expr::SysExecCount { .. }
        | Expr::FfiModule { .. }
        | Expr::AsyncModule { .. }
        | Expr::Function { .. } => {}
    }
}

/// The ctor node's allocation — the shared Origin Separation Law-legal
/// lookup (`own::ctor_alloc_of`), read off the builder's inputs.
fn ctor_alloc_of(inputs: &OwnInputs<'_>, id: NodeId) -> Option<AllocId> {
    super::own::ctor_alloc_of(inputs.sites, inputs.origins, id)
}

/// The owned-key set: every binding this body declares (the
/// `bind_keys` entries keyed at its statements) plus its parameters.
fn owned_keys_of(
    inputs: &OwnInputs<'_>,
    stmts: &BTreeMap<NodeId, &Stmt>,
    param_keys: &[BindingKey],
) -> BTreeSet<BindingKey> {
    let mut out: BTreeSet<BindingKey> = param_keys.iter().cloned().collect();
    for stmt_id in stmts.keys() {
        for ((stmt, _name), key) in inputs.bind_keys.range((*stmt_id, String::new())..) {
            if *stmt != *stmt_id {
                break;
            }
            out.insert(key.clone());
        }
    }
    out
}
