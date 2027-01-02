use crate::analysis::AnalysisContext;
use crate::ast::{BinOp, CtorKey, Expr, NodeId, Stmt, UnOp};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::core::{
    BOUNDARY_ROOT, BOUNDS_FAIL_THRESHOLD, DECL_PENDING, LayoutVerdict, MOVED_ROOT, NULL_ROOT,
    RowLineage, SPARSE_THRESHOLD, TableShape, is_ghost, is_root,
};
use super::facts;
use super::facts::{FastStoreElig, KeyShape, PlanBase, ReservePlan, ShapeFacts};
use super::helpers::{const_key_value, extract_guard, guard_key_shape, guard_key_shape_by};
use super::ty::{
    AdoptKind, AdoptWitness, Ty, adopt_kind_rank, arith_ty, contains_any, decided, first_any_flip,
    join_ty, pinned_scalar, value_kind,
};
pub(super) use crate::diag::Diagnostic;
use crate::surface::{DynamicMode, Surface};
use Ty::{Any, Async, Bool, Conflict, Ffi, FfiLib, Flt, Int, Pending, Str, Tbl};

mod checker;
mod checks;
pub(super) mod compile_marks;
mod constraints;
mod exits;
mod fast_lane;
mod functions;
mod infer;
mod lattice;
mod nil;
mod omni;
pub mod own;
pub mod own_build;
pub mod own_cfg;
mod own_derive;
pub mod own_facts;
mod own_inputs;
pub mod own_solve;
mod pins;
mod rebind;
pub mod ret_origin;
mod rows;
mod walk;

use infer::*;
use lattice::*;
use rebind::*;
use rows::*;

struct ShapeError(pub Diagnostic);

fn boundary_root_scope() -> Scope {
    let mut scope = Scope::new();
    scope.insert(
        "arg".to_string(),
        Binding::new(TableShape {
            ty: Tbl(Box::new(Pending)),
            layout: LayoutVerdict::default(),
            aliases: BTreeSet::from([BOUNDARY_ROOT]),
            lineage: BTreeMap::new(),
        }),
    );
    scope
}

fn decl_pending_shape() -> TableShape {
    TableShape {
        ty: Pending,
        layout: LayoutVerdict::default(),
        aliases: BTreeSet::from([DECL_PENDING]),
        lineage: BTreeMap::new(),
    }
}

#[derive(Clone, Debug, PartialEq)]
struct Binding {
    shape: TableShape,
    fn_ptr: Option<NodeId>,
    decl_fn: Option<NodeId>,
    prov: Option<Prov>,
    scalar_node: Option<usize>,
    binding_gen: u64,
    key_const: Option<GhostKey>,
    /// the non-owning passthrough identities (F7 Stage 2b-2b): the
    /// effective sites a pure-passthrough call result (`local x =
    /// id(a)`) answers through, `aliases ∪ passthrough_sites` of the
    /// chain-resolved base. Completely invisible to the exit-free
    /// planner (`exits.rs` reads `shape` only) — the passthrough local
    /// is a BORROWER-style share, never an owner, so `do local x =
    /// id(a) end` frees nothing and `a` stays live.
    passthrough_sites: BTreeSet<usize>,
    /// the indirect ret-read face (`local x = t[0]`; Card 3d generalizes
    /// the single key to a full multi-hop `RetReadPath`, so
    /// `local u = t[0]` feeding `u[0]` and `local x = t` feeding
    /// `x[0][0]` record the whole chain): the grounding (param, read
    /// path) pair, carried ON THE BINDING (Oversight fix 4) so an
    /// inner-block shadow can never clobber an outer binding's record
    /// and a branch write never bleeds across scopes. The path is never
    /// empty when present — a bare parameter or a direct param alias is
    /// the `param_alias_face` vocabulary, not a row read.
    row_read_face: Option<(String, RetReadPath)>,
    /// the chained-forwarding ret-read face (`local r = g(t)`): the
    /// callee's grounded (param, key-kind) pairs, on the binding for
    /// the same scope-correctness reasons
    call_read_face: Option<GroundedReads>,
    /// Card 3c: the direct param-alias face (`local u = t`): the
    /// position of the parameter the binding aliases, on the binding
    /// for the same scope-correctness reasons — a rebind to anything
    /// that is not a param-rooted identifier clears it, and a
    /// conditional/loop arm write to an outer binding conservatively
    /// clears it (the same two rules the read faces obey)
    param_alias_face: Option<usize>,
}

impl Binding {
    fn new(shape: TableShape) -> Self {
        Binding {
            shape,
            fn_ptr: None,
            decl_fn: None,
            prov: None,
            scalar_node: None,
            binding_gen: 0,
            key_const: None,
            passthrough_sites: BTreeSet::new(),
            row_read_face: None,
            call_read_face: None,
            param_alias_face: None,
        }
    }

    fn with_fn(shape: TableShape, fn_ptr: Option<NodeId>) -> Self {
        Binding {
            shape,
            fn_ptr,
            decl_fn: None,
            prov: None,
            scalar_node: None,
            binding_gen: 0,
            key_const: None,
            passthrough_sites: BTreeSet::new(),
            row_read_face: None,
            call_read_face: None,
            param_alias_face: None,
        }
    }
}

type Scope = BTreeMap<String, Binding>;

type CallSiteBorrows = BTreeMap<(NodeId, NodeId), BTreeMap<String, BTreeSet<Option<i64>>>>;
type CallSiteBorrowGhosts = BTreeMap<(NodeId, NodeId), Vec<(String, Option<i64>, usize)>>;
type CallSiteDisplace = BTreeMap<NodeId, BTreeMap<String, BTreeSet<Option<i64>>>>;
type CallSiteBorrowCensus = BTreeMap<(NodeId, usize), (BTreeSet<Option<i64>>, bool)>;
type CallSiteKeyBorrowers = BTreeMap<(NodeId, usize, Option<i64>), BTreeSet<(usize, String)>>;
/// the claimed keys whose borrower backing came from the shadowed-out
/// binding registry (a captured binding a same-scope re-decl or an
/// exited scope replaced) — refusal-only evidence: a lift may never act
/// on them, and any hitting key here refuses the site outright (F7 P0)
type CallSiteShadowedClaims = BTreeSet<(NodeId, usize, Option<i64>)>;

/// the grounded (param, read-path) pairs a ret-read face records (Stage
/// 2b-2b) — the forwarding locals' record type. The path's hops carry
/// their KIND (`RetReadKey`) so the own lane can emit the exact
/// `SlotLane` (the Oversight's fix 3): `const_key_value`'s
/// `Option<i64>` loses string keys entirely.
type GroundedReads = Vec<(String, RetReadPath)>;

/// Card 3d: one ret-read PATH — the hops of a param-row read chain,
/// outermost first (`t[0][0]` is `[Int(0), Int(0)]`, `t.a.b` is
/// `[Str("a"), Str("b")]`). Paths are never empty when recorded: a bare
/// parameter or a direct param alias grounds through
/// `param_alias_face` / `fn_ret_params`, not through a row read.
pub(super) type RetReadPath = Vec<RetReadKey>;

/// the kind of one ret-read key (Stage 2b-2b, Oversight fix 3):
/// `Int` carries the SHIFTED concrete key (`const_key_value`),
/// `Str` the concrete string key (an `Expr::String` index), `Dyn` a
/// dynamic key — whose runtime lane the WALK cannot distinguish (the
/// `index_key_lanes` facts are checker-side), so `Dyn` keeps today's
/// conservative `Dyn(KeyLane::Int)` own-lane face.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum RetReadKey {
    Int(i64),
    Str(String),
    Dyn,
}

struct WalkState {
    scopes: Vec<Scope>,
    scope_housed_ghosts: Vec<BTreeSet<usize>>,
    owner_fn_stack: Vec<Option<NodeId>>,
    changed: bool,
    arm_depth: usize,
    boundary_fix: Option<Ty>,
    /// the shadowed-out row borrowers: captured bindings a same-scope
    /// re-decl replaced or a scope exit popped, kept so the claim scan
    /// can still see the rows their ghosts borrow (F7 P0 Finding 1).
    /// Captured-only: an uncaptured binding is unobservable after the
    /// shadow, so its keepless displacement is sound and its entry is
    /// never inserted. Cleared with the scopes at every fixpoint pass.
    shadowed_borrows: Vec<(usize, String, u64, TableShape)>,
}
#[derive(Clone, Copy)]
struct Recording {
    _priv: (),
}

type Gate = Option<Recording>;

trait GateOn {
    fn on(self) -> bool;
}

impl GateOn for Option<Recording> {
    fn on(self) -> bool {
        self.is_some()
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Prov {
    If(NodeId),
    Call(NodeId),
}

impl WalkState {
    fn current_decl_fn(&self) -> Option<NodeId> {
        *self.owner_fn_stack.last().unwrap_or(&None)
    }

    fn binding_at(&self, name: &str) -> Option<(usize, &Binding)> {
        self.scopes
            .iter()
            .enumerate()
            .rev()
            .find_map(|(depth, scope)| scope.get(name).map(|bind| (depth, bind)))
    }

    fn binding_at_mut(&mut self, name: &str) -> Option<(usize, &mut Binding)> {
        self.scopes
            .iter_mut()
            .enumerate()
            .rev()
            .find_map(|(depth, scope)| scope.get_mut(name).map(|bind| (depth, bind)))
    }

    fn resolve(&self, name: &str) -> Result<(usize, TableShape), ShapeError> {
        for (depth, scope) in self.scopes.iter().enumerate().rev() {
            if let Some(bind) = scope.get(name) {
                if bind.shape.aliases.contains(&DECL_PENDING) {
                    continue;
                }
                return Ok((depth, bind.shape.clone()));
            }
        }
        Err(ShapeError(Diagnostic::scope(format!(
            "reference to undeclared variable '{}'",
            name
        ))))
    }

    /// the full binding (shape + the passthrough identities) — the
    /// Stage 2b-2b chain resolution reads `passthrough_sites` alongside
    /// `shape.aliases`
    fn resolve_binding(&self, name: &str) -> Result<(usize, Binding), ShapeError> {
        for (depth, scope) in self.scopes.iter().enumerate().rev() {
            if let Some(bind) = scope.get(name) {
                if bind.shape.aliases.contains(&DECL_PENDING) {
                    continue;
                }
                return Ok((depth, bind.clone()));
            }
        }
        Err(ShapeError(Diagnostic::scope(format!(
            "reference to undeclared variable '{}'",
            name
        ))))
    }

    fn resolve_fn(&self, name: &str) -> Option<NodeId> {
        self.binding_at(name)?.1.fn_ptr
    }

    fn scalar_node(&self, name: &str) -> Option<usize> {
        self.binding_at(name)?.1.scalar_node
    }

    fn prov_at(&self, depth: usize, name: &str) -> Option<Prov> {
        self.scopes[depth].get(name)?.prov
    }
}

struct LatticeState {
    sites: BTreeMap<NodeId, usize>,
    site_elem: Vec<Ty>,
    needed: Vec<bool>,
    child_sites: BTreeMap<usize, BTreeSet<usize>>,
    ghost_next: usize,
    row_ghosts: BTreeMap<NodeId, usize>,
    row_ghost_next: usize,
    row_ghost_origins: std::collections::BTreeMap<usize, usize>,
    ghost_mints: BTreeMap<usize, GhostMint>,
    site_slots: BTreeMap<usize, BTreeMap<i64, usize>>,
    ghost_site: BTreeMap<usize, usize>,
    housed_ghosts: BTreeSet<usize>,
    claimed_ghosts: BTreeSet<usize>,
    detached_ghosts: BTreeSet<usize>,
    adopt_witness: BTreeMap<usize, AdoptWitness>,
    unknowns: constraints::UnknownStore,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum GhostKey {
    Int(i64),
    Str(String),
}

struct GhostMint {
    bases: BTreeSet<usize>,
    key: Option<GhostKey>,
}

pub(super) fn ghost_key_eq(a: &Option<GhostKey>, b: &Option<GhostKey>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => match (x, y) {
            (GhostKey::Int(i), GhostKey::Int(j)) => i == j,
            (GhostKey::Str(s), GhostKey::Str(t)) => s == t,
            (GhostKey::Int(_), GhostKey::Str(_)) | (GhostKey::Str(_), GhostKey::Int(_)) => false,
        },
        _ => true,
    }
}

pub(super) fn join_key_const(cur: &mut Option<GhostKey>, other: &Option<GhostKey>) {
    if cur.as_ref() != other.as_ref() {
        *cur = None;
    }
}

struct OwnershipState {
    free_sites: BTreeSet<NodeId>,
    free_keeps: BTreeMap<NodeId, Vec<super::facts::Keep>>,
    do_exit_frees: BTreeMap<(NodeId, u8), Vec<super::facts::DoExitFree>>,
    root_exit_frees: Vec<super::facts::DoExitFree>,
    stmt_temp_frees: BTreeMap<NodeId, Vec<super::facts::TempFree>>,
    cond_temp_frees: BTreeMap<NodeId, Vec<usize>>,
    arm_temp_frees: BTreeMap<NodeId, Vec<usize>>,
    ret_path_frees: BTreeMap<NodeId, Vec<super::facts::DoExitFree>>,
    break_path_frees: BTreeMap<NodeId, Vec<super::facts::DoExitFree>>,
    ret_path_keep_frees: BTreeMap<NodeId, Vec<super::facts::DoExitFree>>,
    rebind_grants: BTreeMap<NodeId, BTreeMap<String, Vec<super::facts::Keep>>>,
    self_rebinds: BTreeMap<NodeId, BTreeSet<String>>,
    stored_ctor_parents: BTreeSet<usize>,
    contains_tables_forced: BTreeSet<usize>,
    row_value_stores: BTreeSet<NodeId>,
    move_poisons: BTreeMap<NodeId, BTreeSet<String>>,
    store_ghost_keeps: BTreeMap<NodeId, Vec<usize>>,
    ctor_ghost_keeps: BTreeMap<NodeId, Vec<(usize, usize)>>,
    release_sites: BTreeSet<NodeId>,
    release_keeps: BTreeMap<NodeId, Vec<super::facts::Keep>>,
    rebind_releases: BTreeMap<NodeId, BTreeSet<String>>,
    rebind_release_keeps: BTreeMap<(NodeId, String), Vec<super::facts::Keep>>,
    poisoned_cell_frees: BTreeSet<(Option<NodeId>, usize, String)>,
    arm_free_sites: BTreeMap<NodeId, Vec<super::facts::ArmFreeEntry>>,
    arm_do_exit_frees: BTreeMap<(NodeId, u8), Vec<super::facts::ArmFreeEntry>>,
    arm_root_exit_frees: Vec<super::facts::ArmFreeEntry>,
    /// Card 3e Family C: the `ArmSplit` frees planned on a `Stmt::Return`
    /// edge — the guarded (tagged) death for a mixed binding whose scope
    /// outlives the return, keyed by the return statement.
    arm_exit_edge_frees: BTreeMap<NodeId, Vec<super::facts::ArmFreeEntry>>,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BindingKey {
    pub depth: usize,
    pub name: Arc<str>,
    pub generation: u64,
}

struct HoldsState {
    hold_edges: BTreeMap<usize, BTreeSet<usize>>,
    cyclic_stores: BTreeMap<String, (String, usize)>,
    num_assigns: BTreeMap<BindingKey, Vec<NumExpr>>,
    fill_loops: Vec<(NodeId, String, Vec<Scope>)>,
    nil_severed: BTreeMap<String, BTreeSet<usize>>,
    moved_severed: BTreeMap<String, BTreeSet<usize>>,
    capture_severed: BTreeMap<String, BTreeSet<usize>>,
    capture_severed_all: BTreeSet<String>,
    ref_keys: BTreeMap<NodeId, BindingKey>,
    bind_keys: BTreeMap<(NodeId, String), BindingKey>,
    stmt_binds: BTreeMap<String, BindingKey>,
    stmt_refs: BTreeMap<NodeId, BindingKey>,
}

struct ReadSideState {
    tbl_value_stores: BTreeSet<usize>,
    nested_store_bases: BTreeMap<usize, String>,
    row_reads: BTreeMap<usize, (String, usize)>,
    row_links: BTreeMap<usize, BTreeSet<usize>>,
    user_store_sites: BTreeSet<usize>,
    boundary_fed: BTreeSet<usize>,
    nil_written_int: BTreeMap<usize, BTreeSet<i64>>,
    nil_written_str: BTreeMap<usize, BTreeSet<String>>,
    nil_dyn_int: BTreeSet<usize>,
    nil_dyn_str: BTreeSet<usize>,
    nil_escaped: BTreeSet<usize>,
    nil_read_candidates: BTreeMap<NodeId, BTreeSet<(usize, facts::NilKey)>>,
    nil_read_poisoned: BTreeSet<NodeId>,
    trap_read_candidates: BTreeSet<NodeId>,
    trap_store_read_candidates: BTreeMap<NodeId, BTreeSet<usize>>,
    probe_read_candidates: BTreeSet<NodeId>,
    guarded_eq_read_candidates: BTreeSet<NodeId>,
    box_read_candidates: BTreeSet<NodeId>,
    two_probe_eq_candidates: BTreeMap<NodeId, (NodeId, NodeId)>,
    for_control_reads: BTreeSet<NodeId>,
}

struct LayoutFactsState {
    name_dense: BTreeMap<(String, usize), bool>,
    fast_stores: BTreeMap<NodeId, super::facts::FastStoreElig>,
    reserve_plans: BTreeMap<NodeId, super::facts::ReservePlan>,
    seal_plans: BTreeMap<NodeId, BTreeMap<BindingKey, super::facts::SealPlan>>,
    border_seals: BTreeMap<NodeId, BTreeMap<BindingKey, i64>>,
    seal_withheld: BTreeSet<NodeId>,
    fill_proofs: BTreeMap<usize, super::facts::FillProof>,
    verdicts: Vec<LayoutVerdict>,
}

struct BodySites<'a> {
    sites: &'a BTreeMap<NodeId, usize>,
    out: BTreeSet<usize>,
}

impl crate::visit::Visitor for BodySites<'_> {
    type Break = std::convert::Infallible;

    fn enter_expr(&mut self, expr: &Expr) -> Result<(), Self::Break> {
        if let Some(&id) = self.sites.get(&expr.id()) {
            self.out.insert(id);
        }
        Ok(())
    }

    fn visit_field(&mut self, _obj: &Expr, _name: &str, _id: NodeId) -> Result<(), Self::Break> {
        Ok(())
    }
}

fn collect_body_sites(stmts: &[Stmt], sites: &BTreeMap<NodeId, usize>, out: &mut BTreeSet<usize>) {
    let mut v = BodySites {
        sites,
        out: std::mem::take(out),
    };
    let _ = crate::visit::walk_stmts(&mut v, stmts);
    *out = v.out;
}

struct StoredBases {
    out: BTreeSet<String>,
    aliases: BTreeMap<String, String>,
}

impl crate::visit::Visitor for StoredBases {
    type Break = std::convert::Infallible;

    fn visit_index_assign(
        &mut self,
        obj: &Expr,
        key: &Expr,
        value: &Expr,
        _loc: crate::ast::Loc,
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        if let Some(base) = stmt_base(obj) {
            self.out.insert(base);
        }
        crate::visit::walk_expr(self, obj)?;
        crate::visit::walk_expr(self, key)?;
        crate::visit::walk_expr(self, value)
    }

    fn visit_local_decl(
        &mut self,
        names: &[String],
        exprs: &[Expr],
        _loc: crate::ast::Loc,
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        for (name, expr) in names.iter().zip(exprs.iter()) {
            if let Expr::Identifier { name: src, .. } = expr
                && name != src
            {
                self.aliases.insert(name.clone(), src.clone());
            }
        }
        for e in exprs {
            crate::visit::walk_expr(self, e)?;
        }
        Ok(())
    }

    fn visit_field(&mut self, _obj: &Expr, _name: &str, _id: NodeId) -> Result<(), Self::Break> {
        Ok(())
    }
}

fn stmt_base(e: &Expr) -> Option<String> {
    match e {
        Expr::Identifier { name: n, .. } => Some(n.clone()),
        Expr::Index { obj, .. } => stmt_base(obj),
        Expr::Integer { .. }
        | Expr::Float { .. }
        | Expr::Boolean { .. }
        | Expr::String { .. }
        | Expr::Nil { .. }
        | Expr::TableCtor { .. }
        | Expr::BinaryOp { .. }
        | Expr::UnaryOp { .. }
        | Expr::SysAllocCount { .. }
        | Expr::SysExecCount { .. }
        | Expr::FfiModule { .. }
        | Expr::AsyncModule { .. }
        | Expr::Field { .. }
        | Expr::Function { .. }
        | Expr::Call { .. } => None,
    }
}

fn collect_stored_bases(stmts: &[Stmt], params: &[String]) -> BTreeSet<String> {
    let mut v = StoredBases {
        out: BTreeSet::new(),
        aliases: BTreeMap::new(),
    };
    let _ = crate::visit::walk_stmts(&mut v, stmts);
    let mut stored = v.out.clone();
    for base in &v.out {
        let mut cur = base.clone();
        let mut seen = BTreeSet::from([cur.clone()]);
        while let Some(src) = v.aliases.get(&cur) {
            if !seen.insert(src.clone()) {
                break;
            }
            cur = src.clone();
        }
        if params.contains(&cur) {
            stored.insert(cur);
        }
    }
    stored
}

fn collect_passthrough_sites(
    stmts: &[Stmt],
    params: &[String],
) -> BTreeMap<NodeId, BTreeMap<usize, BTreeSet<String>>> {
    let mut v = PassthroughSites {
        scopes: vec![
            params
                .iter()
                .map(|p| (p.clone(), BTreeSet::from([p.clone()])))
                .collect::<BTreeMap<String, BTreeSet<String>>>(),
        ],
        arm_depth: 0,
        out: BTreeMap::new(),
    };
    let _ = crate::visit::walk_stmts(&mut v, stmts);
    v.out
}

struct PassthroughSites {
    scopes: Vec<BTreeMap<String, BTreeSet<String>>>,
    arm_depth: usize,
    out: BTreeMap<NodeId, BTreeMap<usize, BTreeSet<String>>>,
}

impl PassthroughSites {
    fn root_of(&self, name: &str) -> BTreeSet<String> {
        for scope in self.scopes.iter().rev() {
            if let Some(roots) = scope.get(name) {
                return roots.clone();
            }
        }
        BTreeSet::new()
    }

    fn scope_for(&mut self, name: &str) -> &mut BTreeMap<String, BTreeSet<String>> {
        let found = self
            .scopes
            .iter_mut()
            .rev()
            .position(|scope| scope.contains_key(name));
        match found {
            Some(idx) => {
                let len = self.scopes.len();
                &mut self.scopes[len - 1 - idx]
            }
            None => self
                .scopes
                .last_mut()
                .expect("the scanner always keeps a base scope"),
        }
    }

    fn set_roots(&mut self, name: &str, roots: BTreeSet<String>) {
        let depth = self.arm_depth;
        let scope = self.scope_for(name);
        if depth == 0 {
            scope.insert(name.to_string(), roots);
        } else {
            scope.entry(name.to_string()).or_default().extend(roots);
        }
    }
}

impl crate::visit::Visitor for PassthroughSites {
    type Break = std::convert::Infallible;

    fn visit_call(&mut self, callee: &Expr, args: &[Expr], id: NodeId) -> Result<(), Self::Break> {
        for (i, a) in args.iter().enumerate() {
            if let Expr::Identifier { name, .. } = a {
                let roots = self.root_of(name);
                if !roots.is_empty() {
                    self.out.entry(id).or_default().insert(i, roots);
                }
            }
        }
        crate::visit::walk_expr(self, callee)?;
        for a in args {
            crate::visit::walk_expr(self, a)?;
        }
        Ok(())
    }

    fn visit_local_decl(
        &mut self,
        names: &[String],
        exprs: &[Expr],
        _loc: crate::ast::Loc,
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        for e in exprs {
            crate::visit::walk_expr(self, e)?;
        }
        for (i, name) in names.iter().enumerate() {
            let roots = match exprs.get(i) {
                Some(Expr::Identifier { name: src, .. }) => self.root_of(src),
                _ => BTreeSet::new(),
            };
            if let Some(scope) = self.scopes.last_mut() {
                scope.insert(name.clone(), roots);
            }
        }
        Ok(())
    }

    fn visit_assignment(
        &mut self,
        name: &str,
        expr: &Expr,
        _loc: crate::ast::Loc,
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        crate::visit::walk_expr(self, expr)?;
        let roots = match expr {
            Expr::Identifier { name: src, .. } => self.root_of(src),
            _ => BTreeSet::new(),
        };
        self.set_roots(name, roots);
        Ok(())
    }

    fn visit_while(
        &mut self,
        condition: &Expr,
        body: &[Stmt],
        _loc: crate::ast::Loc,
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        crate::visit::walk_expr(self, condition)?;
        self.scopes.push(BTreeMap::new());
        self.arm_depth += 1;
        let r = crate::visit::walk_stmts(self, body);
        self.arm_depth -= 1;
        self.scopes.pop();
        r
    }

    fn visit_do(
        &mut self,
        body: &[Stmt],
        _loc: crate::ast::Loc,
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        self.scopes.push(BTreeMap::new());
        let r = crate::visit::walk_stmts(self, body);
        self.scopes.pop();
        r
    }

    fn visit_if(
        &mut self,
        condition: &Expr,
        then_body: &[Stmt],
        else_body: &[Stmt],
        _loc: crate::ast::Loc,
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        crate::visit::walk_expr(self, condition)?;
        self.scopes.push(BTreeMap::new());
        self.arm_depth += 1;
        let r = crate::visit::walk_stmts(self, then_body);
        self.arm_depth -= 1;
        self.scopes.pop();
        r?;
        self.scopes.push(BTreeMap::new());
        self.arm_depth += 1;
        let r = crate::visit::walk_stmts(self, else_body);
        self.arm_depth -= 1;
        self.scopes.pop();
        r
    }

    fn visit_function(
        &mut self,
        _params: &[String],
        _body: &[Stmt],
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        Ok(())
    }
}

struct Analyzer {
    walk: WalkState,
    ledger: Ledger,
    lattice: LatticeState,
    own: OwnershipState,
    holds: HoldsState,
    reads: ReadSideState,
    layout: LayoutFactsState,
    walk_pins: bool,
    surface: Surface,
    pin_derived_exprs: BTreeSet<NodeId>,
    pin_justified_names: BTreeSet<String>,
    relax_ever_rebound: BTreeSet<String>,
    ctor_lines: Vec<usize>,
    fn_rets: Vec<Option<TableShape>>,
    fn_edge_frames: Vec<Vec<TableShape>>,
    /// Card 3e Family C: per-fn return-edge descriptors —
    /// `(ret_stmt, edge shape, the (param, path) pairs the edge reads)`
    /// — recorded alongside `fn_edge_frames` so a call site can
    /// substitute its minted fiction ghosts into the borrowed edges.
    fn_ret_edge_details: Vec<Vec<(NodeId, TableShape, Option<GroundedReads>)>>,
    fn_ret_edge_detail_map: BTreeMap<NodeId, Vec<(NodeId, TableShape, Option<GroundedReads>)>>,
    /// Card 3e Family C: per-call-site return edges with the caller's
    /// fiction ghosts substituted in — `plan_mixed`'s `Prov::Call` join
    /// reads these so the union check matches the caller's aliases.
    call_ret_edge_shapes: BTreeMap<NodeId, Vec<(NodeId, TableShape)>>,
    fn_ret_shapes: BTreeMap<NodeId, TableShape>,
    fn_ret_edge_shapes: BTreeMap<NodeId, Vec<TableShape>>,
    join_arm_shapes: BTreeMap<(NodeId, String), (TableShape, TableShape)>,
    join_tags: BTreeMap<NodeId, bool>,
    /// Card 3e Family C: per-call-site join tags — each return
    /// statement of the callee mapped to its `defer` bool (`true` =
    /// borrowed, nothing to free on that edge).
    call_join_tags: BTreeMap<NodeId, BTreeMap<NodeId, bool>>,
    fn_scope_keys: BTreeMap<NodeId, (NodeId, u8)>,
    fn_body_sites: BTreeSet<usize>,
    fn_params: BTreeMap<NodeId, Vec<String>>,
    fn_store_params: BTreeMap<NodeId, BTreeSet<String>>,
    compiled_fns: BTreeSet<NodeId>,
    compiled_calls: BTreeSet<NodeId>,
    compiled_scc: BTreeMap<NodeId, NodeId>,
    fn_parents: BTreeMap<NodeId, NodeId>,
    fn_param_sites: BTreeSet<usize>,
    fn_rebind_borrowed_sites: BTreeMap<NodeId, BTreeSet<usize>>,
    param_cell_ghosts: BTreeMap<(NodeId, String), usize>,
    fn_moved_params: BTreeMap<NodeId, BTreeSet<String>>,
    //   Card 3b: the NARROWED escape set — a parameter joins only when
    //   it genuinely escapes the fn or enters an owning container
    //   (outer/local `0x80` index-store, outer assignment, or a return
    //   that names/wraps a local aliasing or housing it). The temp
    //   planner's arg-fate check reads THIS set; `fn_moved_params`
    //   keeps its broader contract (boundary pins, propagation, F7).
    fn_temp_escape_params: BTreeMap<NodeId, BTreeSet<String>>,
    //   per-fn def-time map: local name -> the parameters it aliases or
    //   houses (`local u = t`, `local u = { t }`, `local u = { t1, t2 }`,
    //   nested ctors included), transitively through further local
    //   aliases — the escape recording and the return-escape check
    //   consult it.
    fn_local_param_alias: BTreeMap<NodeId, BTreeMap<String, BTreeSet<String>>>,
    //   Card 3c: the RETURN-WRAP set — parameters a fn's return channel
    //   wraps without unconditionally escaping (`return { t }`, a
    //   housed-param local `local u = { t }; return u`, or a forwarding
    //   call whose callee wraps at that position). The temp planner's
    //   arg-fate check reads it in the same branch as `fn_ret_params`:
    //   a non-identifier arg keeps its `Dies` fate on a discarded call
    //   (the wrapper dies with the frame and reclaims the row) and an
    //   identifier / escaping-fate arg keeps `Escapes` (the caller's
    //   row travels inside the returned wrapper). `fn_temp_escape_params`
    //   stays reserved for genuine unconditional escapes.
    fn_ret_wrap_params: BTreeMap<NodeId, BTreeSet<String>>,
    //   Card 3c: ctor sites minted INSIDE a conditional/loop arm. A site
    //   whose register exists only on one arm's path must never ride a
    //   caller-side dying-temp plan — the inlined free would not be
    //   dominated by the ctor (the backend rejects the module outright:
    //   "Instruction does not dominate all uses!"). The temp planner's
    //   ret-shape alias extend and the RETURN-WRAP routing consult this
    //   set; arm-scoped deaths stay inside their own arm emission.
    arm_minted_sites: BTreeSet<usize>,
    call_arg_move_poisons: BTreeMap<NodeId, BTreeSet<String>>,
    fn_displace_params: BTreeMap<NodeId, BTreeMap<String, BTreeSet<Option<i64>>>>,
    fn_displace_upvals: BTreeMap<NodeId, BTreeMap<String, BTreeSet<Option<i64>>>>,
    fn_may_displace_params: BTreeMap<NodeId, BTreeMap<String, BTreeSet<Option<i64>>>>,
    fn_may_displace_upvals: BTreeMap<NodeId, BTreeMap<String, BTreeSet<Option<i64>>>>,
    fn_key_stores: BTreeMap<(NodeId, String, Option<i64>), BTreeSet<NodeId>>,
    call_site_borrows: CallSiteBorrows,
    call_site_borrow_ghosts: CallSiteBorrowGhosts,
    call_site_once: BTreeSet<(NodeId, NodeId)>,
    fn_transitive_displace_params: CallSiteDisplace,
    fn_transitive_may_displace_params: CallSiteDisplace,
    fn_loop_store_params: BTreeSet<(NodeId, String)>,
    fn_passthrough_sites: BTreeMap<NodeId, BTreeMap<usize, BTreeSet<String>>>,
    transitive_call_site_borrows: CallSiteBorrows,
    call_site_borrow_census: CallSiteBorrowCensus,
    /// the live bindings borrowing each claimed key of each call-site
    /// argument, keyed (site, arg position, claimed key) — the
    /// borrower identities behind call_site_borrows' key sets (F7
    /// Stage 2b-1's caller-borrower plan)
    call_site_key_borrowers: CallSiteKeyBorrowers,
    /// the claimed keys backed by the shadowed-out binding registry —
    /// refusal-only (F7 P0 Finding 1): a lift may never name a shadowed
    /// borrower, and any hitting key here refuses the site even when a
    /// live non-shadowed borrower also backs it
    call_site_shadowed_claims: CallSiteShadowedClaims,
    /// fns whose value was read in a non-callee position (an argument, a
    /// local's initializer, a store value, a return, a capture): such a
    /// fn's symbol escapes as an address, so it can never gain hidden
    /// borrower arguments (F7 Stage 2b-1)
    addr_taken: BTreeSet<NodeId>,
    fn_ret_reads: BTreeMap<NodeId, BTreeMap<String, BTreeSet<RetReadPath>>>,
    fn_ret_read_impure: BTreeSet<NodeId>,
    /// Card 3f Track B: callee Identifier id -> the fn literal of a root
    /// global (`function name` / `name = function`) that is assigned exactly
    /// once anywhere in the program, at call sites no enclosing `local`
    /// shadows. Built once before the fixpoint (pass-invariant) and consulted
    /// only when the lexical lookup finds no fn yet.
    hoisted_callees: BTreeMap<NodeId, NodeId>,
    /// fns whose return deferred on an unsettled callee in the CURRENT pass
    /// (re-derived per pass, like the Card 3e call maps)
    fn_ret_deferred: BTreeSet<NodeId>,
    /// the previous pass's `fn_ret_deferred` — the only order-insensitive
    /// signal a caller defined BEFORE its callee can read
    fn_ret_prev_deferred: BTreeSet<NodeId>,
    ret_read_ghosts: BTreeMap<(NodeId, usize, RetReadPath), usize>,
    fn_ret_params: BTreeMap<NodeId, BTreeSet<usize>>,
    fn_ret_nonparam_table: BTreeSet<NodeId>,
    /// fns whose body ends in a valued `return` — the Stage 2b-2b
    /// pure-passthrough predicate's totality face (a fall-through or a
    /// bare `return` can hand back nil, so the passthrough identity
    /// would be a lie)
    fn_ret_valued: BTreeSet<NodeId>,
    /// per fn: the params the body FORWARDS as call arguments (the
    /// Finding-2 ghost set's forwarded half) — the call-site
    /// param-cell-ghost base extension is gated on stored ∪ forwarded
    fn_forwarded_params: BTreeMap<NodeId, BTreeSet<String>>,
    /// per fn: the read-key KINDS of every ret-read face (Stage 2b-2b,
    /// Oversight fix 3) — param name -> the read keys with their lanes,
    /// so the own lane emits the exact `SlotLane` (a string-keyed read
    /// must borrow the `ConstStr` slot, not the `Dyn(Int)`
    /// approximation) and the FrameBorrowProbe spells the exact key
    fn_ret_read_keys: BTreeMap<NodeId, BTreeMap<String, BTreeSet<RetReadKey>>>,
    /// call expr id -> the effective sites a pure-passthrough call's
    /// result answers through (the base's `aliases ∪ passthrough_sites`,
    /// root-filtered) — recorded during the walk, read by the claim loop
    /// and the fiction-read mint
    call_passthrough_sites: BTreeMap<NodeId, BTreeSet<usize>>,
    /// chain-resolved call-arg sites `(call id, arg position)` — the
    /// Checker's marker for the widened W1 non-identifier-arg face
    passthrough_claim_sites: BTreeSet<(NodeId, usize)>,
    ret_origin: BTreeMap<NodeId, crate::shape::RetOrigin>,
    fn_ret_reach: BTreeMap<NodeId, BTreeSet<usize>>,
    fn_ret_reaches: Vec<BTreeSet<usize>>,
    fn_walk: Vec<(NodeId, Vec<String>)>,
    fn_scope_entries: Vec<usize>,
    fn_def_sites: BTreeMap<NodeId, BTreeMap<String, Option<NodeId>>>,
    fn_captures: BTreeMap<NodeId, BTreeSet<String>>,
    step4_deferrals: Vec<super::own_facts::Step4Deferral>,
    fn_capture_depths: BTreeMap<NodeId, BTreeMap<String, usize>>,
    fn_capture_gens: BTreeMap<NodeId, BTreeMap<String, u64>>,
    fn_capture_owners: BTreeMap<NodeId, BTreeMap<String, Option<NodeId>>>,
    fn_body_depths: BTreeMap<NodeId, usize>,
    loop_scope_entries: Vec<usize>,
}

struct Ledger {
    diagnostics: Vec<Diagnostic>,
    conflict_reported: BTreeSet<usize>,
}

fn min_adopt_witness(
    witness: &BTreeMap<usize, AdoptWitness>,
    elems: &[Ty],
) -> Option<(usize, AdoptWitness)> {
    witness
        .iter()
        .filter(|(site, _)| contains_any(&elems[**site]))
        .min_by_key(|(site, w)| (w.line, adopt_kind_rank(&w.kind), **site))
        .map(|(site, w)| (*site, w.clone()))
}

pub fn analyze(ctx: &AnalysisContext<'_>, walk_pins: bool, surface: &Surface) -> ShapeFacts {
    analyze_with_own(ctx, walk_pins, surface).0
}

pub fn analyze_with_own(
    ctx: &AnalysisContext<'_>,
    walk_pins: bool,
    surface: &Surface,
) -> (ShapeFacts, own_facts::OwnFacts) {
    let plan = crate::surface::CompilePlan::of_surface(surface);
    analyze_with_own_plan(ctx, walk_pins, surface, &plan)
}

pub fn analyze_with_own_plan(
    ctx: &AnalysisContext<'_>,
    walk_pins: bool,
    surface: &Surface,
    plan: &crate::surface::CompilePlan,
) -> (ShapeFacts, own_facts::OwnFacts) {
    let n = ctx.sites.len();
    let mut a = Analyzer {
        walk_pins,
        surface: *surface,
        pin_derived_exprs: BTreeSet::new(),
        pin_justified_names: BTreeSet::new(),
        relax_ever_rebound: ever_rebound_names(ctx.ast),
        walk: WalkState {
            scopes: vec![boundary_root_scope()],
            scope_housed_ghosts: vec![BTreeSet::new()],
            owner_fn_stack: vec![None],
            changed: false,
            arm_depth: 0,
            boundary_fix: None,
            shadowed_borrows: Vec::new(),
        },
        ledger: Ledger {
            diagnostics: Vec::new(),
            conflict_reported: BTreeSet::new(),
        },
        lattice: LatticeState {
            sites: ctx.sites.clone(),
            site_elem: vec![Pending; n],
            needed: vec![false; n],
            child_sites: BTreeMap::new(),
            ghost_next: usize::MAX / 2,
            row_ghost_origins: std::collections::BTreeMap::new(),
            row_ghosts: BTreeMap::new(),
            row_ghost_next: super::core::ROW_GHOST_FLOOR + 1,
            ghost_mints: BTreeMap::new(),
            site_slots: BTreeMap::new(),
            ghost_site: BTreeMap::new(),
            housed_ghosts: BTreeSet::new(),
            claimed_ghosts: BTreeSet::new(),
            detached_ghosts: BTreeSet::new(),
            adopt_witness: BTreeMap::new(),
            unknowns: constraints::UnknownStore::new(),
        },
        own: OwnershipState {
            free_sites: BTreeSet::new(),
            free_keeps: BTreeMap::new(),
            do_exit_frees: BTreeMap::new(),
            root_exit_frees: Vec::new(),
            stmt_temp_frees: BTreeMap::new(),
            cond_temp_frees: BTreeMap::new(),
            arm_temp_frees: BTreeMap::new(),
            ret_path_frees: BTreeMap::new(),
            break_path_frees: BTreeMap::new(),
            ret_path_keep_frees: BTreeMap::new(),
            rebind_grants: BTreeMap::new(),
            self_rebinds: BTreeMap::new(),
            stored_ctor_parents: BTreeSet::new(),
            contains_tables_forced: BTreeSet::new(),
            row_value_stores: BTreeSet::new(),
            move_poisons: BTreeMap::new(),
            store_ghost_keeps: BTreeMap::new(),
            ctor_ghost_keeps: BTreeMap::new(),
            release_sites: BTreeSet::new(),
            release_keeps: BTreeMap::new(),
            rebind_releases: BTreeMap::new(),
            rebind_release_keeps: BTreeMap::new(),
            poisoned_cell_frees: BTreeSet::new(),
            arm_free_sites: BTreeMap::new(),
            arm_do_exit_frees: BTreeMap::new(),
            arm_root_exit_frees: Vec::new(),
            arm_exit_edge_frees: BTreeMap::new(),
        },
        holds: HoldsState {
            hold_edges: BTreeMap::new(),
            cyclic_stores: BTreeMap::new(),
            num_assigns: BTreeMap::new(),
            fill_loops: Vec::new(),
            nil_severed: BTreeMap::new(),
            moved_severed: BTreeMap::new(),
            capture_severed: BTreeMap::new(),
            capture_severed_all: BTreeSet::new(),
            ref_keys: BTreeMap::new(),
            bind_keys: BTreeMap::new(),
            stmt_binds: BTreeMap::new(),
            stmt_refs: BTreeMap::new(),
        },
        reads: ReadSideState {
            tbl_value_stores: BTreeSet::new(),
            nested_store_bases: BTreeMap::new(),
            row_reads: BTreeMap::new(),
            row_links: BTreeMap::new(),
            user_store_sites: BTreeSet::new(),
            boundary_fed: BTreeSet::new(),
            nil_written_int: BTreeMap::new(),
            nil_written_str: BTreeMap::new(),
            nil_dyn_int: BTreeSet::new(),
            nil_dyn_str: BTreeSet::new(),
            nil_escaped: BTreeSet::new(),
            nil_read_candidates: BTreeMap::new(),
            nil_read_poisoned: BTreeSet::new(),
            trap_read_candidates: BTreeSet::new(),
            trap_store_read_candidates: BTreeMap::new(),
            probe_read_candidates: BTreeSet::new(),
            guarded_eq_read_candidates: BTreeSet::new(),
            box_read_candidates: BTreeSet::new(),
            two_probe_eq_candidates: BTreeMap::new(),
            for_control_reads: BTreeSet::new(),
        },
        layout: LayoutFactsState {
            name_dense: BTreeMap::new(),
            fast_stores: BTreeMap::new(),
            fill_proofs: BTreeMap::new(),
            reserve_plans: BTreeMap::new(),
            seal_plans: BTreeMap::new(),
            border_seals: BTreeMap::new(),
            seal_withheld: BTreeSet::new(),
            verdicts: vec![LayoutVerdict::Growing; n],
        },
        ctor_lines: ctx.ctor_lines.clone(),
        fn_rets: Vec::new(),
        fn_edge_frames: Vec::new(),
        fn_ret_edge_details: Vec::new(),
        fn_ret_edge_detail_map: BTreeMap::new(),
        call_ret_edge_shapes: BTreeMap::new(),
        fn_ret_shapes: BTreeMap::new(),
        fn_ret_edge_shapes: BTreeMap::new(),
        join_arm_shapes: BTreeMap::new(),
        join_tags: BTreeMap::new(),
        call_join_tags: BTreeMap::new(),
        fn_scope_keys: BTreeMap::new(),
        fn_body_sites: BTreeSet::new(),
        fn_params: BTreeMap::new(),
        fn_store_params: BTreeMap::new(),
        compiled_fns: BTreeSet::new(),
        compiled_calls: BTreeSet::new(),
        compiled_scc: BTreeMap::new(),
        fn_parents: BTreeMap::new(),
        fn_param_sites: BTreeSet::new(),
        fn_rebind_borrowed_sites: BTreeMap::new(),
        param_cell_ghosts: BTreeMap::new(),
        fn_moved_params: BTreeMap::new(),
        fn_temp_escape_params: BTreeMap::new(),
        fn_local_param_alias: BTreeMap::new(),
        fn_ret_wrap_params: BTreeMap::new(),
        arm_minted_sites: BTreeSet::new(),
        call_arg_move_poisons: BTreeMap::new(),
        fn_displace_params: BTreeMap::new(),
        fn_displace_upvals: BTreeMap::new(),
        fn_may_displace_params: BTreeMap::new(),
        fn_may_displace_upvals: BTreeMap::new(),
        fn_key_stores: BTreeMap::new(),
        call_site_borrows: BTreeMap::new(),
        call_site_borrow_ghosts: BTreeMap::new(),
        call_site_once: BTreeSet::new(),
        fn_transitive_displace_params: BTreeMap::new(),
        fn_transitive_may_displace_params: BTreeMap::new(),
        fn_loop_store_params: BTreeSet::new(),
        fn_passthrough_sites: BTreeMap::new(),
        transitive_call_site_borrows: BTreeMap::new(),
        call_site_borrow_census: BTreeMap::new(),
        call_site_key_borrowers: BTreeMap::new(),
        call_site_shadowed_claims: BTreeSet::new(),
        addr_taken: BTreeSet::new(),
        fn_ret_reads: BTreeMap::new(),
        fn_ret_read_impure: BTreeSet::new(),
        hoisted_callees: BTreeMap::new(),
        fn_ret_deferred: BTreeSet::new(),
        fn_ret_prev_deferred: BTreeSet::new(),
        ret_read_ghosts: BTreeMap::new(),
        fn_ret_params: BTreeMap::new(),
        fn_ret_nonparam_table: BTreeSet::new(),
        fn_ret_valued: BTreeSet::new(),
        fn_forwarded_params: BTreeMap::new(),
        fn_ret_read_keys: BTreeMap::new(),
        call_passthrough_sites: BTreeMap::new(),
        passthrough_claim_sites: BTreeSet::new(),
        ret_origin: BTreeMap::new(),
        fn_ret_reach: BTreeMap::new(),
        fn_ret_reaches: Vec::new(),
        fn_walk: Vec::new(),
        fn_scope_entries: Vec::new(),
        fn_def_sites: BTreeMap::new(),
        fn_captures: BTreeMap::new(),
        step4_deferrals: Vec::new(),
        fn_capture_depths: BTreeMap::new(),
        fn_capture_gens: BTreeMap::new(),
        fn_capture_owners: BTreeMap::new(),
        fn_body_depths: BTreeMap::new(),
        loop_scope_entries: Vec::new(),
    };

    a.hoisted_callees = hoist_root_fns(ctx.ast);
    let mut prev_end: Vec<Scope> = Vec::new();
    let mut prev_deferred: BTreeSet<NodeId> = BTreeSet::new();
    let mut dbg_pass: u32 = 0;
    omni::begin_analysis();
    loop {
        dbg_pass += 1;
        crate::alm_dbgln!("[fixpoint] pass {dbg_pass}");
        omni::begin_pass(dbg_pass, "fixpoint");
        a.walk.changed = false;
        a.walk.boundary_fix = None;
        a.walk.scopes = vec![boundary_root_scope()];
        a.walk.scope_housed_ghosts = vec![BTreeSet::new()];
        a.walk.owner_fn_stack = vec![None];
        a.walk.shadowed_borrows.clear();
        // Stage 2b-2b: the per-pass passthrough maps are re-derived —
        // stale entries from an earlier (less-settled) pass must not
        // survive a predicate that no longer holds
        a.call_passthrough_sites.clear();
        a.passthrough_claim_sites.clear();
        a.fn_def_sites.clear();
        a.fn_captures.clear();
        a.step4_deferrals.clear();
        a.fn_capture_depths.clear();
        a.fn_capture_gens.clear();
        a.fn_capture_owners.clear();
        // Card 3e: the per-pass call/mixed-join maps are re-derived —
        // stale entries from an earlier (less-settled) pass must not
        // survive into the final pass or the lowering.
        a.call_ret_edge_shapes.clear();
        a.call_join_tags.clear();
        a.own.arm_exit_edge_frees.clear();
        // Card 3f Track B: the per-pass deferred set is re-derived; the
        // previous pass's copy is the only order-insensitive signal a caller
        // defined before its callee can read (see `forwarded_ret_reads`).
        a.fn_ret_prev_deferred = prev_deferred.clone();
        a.fn_ret_deferred.clear();
        // `fn_ret_edge_detail_map` stays consistent with
        // `fn_ret_edge_shapes`: both are keyed by fn and re-inserted
        // (overwritten) at every fn pop, so neither clears per pass.
        a.walk_stmts(None, ctx.ast);
        let end = a.walk.scopes.clone();
        let deferred = std::mem::take(&mut a.fn_ret_deferred);
        // Card 3f Track B: a deferred set that is still changing is a
        // monotone convergence signal — a reverse chain publishes back to
        // front, one fn per pass, and a cycle's first-walked member declines
        // (both members converge impure), so the set reaches `{}`
        let stable = end == prev_end && !a.walk.changed && deferred == prev_deferred;
        prev_end = end.clone();
        prev_deferred = deferred;
        omni::dump_scopes(&format!("end of fixpoint pass {dbg_pass}"), &end);
        if stable {
            break;
        }
    }

    let marks = compile_marks::compute(&a, ctx, plan);
    a.compiled_fns = marks.compiled_fns.clone();
    a.compiled_calls = marks.compiled_calls.clone();
    a.compiled_scc = marks.compiled_scc.clone();
    a.fn_parents = marks.fn_parents.clone();

    for &f in &a.compiled_fns {
        if a.fn_ret_params.get(&f).is_some_and(|r| !r.is_empty())
            && a.fn_ret_shapes
                .get(&f)
                .is_some_and(|s| matches!(s.ty, crate::shape::Ty::Tbl(_)))
        {
            a.ledger.diagnostics.push(Diagnostic::ty(
                "a compiled fn returns a table passed in through its \
                 parameters — table-carrying recursion cycles arrive \
                 with the two-pass summary fixpoint (F6b)",
            ));
            break;
        }
    }

    let nil_reads = a.evaluate_nil_reads();
    let trap_reads = a.evaluate_trap_reads(&nil_reads);
    let trap_store_reads = a.evaluate_trap_store_reads(&nil_reads);
    let probe_reads = a.evaluate_probe_reads(&nil_reads);
    let guarded_eq_reads = a.evaluate_guarded_eq_reads(&nil_reads);
    let box_exit_reads = a.evaluate_box_exit_reads(&nil_reads);
    let two_probe_eqs = a.evaluate_two_probe_eqs(&nil_reads);

    let adopt_lines: BTreeMap<String, usize> = {
        let mut m = BTreeMap::new();
        for scope in a.walk.scopes.iter() {
            for (name, bind) in scope {
                let mut best: Option<usize> = None;
                for s in bind.shape.aliases.iter() {
                    if let Some(w) = a.lattice.adopt_witness.get(s) {
                        best = Some(best.map_or(w.line, |b: usize| b.min(w.line)));
                    }
                }
                if let Some(l) = best {
                    m.insert(name.clone(), l);
                }
            }
        }
        m
    };

    a.ledger.diagnostics.clear();
    let (static_elems, elems_diags) = a.compute_static_elems(n);

    let mut dynamic_refused = false;
    if a.surface.dynamic_mode() == DynamicMode::Minimal
        && elems_diags.is_empty()
        && let Some((site, witness)) =
            min_adopt_witness(&a.lattice.adopt_witness, &a.lattice.site_elem)
    {
        dynamic_refused = true;
        let text = match &witness.kind {
            AdoptKind::Mix(x, y) => format!(
                "mixes {} and {} — pass --dynamic=any",
                checker::type_name(x),
                checker::type_name(y)
            ),
            AdoptKind::Propagate => "adopts a dynamic Any value — pass --dynamic=any".to_string(),
        };
        crate::alm_dbgln!("[dynamic-minimal] site {site}: {text}");
        a.ledger
            .diagnostics
            .push(Diagnostic::ty(text).with_site(Some(witness.line)));
    }

    let root_returned = {
        let mut collector = checker::ReturnedCollector::default();
        let _ = crate::visit::walk_stmts(&mut collector, ctx.ast);
        collector.finish()
    };
    let (ret_origin, call_origins_raw) =
        ret_origin::classify(ctx.ast, &a.fn_displace_params, &a.fn_may_displace_params);
    a.ret_origin = ret_origin.clone();
    // Stage 2b-2b: the pure-passthrough and pure-param-row-read
    // summaries. This only READS the classified ret-origin map (the
    // Patch-1 invariants are untouched): a summary survives only when
    // the fn's every return grounds in a still-attached param row
    // (`ParamRowAttached`) and the grounding param carries no
    // displace/may-displace keys — the swapped/stored faces never
    // summarize.
    let mut pure_passthrough: BTreeMap<NodeId, usize> = BTreeMap::new();
    let mut ret_param_reads: BTreeMap<NodeId, BTreeMap<usize, BTreeSet<RetReadKey>>> =
        BTreeMap::new();
    for (fn_ptr, params) in &a.fn_params {
        if a.ret_origin.get(fn_ptr) != Some(&crate::shape::RetOrigin::ParamRowAttached) {
            continue;
        }
        let displace_ok = |p: &str| {
            a.fn_displace_params
                .get(fn_ptr)
                .and_then(|m| m.get(p))
                .is_none_or(|ks| ks.is_empty())
                && a.fn_may_displace_params
                    .get(fn_ptr)
                    .and_then(|m| m.get(p))
                    .is_none_or(|ks| ks.is_empty())
        };
        // Oversight fix 8 (the Bug-8 gate): an impure ret-read face
        // (mixed return shapes) must never summarize its READS — the
        // reads the walk recorded belong to paths the summary cannot
        // vouch for. The gate applies to the READ summaries ONLY: a
        // pure passthrough's `return t` is ret-read-"impure" by shape
        // (the param itself is not a row read) yet IS a verified pure
        // passthrough, so `pure_passthrough` stays gated on its own
        // predicate alone.
        let ret_read_impure = a.fn_ret_read_impure.contains(fn_ptr);
        if let Some(i) = a.pure_passthrough_param(*fn_ptr)
            && params.get(i).is_some_and(|p| displace_ok(p))
        {
            pure_passthrough.insert(*fn_ptr, i);
        }
        // Card 3d belt-and-suspenders: a fn with any multi-hop ret-read
        // path never summarizes its reads — a 1-hop `SlotLane` contract
        // would vouch for only part of the fn's return-channel reads
        // (the compiled lane's `BorrowOfParamSlot` must never see a
        // partial multi-level contract)
        let multi_hop = a
            .fn_ret_reads
            .get(fn_ptr)
            .is_some_and(|m| m.values().any(|paths| paths.iter().any(|p| p.len() > 1)));
        if !ret_read_impure
            && !multi_hop
            && let Some(reads) = a.fn_ret_read_keys.get(fn_ptr)
        {
            let mut by_idx: BTreeMap<usize, BTreeSet<RetReadKey>> = BTreeMap::new();
            for (p, keys) in reads {
                let Some(pos) = params.iter().position(|x| x == p) else {
                    continue;
                };
                if !displace_ok(p) {
                    continue;
                }
                by_idx.insert(pos, keys.clone());
            }
            if !by_idx.is_empty() {
                ret_param_reads.insert(*fn_ptr, by_idx);
            }
        }
    }
    // Architecture Invariant #1 (the unified gating predicate): the D5
    // container guard's call_origins map contains ONLY the call sites
    // the marks compiled — every consumer (the checker's guard, the
    // ctor guard, the probe's copy) reads the same filtered map, so one
    // predicate governs the compiled sites; the checker's helper adds
    // the divergent dispatches via its own (check-time) registry
    let mut call_origins = call_origins_raw;
    call_origins.retain(|call_id, _| a.compiled_calls.contains(call_id));
    let mut chk = checker::Checker::new(checker::CheckCtx {
        index_base: a.surface.index_base(),
        div_mode: a.surface.div_mode(),
        adopt_lines: adopt_lines.clone(),
        sites: a.lattice.sites.clone(),
        elems: static_elems.clone(),
        nil_reads: nil_reads.clone(),
        probe_reads: probe_reads.clone(),
        two_probe_eqs: two_probe_eqs.clone(),
        fn_def_sites: a.fn_def_sites.clone(),
        fn_captures: a.fn_captures.clone(),
        fn_capture_depths: a.fn_capture_depths.clone(),
        fn_capture_gens: a.fn_capture_gens.clone(),
        fn_body_depths: a.fn_body_depths.clone(),
        compiled_calls: marks.compiled_calls.clone(),
        compiled_scc: marks.compiled_scc.clone(),
        compiled_fns: marks.compiled_fns.clone(),
        fn_parents: marks.fn_parents.clone(),
        fn_displace_params: a.fn_displace_params.clone(),
        fn_may_displace_params: a.fn_may_displace_params.clone(),
        fn_transitive_displace_params: a.fn_transitive_displace_params.clone(),
        fn_transitive_may_displace_params: a.fn_transitive_may_displace_params.clone(),
        fn_loop_store_params: a.fn_loop_store_params.clone(),
        call_site_borrows: a.call_site_borrows.clone(),
        transitive_call_site_borrows: a.transitive_call_site_borrows.clone(),
        call_site_borrow_census: a.call_site_borrow_census.clone(),
        call_site_key_borrowers: a.call_site_key_borrowers.clone(),
        call_site_shadowed_claims: a.call_site_shadowed_claims.clone(),
        fn_key_stores: a.fn_key_stores.clone(),
        addr_taken: a.addr_taken.clone(),
        root_returned,
        ret_origin: ret_origin.clone(),
        pure_passthrough: pure_passthrough.clone(),
        ret_param_reads: ret_param_reads.clone(),
        passthrough_claim_sites: a.passthrough_claim_sites.clone(),
        call_origins,
    });
    let mut checker_ran = elems_diags.is_empty() && !dynamic_refused;
    let mut last_post: Option<Vec<Scope>> = None;
    let mut walk_completed = !dynamic_refused;
    if !dynamic_refused {
        let rec: Gate = Some(Recording { _priv: () });
        a.walk.scopes = vec![boundary_root_scope()];
        a.walk.scope_housed_ghosts = vec![BTreeSet::new()];
        a.walk.shadowed_borrows.clear();
        a.pin_derived_exprs.clear();
        a.pin_justified_names.clear();
        a.call_passthrough_sites.clear();
        a.passthrough_claim_sites.clear();
        omni::begin_pass(0, "interleave");
        for stmt in ctx.ast {
            if let Some(post) = &last_post {
                debug_assert_eq!(
                    a.walk.scopes, *post,
                    "the interleaving broke: the walk moved between the checker's snapshots"
                );
            }
            chk.snapshot_pre(
                &a.walk,
                &a.holds.moved_severed,
                &a.holds.capture_severed_all,
            );
            a.holds.stmt_binds.clear();
            a.holds.stmt_refs.clear();
            if let Err(err) = a.walk_stmt(rec, stmt) {
                a.ledger
                    .diagnostics
                    .push(err.0.with_site(Some(stmt.loc().line as usize)));
                checker_ran = false;
                walk_completed = false;
                break;
            }
            chk.snapshot_post(
                &a.walk,
                &a.holds.moved_severed,
                &a.holds.capture_severed_all,
            );
            last_post = Some(a.walk.scopes.clone());
            let stmt_binds = a.holds.stmt_binds.clone();
            let stmt_refs = a.holds.stmt_refs.clone();
            let all_keys = a.holds.bind_keys.clone();
            chk.set_stmt_keys(stmt_binds, stmt_refs, all_keys);
            if checker_ran && let Err(msg) = chk.check_stmt(&mut a.lattice.unknowns, stmt) {
                a.ledger
                    .diagnostics
                    .push(msg.with_site(Some(stmt.loc().line as usize)));
                walk_completed = false;
                break;
            }
        }
        if walk_completed {
            #[cfg(debug_assertions)]
            if let Err(diff) =
                recorded_reproduces_fixpoint(&a.walk.scopes, &prev_end, &a.pin_justified_names)
            {
                panic!(
                    "the recorded pass diverged from the fixpoint's converged end state \
                     beyond the chartered pin refinements: {diff}"
                );
            }
            a.layout.reserve_plans.clear();
            a.layout.name_dense.clear();
            let fill_loops = std::mem::take(&mut a.holds.fill_loops);
            for (while_id, guard, loop_scopes) in &fill_loops {
                let view = scope_view(loop_scopes);
                let Some(key) = view.get(guard) else {
                    continue;
                };
                if let Some((condition, body)) = find_while(ctx.ast, *while_id) {
                    a.detect_fill_loop(rec, *while_id, guard, key, loop_scopes, condition, body);
                }
            }
        }
        if checker_ran && let Err(msg) = chk.finish(&mut a.lattice.unknowns) {
            a.ledger.diagnostics.push(msg.with_site(None));
            checker_ran = false;
        }
        if let Err(err) = a.decide_root_exit(rec) {
            a.ledger.diagnostics.push(err.0);
        }
        a.plan_stmt_temp_frees(ctx.ast);
        a.mint_fast_lane(ctx.ast);
    }
    debug_assert!(
        a.lattice.row_ghost_next <= a.lattice.unknowns.next_id() + 1,
        "id-space exhausted: row ghosts crossed the unknown-node minter"
    );
    let chk_facts = chk.into_facts();
    omni::finish();

    let own_facts = if checker_ran && a.ledger.diagnostics.is_empty() && elems_diags.is_empty() {
        let param_seeds = {
            let call_callee = own_build::index_call_callees_root(ctx.ast);
            // Stage 2b-2b: the compiled-callee ret effects (the unified
            // `compiled_calls ∪ divergent_calls` predicate — Invariant
            // #1), built AFTER the checker (its call/divergent maps are
            // final) and BEFORE the own solve consumes them.
            let compiled_ret_effects = own_build::build_compiled_ret_effects(
                &a.compiled_calls,
                &chk_facts.divergent_calls,
                &chk_facts.call_fns,
                &pure_passthrough,
                &ret_param_reads,
            );
            let inputs = own_build::OwnInputs::gather(
                ctx,
                &a,
                &chk_facts,
                &call_callee,
                &compiled_ret_effects,
            );
            let facts = own_build::run(&inputs);
            let seeds = own_build::param_seed_allocs(&facts, &inputs);
            (facts, seeds)
        };
        let (mut facts, param_seeds) = param_seeds;
        let mut captured_sites: BTreeSet<usize> = BTreeSet::new();
        for (id, keys) in &facts.cell_classes {
            for (key, class) in keys {
                if matches!(
                    class,
                    own_facts::CellClass::BoxedOwner | own_facts::CellClass::BoxedBorrower
                ) && let Some(allocs) = facts.exit_allocs.get(id).and_then(|m| m.get(key))
                {
                    captured_sites.extend(allocs.iter().map(|a| a.site_index()));
                }
            }
        }
        for temps in a.own.stmt_temp_frees.values_mut() {
            temps.retain(|t| !captured_sites.contains(&t.site));
        }
        for sites in a.own.cond_temp_frees.values_mut() {
            sites.retain(|s| !captured_sites.contains(s));
        }
        for sites in a.own.arm_temp_frees.values_mut() {
            sites.retain(|s| !captured_sites.contains(s));
        }
        debug_assert!(
            a.own
                .stmt_temp_frees
                .values()
                .flat_map(|t| t.iter().map(|t| t.site))
                .chain(a.own.cond_temp_frees.values().flatten().copied())
                .chain(a.own.arm_temp_frees.values().flatten().copied())
                .all(|s| !captured_sites.contains(&s)),
            "a planned temp still dies under a captured cell"
        );
        // Card 3c: the duplicate-death reconciliation — a temp the
        // stmt lane still frees (with its borrower keeps) must not ALSO
        // ride a derived by_site exit-edge row, or the lowered code
        // frees the same shell twice (the DT3/DV3 DOUBLE FREE: the stmt
        // free and the by_site row both name the shell's register). The
        // stmt lane is authoritative for those sites — its entry carries
        // the keeps the free must spare. Only `stmt_temp_frees` feeds
        // the set: the cond/arm lanes die inside their own arm emission,
        // never at the stmt, so their sites stay out. Empty edge rows
        // drop with their sites so the sweep's key invariants stay
        // clean.
        let stmt_temp_sites: BTreeSet<usize> = a
            .own
            .stmt_temp_frees
            .values()
            .flat_map(|temps| temps.iter().map(|t| t.site))
            .collect();
        for frees in facts.exit_edge_frees.values_mut() {
            frees.retain(|f| !(f.by_site && stmt_temp_sites.contains(&f.site)));
        }
        facts.exit_edge_frees.retain(|_, frees| !frees.is_empty());
        own_build::reconcile(
            &facts,
            &chk_facts.instances,
            &a.fn_capture_owners,
            &a.fn_capture_depths,
            &param_seeds,
            &mut a.own,
            &mut a.ledger.diagnostics,
        );
        facts
    } else {
        own_facts::OwnFacts::empty()
    };

    let fn_capture_owners = std::mem::take(&mut a.fn_capture_owners);
    let mut facts = a
        .into_recorded(
            adopt_lines,
            static_elems,
            elems_diags,
            chk_facts,
            fn_capture_owners,
            nil_reads,
            trap_reads,
            trap_store_reads,
            probe_reads,
            guarded_eq_reads,
            box_exit_reads,
            two_probe_eqs,
        )
        .into_facts();
    facts.fn_touched = ctx.fn_touched.clone();
    facts.origins = ctx.origins.clone();
    facts.exit_edge_frees = own_facts.exit_edge_frees.clone();
    facts.check_row_reads();
    (facts, own_facts)
}

#[cfg(debug_assertions)]
fn recorded_reproduces_fixpoint(
    recorded: &[Scope],
    fixpoint: &[Scope],
    pin_justified: &BTreeSet<String>,
) -> Result<(), String> {
    if recorded.len() != fixpoint.len() {
        return Err(format!(
            "the scope stack depths diverged: recorded {} vs fixpoint {}",
            recorded.len(),
            fixpoint.len()
        ));
    }
    for (depth, (rec_scope, fix_scope)) in recorded.iter().zip(fixpoint).enumerate() {
        for (name, rec) in rec_scope {
            let Some(fix) = fix_scope.get(name) else {
                return Err(format!(
                    "depth {depth}: '{name}' exists only in the recorded pass"
                ));
            };
            if rec.shape == fix.shape {
                continue;
            }
            let legal = rec.shape.layout == fix.shape.layout
                && rec.shape.aliases == fix.shape.aliases
                && rec.shape.lineage == fix.shape.lineage
                && ty_refines(&rec.shape.ty, &fix.shape.ty);
            if !legal {
                return Err(format!(
                    "depth {depth}: '{name}' is not a monotone refinement — \
                     recorded {:?} vs fixpoint {:?}",
                    rec.shape, fix.shape
                ));
            }
            if !pin_justified.contains(name) {
                return Err(format!(
                    "depth {depth}: '{name}' refined to {:?} with no walk pin \
                     accounting for it — recorded {:?} vs fixpoint {:?}",
                    rec.shape.ty, rec.shape, fix.shape,
                ));
            }
        }
        for name in fix_scope.keys() {
            if !rec_scope.contains_key(name) {
                return Err(format!(
                    "depth {depth}: '{name}' exists only in the fixpoint end state"
                ));
            }
        }
    }
    Ok(())
}

#[cfg(debug_assertions)]
fn ty_refines(rec: &Ty, fix: &Ty) -> bool {
    if rec == fix {
        return true;
    }
    match (rec, fix) {
        (_, Pending) => pinned_scalar(rec),
        (Tbl(rec_elem), Tbl(fix_elem)) => ty_refines(rec_elem, fix_elem),
        _ => false,
    }
}

struct Recorded {
    ledger: Ledger,
    lattice: LatticeState,
    own: OwnershipState,
    reads: ReadSideState,
    layout: LayoutFactsState,
    ctor_lines: Vec<usize>,
    fn_scope_keys: BTreeMap<NodeId, (NodeId, u8)>,
    fn_body_depths: BTreeMap<NodeId, usize>,
    join_tags: BTreeMap<NodeId, bool>,
    /// Card 3e Family C: per-call-site join tags.
    call_join_tags: BTreeMap<NodeId, BTreeMap<NodeId, bool>>,
    adopt_lines: BTreeMap<String, usize>,
    static_elems: Vec<crate::shape::Ty>,
    elems_diags: Vec<Diagnostic>,
    chk: checker::CheckFacts,
    fn_capture_owners: BTreeMap<NodeId, BTreeMap<String, Option<NodeId>>>,
    fn_store_params: BTreeMap<NodeId, BTreeSet<String>>,
    fn_ret_nonparam_table: BTreeSet<NodeId>,
    ret_origin: BTreeMap<NodeId, crate::shape::RetOrigin>,
    compiled_fns: BTreeSet<NodeId>,
    compiled_calls: BTreeSet<NodeId>,
    compiled_scc: BTreeMap<NodeId, NodeId>,
    nil_reads: BTreeSet<NodeId>,
    trap_reads: BTreeSet<NodeId>,
    trap_store_reads: BTreeSet<NodeId>,
    probe_reads: BTreeSet<NodeId>,
    guarded_eq_reads: BTreeSet<NodeId>,
    box_exit_reads: BTreeSet<NodeId>,
    two_probe_eqs: BTreeSet<NodeId>,
    call_arg_move_poisons: BTreeMap<NodeId, BTreeSet<String>>,
}

impl Analyzer {
    #[allow(clippy::too_many_arguments)]
    fn into_recorded(
        mut self,
        adopt_lines: BTreeMap<String, usize>,
        static_elems: Vec<crate::shape::Ty>,
        elems_diags: Vec<Diagnostic>,
        mut chk: checker::CheckFacts,
        fn_capture_owners: BTreeMap<NodeId, BTreeMap<String, Option<NodeId>>>,
        nil_reads: BTreeSet<NodeId>,
        trap_reads: BTreeSet<NodeId>,
        trap_store_reads: BTreeSet<NodeId>,
        probe_reads: BTreeSet<NodeId>,
        guarded_eq_reads: BTreeSet<NodeId>,
        box_exit_reads: BTreeSet<NodeId>,
        two_probe_eqs: BTreeSet<NodeId>,
    ) -> Recorded {
        let compiled_calls = {
            let mut set = std::mem::take(&mut chk.compiled_calls);
            set.extend(self.compiled_calls.iter().copied());
            set
        };
        Recorded {
            ledger: self.ledger,
            lattice: self.lattice,
            own: self.own,
            reads: self.reads,
            layout: self.layout,
            ctor_lines: self.ctor_lines,
            fn_scope_keys: self.fn_scope_keys,
            fn_body_depths: self.fn_body_depths,
            join_tags: self.join_tags,
            call_join_tags: std::mem::take(&mut self.call_join_tags),
            adopt_lines,
            static_elems,
            elems_diags,
            chk,
            fn_capture_owners,
            fn_store_params: self.fn_store_params,
            fn_ret_nonparam_table: self.fn_ret_nonparam_table,
            ret_origin: self.ret_origin.clone(),
            compiled_fns: self.compiled_fns,
            compiled_calls,
            compiled_scc: self.compiled_scc,
            nil_reads,
            trap_reads,
            trap_store_reads,
            probe_reads,
            guarded_eq_reads,
            box_exit_reads,
            two_probe_eqs,
            call_arg_move_poisons: self.call_arg_move_poisons,
        }
    }
    fn compute_static_elems(&mut self, n: usize) -> (Vec<crate::shape::Ty>, Vec<Diagnostic>) {
        let mut elems: Vec<crate::shape::Ty> = (0..n).map(crate::shape::Ty::Unknown).collect();

        let site_ids: Vec<usize> = self.lattice.sites.values().copied().collect();
        for id in site_ids {
            if self.lattice.needed[id] && self.lattice.site_elem[id] == Pending {
                if self.fn_body_sites.contains(&id) || self.fn_param_sites.contains(&id) {
                    elems[id] = crate::shape::Ty::Unknown(id);
                    continue;
                }
                if self.reads.boundary_fed.contains(&id) {
                    elems[id] = crate::shape::Ty::Unknown(id);
                    continue;
                }
                let line = self.ctor_lines[id];
                self.ledger.diagnostics.push(
                    Diagnostic::ty(format!(
                        "a table is read before it is ever given a value (table site #{id})"
                    ))
                    .with_site(Some(line)),
                );
                elems[id] = crate::shape::Ty::Unknown(id);
            } else if self.lattice.site_elem[id] == Pending {
                elems[id] = crate::shape::Ty::Unknown(id);
            } else {
                elems[id] = self.elem_type_of_tbl(id);
            }
        }

        for (&site, name) in &self.reads.nested_store_bases {
            if !self.reads.tbl_value_stores.contains(&site) {
                let line = self.ctor_lines[site];
                self.ledger.diagnostics.push(
                    Diagnostic::ty(format!(
                        "cannot index a row of '{name}' — no table is ever \
                         stored into '{name}', and stores do not create rows (table site #{site})"
                    ))
                    .with_site(Some(line)),
                );
            }
        }

        for (base, (value, line)) in &self.holds.cyclic_stores {
            self.ledger.diagnostics.push(
                Diagnostic::ty(format!(
                    "cyclic table store — '{value}' stored into '{base}' \
                     would create a table cycle (alm's element types are finite)"
                ))
                .with_site(Some(*line)),
            );
        }

        for id in 0..n {
            propagate_elem_down(&mut elems, &self.lattice.child_sites, id);
        }

        let elems_diags: Vec<Diagnostic> = std::mem::take(&mut self.ledger.diagnostics);
        (elems, elems_diags)
    }
}

impl Recorded {
    fn into_facts(mut self) -> ShapeFacts {
        let mut diagnostics = std::mem::take(&mut self.ledger.diagnostics);
        diagnostics.append(&mut self.elems_diags);
        diagnostics.append(&mut self.chk.diagnostics);

        let nil_reads = self.nil_reads;
        let trap_reads = self.trap_reads;
        let trap_store_reads = self.trap_store_reads;
        let probe_reads = self.probe_reads;
        let guarded_eq_reads = self.guarded_eq_reads;
        let box_exit_reads = self.box_exit_reads;
        let two_probe_eqs = self.two_probe_eqs;

        let substitutions = self.lattice.unknowns.take_subs();

        let mut cell_children = self.lattice.child_sites.clone();
        for (parent, kids) in std::mem::take(&mut self.reads.row_links) {
            cell_children.entry(parent).or_default().extend(kids);
        }

        let mint_sites: BTreeSet<usize> = self
            .chk
            .ffi_mints
            .keys()
            .filter_map(|id| self.lattice.sites.get(id).copied())
            .collect();
        let captured_keys: BTreeSet<BindingKey> = self
            .chk
            .fn_capture_depths
            .iter()
            .flat_map(|(fn_ptr, depths)| {
                let gens = self.chk.fn_capture_gens.get(fn_ptr);
                depths.iter().map(move |(name, &depth)| BindingKey {
                    depth,
                    name: name.as_str().into(),
                    generation: gens.and_then(|g| g.get(name).copied()).unwrap_or(0),
                })
            })
            .collect();
        for plan in self.layout.reserve_plans.values_mut() {
            plan.pre_satisfied = plan
                .pre_header
                .iter()
                .filter(|pb| {
                    !pb.sites.is_empty()
                        && pb.sites.iter().all(|s| mint_sites.contains(s))
                        && !captured_keys.contains(&pb.key)
                })
                .map(|pb| pb.key.clone())
                .collect();
        }

        ShapeFacts {
            sites: self.lattice.sites,
            elems: self.static_elems,
            layouts: self.layout.verdicts,
            free_sites: self.own.free_sites,
            free_keeps: self.own.free_keeps,
            do_exit_frees: self.own.do_exit_frees,
            root_exit_frees: self.own.root_exit_frees,
            stmt_temp_frees: self.own.stmt_temp_frees,
            cond_temp_frees: self.own.cond_temp_frees,
            arm_temp_frees: self.own.arm_temp_frees,
            exit_edge_frees: BTreeMap::new(),
            rebind_frees: self.own.rebind_grants,
            self_rebind_frees: self.own.self_rebinds,
            move_poisons: self.own.move_poisons,
            call_arg_move_poisons: std::mem::take(&mut self.call_arg_move_poisons),
            fast_stores: self.layout.fast_stores,
            reserve_plans: self.layout.reserve_plans,
            seal_plans: self.layout.seal_plans,
            border_seals: self.layout.border_seals,
            seal_withheld: self.layout.seal_withheld,
            fill_proofs: std::mem::take(&mut self.layout.fill_proofs),
            site_names: self.chk.site_names,
            stored_ctor_parents: self.own.stored_ctor_parents,
            contains_tables_forced: self.own.contains_tables_forced,
            substitutions,
            row_reads: std::mem::take(&mut self.reads.row_reads),
            nil_written_int: std::mem::take(&mut self.reads.nil_written_int),
            nil_written_str: std::mem::take(&mut self.reads.nil_written_str),
            nil_dyn_int: std::mem::take(&mut self.reads.nil_dyn_int),
            nil_dyn_str: std::mem::take(&mut self.reads.nil_dyn_str),
            nil_escaped: std::mem::take(&mut self.reads.nil_escaped),
            nil_read_candidates: std::mem::take(&mut self.reads.nil_read_candidates),
            nil_reads,
            trap_reads,
            trap_store_reads,
            probe_reads,
            guarded_eq_reads,
            box_exit_reads,
            two_probe_eqs,
            for_control_reads: std::mem::take(&mut self.reads.for_control_reads),
            eq_folds: self.chk.eq_folds,
            boundary_reads: self.chk.boundary_reads,
            cell_children,
            fn_scope_keys: self.fn_scope_keys,
            join_tags: self.join_tags,
            call_join_tags: std::mem::take(&mut self.call_join_tags),
            store_ghost_keeps: self.own.store_ghost_keeps,
            ctor_ghost_keeps: self.own.ctor_ghost_keeps,
            release_sites: self.own.release_sites,
            release_keeps: self.own.release_keeps,
            rebind_releases: self.own.rebind_releases,
            rebind_release_keeps: self.own.rebind_release_keeps,
            poisoned_cell_frees: std::mem::take(&mut self.own.poisoned_cell_frees),
            arm_free_sites: self.own.arm_free_sites,
            arm_do_exit_frees: self.own.arm_do_exit_frees,
            arm_root_exit_frees: self.own.arm_root_exit_frees,
            arm_exit_edge_frees: std::mem::take(&mut self.own.arm_exit_edge_frees),
            fn_touched: BTreeMap::new(),
            origins: BTreeMap::new(),
            fn_body_depths: self.fn_body_depths,
            ctor_lines: self.ctor_lines,
            adopt_lines: self.adopt_lines,
            boundary_elem: self.chk.boundary_elem,
            local_types: self.chk.local_types,
            fn_defs: self.chk.fn_defs,
            env_faces: self.chk.env_faces,
            env_face_depths: self.chk.env_face_depths,
            env_face_gens: self.chk.env_face_gens,
            fn_capture_depths: self.chk.fn_capture_depths,
            fn_capture_gens: self.chk.fn_capture_gens,
            env_route_rebinds: self.chk.env_route_rebinds,
            fn_capture_owners: self.fn_capture_owners,
            compiled_fns: self.compiled_fns,
            compiled_calls: self.compiled_calls,
            compiled_scc: self.compiled_scc,
            fn_store_params: self.fn_store_params,
            fn_ret_nonparam_table: self.fn_ret_nonparam_table,
            ret_origin: self.ret_origin.clone(),
            closure_fields: self.chk.closure_fields,
            call_fns: self.chk.call_fns,
            divergent_calls: self.chk.divergent_calls,
            divergent_targets: self.chk.divergent_targets,
            divergent_home_joins: self.chk.divergent_home_joins,
            compiled_body_checked: self.chk.compiled_body_checked,
            compiled_store_keeps: self.chk.compiled_store_keeps,
            compiled_call_keeps: self.chk.compiled_call_keeps,
            fn_hidden_arity: self.chk.fn_hidden_arity,
            hidden_keep_stores: self.chk.hidden_keep_stores,
            ffi_verbs: self.chk.ffi_verbs,
            builtin_verbs: self.chk.builtin_verbs,
            ffi_mints: self.chk.ffi_mints,
            instances: self.chk.instances,
            diagnostics,
        }
    }
}

fn find_while(stmts: &[Stmt], id: NodeId) -> Option<(&Expr, &[Stmt])> {
    for s in stmts {
        match s {
            Stmt::While {
                condition, body, ..
            } => {
                if s.id() == id {
                    return Some((condition, body));
                }
                if let Some(found) = find_while(body, id) {
                    return Some(found);
                }
            }
            Stmt::Do { body, .. } => {
                if let Some(found) = find_while(body, id) {
                    return Some(found);
                }
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                if let Some(found) = find_while(then_body, id).or_else(|| find_while(else_body, id))
                {
                    return Some(found);
                }
            }
            Stmt::LocalDecl { exprs, .. } => {
                for e in exprs {
                    if let Some(found) = find_while_expr(e, id) {
                        return Some(found);
                    }
                }
            }
            Stmt::Assignment { expr, .. } => {
                if let Some(found) = find_while_expr(expr, id) {
                    return Some(found);
                }
            }
            Stmt::IndexAssign {
                obj, key, value, ..
            } => {
                for e in [obj, key, value] {
                    if let Some(found) = find_while_expr(e, id) {
                        return Some(found);
                    }
                }
            }
            Stmt::Print { exprs, .. } => {
                for e in exprs {
                    if let Some(found) = find_while_expr(e, id) {
                        return Some(found);
                    }
                }
            }
            Stmt::Expr { expr, .. } => {
                if let Some(found) = find_while_expr(expr, id) {
                    return Some(found);
                }
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value
                    && let Some(found) = find_while_expr(v, id)
                {
                    return Some(found);
                }
            }
            Stmt::Break { .. } => {}
        }
    }
    None
}

fn find_while_expr(expr: &Expr, id: NodeId) -> Option<(&Expr, &[Stmt])> {
    match expr {
        Expr::Function { body, .. } => find_while(body, id),
        Expr::Call { callee, args, .. } => {
            find_while_expr(callee, id).or_else(|| args.iter().find_map(|a| find_while_expr(a, id)))
        }
        Expr::TableCtor { entries, .. } => entries.iter().find_map(|(_, v)| find_while_expr(v, id)),
        Expr::Index { obj, key, .. } => {
            find_while_expr(obj, id).or_else(|| find_while_expr(key, id))
        }
        Expr::Field { obj, .. } => find_while_expr(obj, id),
        Expr::BinaryOp { left, right, .. } => {
            find_while_expr(left, id).or_else(|| find_while_expr(right, id))
        }
        Expr::UnaryOp { expr: inner, .. } => find_while_expr(inner, id),
        _ => None,
    }
}

fn get_base_identifier(expr: &Expr) -> Option<&String> {
    match expr {
        Expr::Identifier { name, .. } => Some(name),
        Expr::Index { obj, .. } => get_base_identifier(obj),
        Expr::Integer { .. }
        | Expr::Float { .. }
        | Expr::Boolean { .. }
        | Expr::String { .. }
        | Expr::Nil { .. }
        | Expr::TableCtor { .. }
        | Expr::BinaryOp { .. }
        | Expr::UnaryOp { .. }
        | Expr::SysAllocCount { .. }
        | Expr::SysExecCount { .. }
        | Expr::FfiModule { .. }
        | Expr::AsyncModule { .. }
        | Expr::Field { .. }
        | Expr::Function { .. }
        | Expr::Call { .. } => None,
    }
}

pub(super) fn dotted_callee(callee: &Expr) -> Option<String> {
    let Expr::Field { obj, name, .. } = callee else {
        return None;
    };
    let base = match obj.as_ref() {
        Expr::Identifier { name: b, .. } => b.clone(),
        Expr::Field { .. } => dotted_callee(obj.as_ref())?,
        _ => return None,
    };
    Some(format!("{base}.{name}"))
}

pub(super) fn value_call_msg(name: &str) -> Diagnostic {
    Diagnostic::ty(format!(
        "'{name}' is not an expansion — a call through a value \
         needs a closure"
    ))
}

pub(super) fn calls_through_fn_var_msg() -> Diagnostic {
    Diagnostic::ty(
        "calls go through a macro's name — only macros \
     assigned directly to variables are callable",
    )
}

struct ReboundNames {
    out: BTreeSet<String>,
}

impl crate::visit::Visitor for ReboundNames {
    type Break = std::convert::Infallible;

    fn visit_assignment(
        &mut self,
        name: &str,
        _expr: &crate::ast::Expr,
        _loc: crate::ast::Loc,
        _id: crate::ast::NodeId,
    ) -> Result<(), std::convert::Infallible> {
        self.out.insert(name.to_string());
        Ok(())
    }
}

fn ever_rebound_names(ast: &[crate::ast::Stmt]) -> BTreeSet<String> {
    let mut v = ReboundNames {
        out: BTreeSet::new(),
    };
    let _ = crate::visit::walk_stmts(&mut v, ast);
    v.out
}

/// Card 3f Track B: the root-fn hoist table — callee Identifier id -> the
/// fn literal it names. A bare-name assignment target that is assigned
/// exactly once anywhere in the program (so its one fn literal IS the value
/// every call sees) is resolvable at every call site that no enclosing
/// `local` shadows, including one written before the definition. Keyed by
/// the callee reference's own id so the walk's binding generations never
/// enter the key. Reassigned names, `local` forward decls, and shadowed call
/// sites are simply absent — their calls keep today's answer.
fn hoist_root_fns(ast: &[Stmt]) -> BTreeMap<NodeId, NodeId> {
    struct Scan<'a> {
        assigns: &'a mut BTreeMap<String, Vec<Option<NodeId>>>,
        calls: &'a mut Vec<(NodeId, String)>,
        scopes: Vec<BTreeSet<String>>,
    }
    impl Scan<'_> {
        fn shadowed(&self, name: &str) -> bool {
            self.scopes.iter().any(|s| s.contains(name))
        }
        fn walk(&mut self, body: &[Stmt]) {
            for stmt in body {
                self.walk_stmt(stmt);
            }
        }
        fn walk_stmt(&mut self, stmt: &Stmt) {
            match stmt {
                Stmt::LocalDecl { names, exprs, .. } => {
                    // declared names shadow from here on (conservatively,
                    // inside the initializer too)
                    if let Some(scope) = self.scopes.last_mut() {
                        scope.extend(names.iter().cloned());
                    }
                    for e in exprs {
                        self.walk_expr(e);
                    }
                }
                Stmt::Assignment { name, expr, .. } => {
                    let fn_id = match expr {
                        Expr::Function { id, .. } => Some(*id),
                        _ => None,
                    };
                    self.assigns.entry(name.clone()).or_default().push(fn_id);
                    self.walk_expr(expr);
                }
                Stmt::IndexAssign {
                    obj, key, value, ..
                } => {
                    self.walk_expr(obj);
                    self.walk_expr(key);
                    self.walk_expr(value);
                }
                Stmt::While {
                    condition, body, ..
                } => {
                    self.walk_expr(condition);
                    self.scopes.push(BTreeSet::new());
                    self.walk(body);
                    self.scopes.pop();
                }
                Stmt::Do { body, .. } => {
                    self.scopes.push(BTreeSet::new());
                    self.walk(body);
                    self.scopes.pop();
                }
                Stmt::If {
                    condition,
                    then_body,
                    else_body,
                    ..
                } => {
                    self.walk_expr(condition);
                    self.scopes.push(BTreeSet::new());
                    self.walk(then_body);
                    self.walk(else_body);
                    self.scopes.pop();
                }
                Stmt::Print { exprs, .. } => {
                    for e in exprs {
                        self.walk_expr(e);
                    }
                }
                Stmt::Expr { expr, .. } => self.walk_expr(expr),
                Stmt::Return { value, .. } => {
                    if let Some(e) = value {
                        self.walk_expr(e);
                    }
                }
                Stmt::Break { .. } => {}
            }
        }
        fn walk_expr(&mut self, expr: &Expr) {
            match expr {
                Expr::Function { params, body, .. } => {
                    self.scopes.push(params.iter().cloned().collect());
                    self.walk(body);
                    self.scopes.pop();
                }
                Expr::Call { callee, args, .. } => {
                    if let Expr::Identifier { name, id } = callee.as_ref()
                        && !self.shadowed(name)
                    {
                        self.calls.push((*id, name.clone()));
                    }
                    self.walk_expr(callee);
                    for a in args {
                        self.walk_expr(a);
                    }
                }
                Expr::TableCtor { entries, .. } => {
                    for (_, e) in entries {
                        self.walk_expr(e);
                    }
                }
                Expr::Field { obj, .. } => self.walk_expr(obj),
                Expr::Index { obj, key, .. } => {
                    self.walk_expr(obj);
                    self.walk_expr(key);
                }
                Expr::UnaryOp { expr, .. } => self.walk_expr(expr),
                Expr::BinaryOp { left, right, .. } => {
                    self.walk_expr(left);
                    self.walk_expr(right);
                }
                _ => {}
            }
        }
    }
    let mut assigns: BTreeMap<String, Vec<Option<NodeId>>> = BTreeMap::new();
    let mut calls: Vec<(NodeId, String)> = Vec::new();
    let mut scan = Scan {
        assigns: &mut assigns,
        calls: &mut calls,
        scopes: vec![BTreeSet::new()],
    };
    scan.walk(ast);
    drop(scan);
    let single: BTreeMap<String, NodeId> = assigns
        .iter()
        .filter_map(|(name, asg)| match asg.as_slice() {
            [Some(fn_id)] => Some((name.clone(), *fn_id)),
            _ => None,
        })
        .collect();
    let mut out = BTreeMap::new();
    for (id, name) in calls {
        if let Some(fn_id) = single.get(&name) {
            out.insert(id, *fn_id);
        }
    }
    out
}
