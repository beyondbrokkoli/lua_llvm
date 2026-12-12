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
mod constraints;
mod exits;
mod fast_lane;
mod functions;
mod infer;
mod lattice;
mod nil;
mod omni;
mod pins;
mod rebind;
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
    prov: Option<Prov>,
    scalar_node: Option<usize>,
    // the binding's generation within its scope slot: 0 for a first
    // declaration, +1 on every same-scope redeclaration (a shadow).
    // Captures pin the generation they saw at definition, so a later
    // shadow cannot re-route an existing closure's capture onto the
    // new binding — the walk records it (fn_capture_gens) and the
    // lowerer resolves the capture against the archived slot (the
    // shadowed generation stays reachable until the lowering ends).
    binding_gen: u64,
}

impl Binding {
    fn new(shape: TableShape) -> Self {
        Binding {
            shape,
            fn_ptr: None,
            prov: None,
            scalar_node: None,
            binding_gen: 0,
        }
    }

    fn with_fn(shape: TableShape, fn_ptr: Option<NodeId>) -> Self {
        Binding {
            shape,
            fn_ptr,
            prov: None,
            scalar_node: None,
            binding_gen: 0,
        }
    }
}

type Scope = BTreeMap<String, Binding>;

type CallSiteBorrows = BTreeMap<(NodeId, NodeId), BTreeMap<String, BTreeSet<Option<i64>>>>;
type CallSiteBorrowGhosts = BTreeMap<(NodeId, NodeId), Vec<(String, Option<i64>, usize)>>;

struct WalkState {
    scopes: Vec<Scope>,
    changed: bool,
    arm_depth: usize,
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

/// Can two ghost keys name the same cell? Equal constants meet; Int and
/// Str lanes are disjoint storage; a dynamic key (None) could be anything,
/// so it answers true against everything.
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
    ret_path_keep_temps: BTreeMap<NodeId, Vec<usize>>,
    rebind_grants: BTreeMap<NodeId, BTreeMap<String, Vec<super::facts::Keep>>>,
    stored_ctor_parents: BTreeSet<usize>,
    row_value_stores: BTreeSet<NodeId>,
    move_poisons: BTreeMap<NodeId, BTreeSet<String>>,
    store_ghost_keeps: BTreeMap<NodeId, Vec<usize>>,
    ctor_ghost_keeps: BTreeMap<NodeId, Vec<(usize, usize)>>,
    displace_keeps: BTreeMap<NodeId, Vec<super::facts::Keep>>,
    release_sites: BTreeSet<NodeId>,
    release_keeps: BTreeMap<NodeId, Vec<super::facts::Keep>>,
    rebind_releases: BTreeMap<NodeId, BTreeSet<String>>,
    rebind_release_keeps: BTreeMap<(NodeId, String), Vec<super::facts::Keep>>,
    // Card 6 (model A): the names VALUE-rebound on the assignment arm —
    // the demotion set. A binding whose name appears here holds, at some
    // point in its life, a row it does not own, so its captured cell is
    // minted contains_tables-clear. Shadow displacements (the decl arm's
    // rebinds) are deliberately absent: the displaced binding survives in
    // the generation archive, and its cell keeps owning the row its
    // captures read.
    assign_rebinds: BTreeSet<String>,
    // The capture-sever poison suppresses a captured binding's own
    // death free (the possibly-moved law — the outer name's register
    // IS the cell after boxing), and the cell is a borrower (the name
    // was value-rebound, Card 6's demotion), so the cell's final
    // content has no freer at the scope exit. The lowerer's env-drain
    // owns it instead: it reads the cell's slot back and frees the
    // content when the last env holding the cell dies. Keyed by the
    // walk depth the binding died at, matching the lowerer's captured
    // set's precision.
    poisoned_cell_frees: BTreeSet<(usize, String)>,
    arm_free_sites: BTreeMap<NodeId, Vec<super::facts::ArmFreeEntry>>,
    arm_rebind_frees: BTreeMap<NodeId, Vec<super::facts::ArmFreeEntry>>,
    arm_do_exit_frees: BTreeMap<(NodeId, u8), Vec<super::facts::ArmFreeEntry>>,
    arm_root_exit_frees: Vec<super::facts::ArmFreeEntry>,
}

// Card 47: a binding's identity — (scope depth, name, generation).
// The walk's own scope structure already carries all three (the
// slot's `binding_gen`; the scope index); naming it lets every
// binding-keyed ledger answer a shadowing decl exactly — a shadow is
// a DIFFERENT key, never a wholesale replace of the outer binding's
// facts. The lowerer's archive already keeps this tuple anonymously
// (`(depth, name, gen)`); this is its named birth (Card 48 widens
// its use to the plans).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct BindingKey {
    pub depth: usize,
    pub name: Arc<str>,
    pub generation: u64,
}

struct HoldsState {
    hold_edges: BTreeMap<usize, BTreeSet<usize>>,
    cyclic_stores: BTreeMap<String, (String, usize)>,
    // Card 47: keyed by BINDING, not by name — the list belongs to
    // the binding that was live when the assignments executed, so a
    // shadowing decl cannot replace it (the Card 35 conviction:
    // `num_assigns` by name let a shadow's shape pass a negative
    // runtime guard past the nonneg gate).
    num_assigns: BTreeMap<BindingKey, Vec<NumExpr>>,
    // Card 47: every While of the guard shape, recorded on the
    // recorded pass with its LOOP-POINT scope stack. detect_fill_loop
    // re-runs on the CONVERGED walk from these records — the gates
    // read the converged per-binding facts (no plan survives a later
    // refusal — the stale-plan class A.7(2)) while every
    // scope-dependent resolution (the base sites, the Dense flip, the
    // visibility filters) reads the recorded stack: the same state
    // the mid-walk detection used to see, so a base the program later
    // moves-from or rebinds keeps the plan its loop point earned.
    fill_loops: Vec<(NodeId, String, Vec<Scope>)>,
    nil_severed: BTreeMap<String, BTreeSet<usize>>,
    moved_severed: BTreeMap<String, BTreeSet<usize>>,
    // The capture sever's own archive (the alm_bridge leak class): the
    // real sites a captured binding held when sever_creation_captures
    // poisoned it. The poison erases the shape, so a later rebind's
    // rebind_death sees no displaced sites — this archive is the
    // grant's trigger. A MOVE poison must never grant (the receiver
    // owns the moved value), which is why this is separate from
    // moved_severed.
    capture_severed: BTreeMap<String, BTreeSet<usize>>,
    // Card 48: the walk's recorded binding resolutions. ref_keys maps
    // every expression identifier the walk inferred to the BindingKey
    // it resolved to at the reference (the same recorded-resolution
    // move Card 47 made for NumExpr::Var); bind_keys maps each decl /
    // assignment target (stmt id, name) to the binding its shape
    // landed on. The lane's frames and the checker's mint_caps read
    // these — no consumer re-derives scope identity, so there is one
    // resolution authority (the walk) and every other pass speaks its
    // answer. Records are pass-invariant (scopes are syntactic), so
    // the fixpoint passes may also record; only the recorded pass's
    // stmt_* scratch is read (by the interleaved checker).
    ref_keys: BTreeMap<NodeId, BindingKey>,
    bind_keys: BTreeMap<(NodeId, String), BindingKey>,
    // The CURRENT statement's records, cleared per iteration of the
    // recorded pass's interleave loop and handed to chk.check_stmt —
    // the checker runs after the walk for the same statement, so the
    // keys it needs are exactly these.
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
    // the Absent fact's accumulators (Card 13c) — gated on --nil=minimal,
    // see nil.rs; empty under --nil=zero (the default records — D1's flip)
    nil_written_int: BTreeMap<usize, BTreeSet<i64>>,
    nil_written_str: BTreeMap<usize, BTreeSet<String>>,
    nil_dyn_int: BTreeSet<usize>,
    nil_dyn_str: BTreeSet<usize>,
    nil_escaped: BTreeSet<usize>,
    nil_read_candidates: BTreeMap<NodeId, BTreeSet<(usize, facts::NilKey)>>,
    nil_read_poisoned: BTreeSet<NodeId>,
    // Tier 3a: the numeric-pair consumers' bracket reads (see
    // facts.rs trap_reads) — gated on --nil=minimal, empty on the
    // default surface
    trap_read_candidates: BTreeSet<NodeId>,
    // Tier 3b-iv: the store face's bracket reads — the store's direct
    // RHS (see facts.rs trap_store_reads) — gated on --nil=minimal,
    // empty under --nil=zero (the default records — D1's flip). The value carries the
    // destination's RAW site set (roots/ghosts resolve at evaluation
    // time, the nil_read_candidates discipline): the destination gate
    // (Q10's amendment) reads the CONVERGED lattice, not the
    // record-time face.
    trap_store_read_candidates: BTreeMap<NodeId, BTreeSet<usize>>,
    // Tier 3b-i: the eq probe's bracket reads — the nil literal's
    // sibling under == / ~= (see facts.rs probe_reads) — gated on
    // --nil=minimal, empty under --nil=zero (the default records — D1's flip)
    probe_read_candidates: BTreeSet<NodeId>,
    // Tier 3b: the guarded value's eq-scalar face — the bracket reads
    // whose == / ~= sibling is a never-nil scalar-or-table (see
    // facts.rs guarded_eq_reads) — gated on --nil=minimal, empty on the
    // default surface
    guarded_eq_read_candidates: BTreeSet<NodeId>,
    // Tier 3b: the box-on-exit face's print-side bracket reads —
    // print's direct bracket args (see facts.rs box_exit_reads; the
    // store side routes from trap_store_read_candidates at evaluation)
    // — gated on --nil=minimal, empty under --nil=zero (the default records — D1's flip)
    box_read_candidates: BTreeSet<NodeId>,
    // Tier 3b: the two-probe eq — the eq/ne comparisons whose BOTH
    // operands are bracket reads (see facts.rs two_probe_eqs) — gated
    // on --nil=minimal, empty under --nil=zero (the default records — D1's flip). The value carries
    // the two operand nodes: the evaluation reads their nil_reads
    // membership (both absent stays out — the 13d fold's own arm).
    two_probe_eq_candidates: BTreeMap<NodeId, (NodeId, NodeId)>,
}

struct LayoutFactsState {
    name_dense: BTreeMap<(String, usize), bool>,
    fast_stores: BTreeMap<NodeId, super::facts::FastStoreElig>,
    reserve_plans: BTreeMap<NodeId, super::facts::ReservePlan>,
    seal_plans: BTreeMap<NodeId, BTreeMap<BindingKey, super::facts::SealPlan>>,
    border_seals: BTreeMap<NodeId, BTreeMap<BindingKey, i64>>,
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
    // Card 10 (S16): direct alias declarations (`local u = t`) — the
    // stored-param fact follows the chain, because a store through the
    // alias displaces the param's cell exactly as a store through the
    // param's own name would.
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
    // Card 10 (S16): a store whose base rides an alias chain of a param
    // displaces the param's cell exactly as a store through the param's
    // own name would — the stored-param fact follows the chain. The
    // chain is the syntactic view only: the walk-side recording stays
    // flow-sensitive (a rebound alias loses the cell ghost and records
    // nothing).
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
    ctor_lines: Vec<usize>,
    fn_rets: Vec<Option<TableShape>>,
    fn_edge_frames: Vec<Vec<TableShape>>,
    fn_ret_shapes: BTreeMap<NodeId, TableShape>,
    fn_ret_edge_shapes: BTreeMap<NodeId, Vec<TableShape>>,
    join_arm_shapes: BTreeMap<(NodeId, String), (TableShape, TableShape)>,
    join_tags: BTreeMap<NodeId, bool>,
    call_tags: BTreeMap<NodeId, Vec<bool>>,
    fn_scope_keys: BTreeMap<NodeId, (NodeId, u8)>,
    fn_body_sites: BTreeSet<usize>,
    fn_params: BTreeMap<NodeId, Vec<String>>,
    fn_store_params: BTreeMap<NodeId, BTreeSet<String>>,
    fn_param_sites: BTreeSet<usize>,
    // Card 10 (S16): the real sites a fn's param rebinds brought in
    // from outside its body — a param never owns, so the body's
    // scope-exit frees never fire on them (the caller's own binding
    // death frees the record exactly once). A fresh constructor's site
    // is the body's own (fn_body_sites) and stays owned.
    fn_rebind_borrowed_sites: BTreeMap<NodeId, BTreeSet<usize>>,
    // Card 9 (S15): per stored param, the cell ghost whose mint the
    // call sites feed with the argument's aliases — the ret-read
    // fiction's twin. The callee's own reads through the param chain
    // their borrower ghosts through this base, and the param's stores
    // see the same base in their obj aliases, so the root keep path
    // finds the callee's own borrowers without any call-site claim.
    param_cell_ghosts: BTreeMap<(NodeId, String), usize>,
    fn_moved_params: BTreeMap<NodeId, BTreeSet<String>>,
    fn_displace_params: BTreeMap<NodeId, BTreeMap<String, BTreeSet<Option<i64>>>>,
    fn_displace_upvals: BTreeMap<NodeId, BTreeMap<String, BTreeSet<Option<i64>>>>,
    // arm-gated stores to a param / upvalue: the store MAY displace at
    // run time (the arm may fire) but the walk cannot record it as a
    // displacement — the Card 5 policy keeps gated stores out of the
    // refusal so a skipping arm is never a false refusal. A
    // may-displace key forms the call-site claim (the slot keep's
    // input) and never reaches refuse_displaced_{arg,upval}; a dynamic
    // may-displace key can plan no keep at all (the slot keep requires
    // a constant key), so its run-side hazard stays under the net.
    fn_may_displace_params: BTreeMap<NodeId, BTreeMap<String, BTreeSet<Option<i64>>>>,
    fn_may_displace_upvals: BTreeMap<NodeId, BTreeMap<String, BTreeSet<Option<i64>>>>,
    fn_key_stores: BTreeMap<(NodeId, String, Option<i64>), BTreeSet<NodeId>>,
    call_site_borrows: CallSiteBorrows,
    call_site_borrow_ghosts: CallSiteBorrowGhosts,
    call_site_once: BTreeSet<(NodeId, NodeId)>,
    fn_ret_reads: BTreeMap<NodeId, BTreeMap<String, BTreeSet<Option<i64>>>>,
    fn_ret_read_impure: BTreeSet<NodeId>,
    ret_read_ghosts: BTreeMap<(NodeId, usize, Option<i64>), usize>,
    fn_keeps_displace: BTreeSet<(NodeId, String, Option<i64>)>,
    fn_ret_params: BTreeMap<NodeId, BTreeSet<usize>>,
    fn_ret_reach: BTreeMap<NodeId, BTreeSet<usize>>,
    fn_ret_reaches: Vec<BTreeSet<usize>>,
    fn_walk: Vec<(NodeId, Vec<String>)>,
    fn_scope_entries: Vec<usize>,
    fn_def_sites: BTreeMap<NodeId, BTreeMap<String, Option<NodeId>>>,
    fn_captures: BTreeMap<NodeId, BTreeSet<String>>,
    fn_capture_depths: BTreeMap<NodeId, BTreeMap<String, usize>>,
    fn_capture_gens: BTreeMap<NodeId, BTreeMap<String, u64>>,
    fn_body_depths: BTreeMap<NodeId, usize>,
    loop_scope_entries: Vec<usize>,
}

struct Ledger {
    diagnostics: Vec<Diagnostic>,
    conflict_reported: BTreeSet<usize>,
}

/// The deterministic Card 14 refusal pick: the minimum witness by
/// (line, kind rank, site) over sites whose converged element still
/// carries `Any` — a site that escalated to `Conflict` reports the
/// `Conflict` instead.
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
    let n = ctx.sites.len();
    let mut a = Analyzer {
        walk_pins,
        surface: *surface,
        pin_derived_exprs: BTreeSet::new(),
        pin_justified_names: BTreeSet::new(),
        walk: WalkState {
            scopes: vec![boundary_root_scope()],
            changed: false,
            arm_depth: 0,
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
            ret_path_keep_temps: BTreeMap::new(),
            rebind_grants: BTreeMap::new(),
            stored_ctor_parents: BTreeSet::new(),
            row_value_stores: BTreeSet::new(),
            move_poisons: BTreeMap::new(),
            store_ghost_keeps: BTreeMap::new(),
            ctor_ghost_keeps: BTreeMap::new(),
            displace_keeps: BTreeMap::new(),
            release_sites: BTreeSet::new(),
            release_keeps: BTreeMap::new(),
            rebind_releases: BTreeMap::new(),
            rebind_release_keeps: BTreeMap::new(),
            assign_rebinds: BTreeSet::new(),
            poisoned_cell_frees: BTreeSet::new(),
            arm_free_sites: BTreeMap::new(),
            arm_rebind_frees: BTreeMap::new(),
            arm_do_exit_frees: BTreeMap::new(),
            arm_root_exit_frees: Vec::new(),
        },
        holds: HoldsState {
            hold_edges: BTreeMap::new(),
            cyclic_stores: BTreeMap::new(),
            num_assigns: BTreeMap::new(),
            fill_loops: Vec::new(),
            nil_severed: BTreeMap::new(),
            moved_severed: BTreeMap::new(),
            capture_severed: BTreeMap::new(),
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
        },
        layout: LayoutFactsState {
            name_dense: BTreeMap::new(),
            fast_stores: BTreeMap::new(),
            fill_proofs: BTreeMap::new(),
            reserve_plans: BTreeMap::new(),
            seal_plans: BTreeMap::new(),
            border_seals: BTreeMap::new(),
            verdicts: vec![LayoutVerdict::Growing; n],
        },
        ctor_lines: ctx.ctor_lines.clone(),
        fn_rets: Vec::new(),
        fn_edge_frames: Vec::new(),
        fn_ret_shapes: BTreeMap::new(),
        fn_ret_edge_shapes: BTreeMap::new(),
        join_arm_shapes: BTreeMap::new(),
        join_tags: BTreeMap::new(),
        call_tags: BTreeMap::new(),
        fn_scope_keys: BTreeMap::new(),
        fn_body_sites: BTreeSet::new(),
        fn_params: BTreeMap::new(),
        fn_store_params: BTreeMap::new(),
        fn_param_sites: BTreeSet::new(),
        fn_rebind_borrowed_sites: BTreeMap::new(),
        param_cell_ghosts: BTreeMap::new(),
        fn_moved_params: BTreeMap::new(),
        fn_displace_params: BTreeMap::new(),
        fn_displace_upvals: BTreeMap::new(),
        fn_may_displace_params: BTreeMap::new(),
        fn_may_displace_upvals: BTreeMap::new(),
        fn_key_stores: BTreeMap::new(),
        call_site_borrows: BTreeMap::new(),
        call_site_borrow_ghosts: BTreeMap::new(),
        call_site_once: BTreeSet::new(),
        fn_ret_reads: BTreeMap::new(),
        fn_ret_read_impure: BTreeSet::new(),
        ret_read_ghosts: BTreeMap::new(),
        fn_keeps_displace: BTreeSet::new(),
        fn_ret_params: BTreeMap::new(),
        fn_ret_reach: BTreeMap::new(),
        fn_ret_reaches: Vec::new(),
        fn_walk: Vec::new(),
        fn_scope_entries: Vec::new(),
        fn_def_sites: BTreeMap::new(),
        fn_captures: BTreeMap::new(),
        fn_capture_depths: BTreeMap::new(),
        fn_capture_gens: BTreeMap::new(),
        fn_body_depths: BTreeMap::new(),
        loop_scope_entries: Vec::new(),
    };

    let mut prev_end: Vec<Scope> = Vec::new();
    let mut dbg_pass: u32 = 0;
    omni::begin_analysis();
    loop {
        dbg_pass += 1;
        crate::alm_dbgln!("[fixpoint] pass {dbg_pass}");
        omni::begin_pass(dbg_pass, "fixpoint");
        a.walk.changed = false;
        a.walk.scopes = vec![boundary_root_scope()];
        a.fn_def_sites.clear();
        a.fn_captures.clear();
        a.fn_capture_depths.clear();
        a.fn_capture_gens.clear();
        a.walk_stmts(None, ctx.ast);
        let end = a.walk.scopes.clone();
        let stable = end == prev_end && !a.walk.changed;
        prev_end = end.clone();
        omni::dump_scopes(&format!("end of fixpoint pass {dbg_pass}"), &end);
        if stable {
            break;
        }
    }

    // The Absent fact evaluates the moment the fixpoint converges —
    // before the checker starts (13d's phase-order law): every type
    // decision must see the proven-absent reads on the first try, and
    // the repr law (store_value / OrdPair panic on mismatch) leaves no
    // second chance. The accumulators are complete here: the recorders
    // are flag-gated, never recording-gated, so every fixpoint pass
    // contributed, and the recorded pass below replays the same
    // converged events into idempotent unions.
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

    // Card 14 (--dynamic=minimal): the zero-exception law — every
    // implicit widening to Ty::Any at the adopt-flip refuses. Keyed on
    // the witness map itself: adopt_lines only scans top-level
    // surviving bindings, so block-local, fn-local, loop-local, and
    // anonymous-ctor flips would slip past it. Sites that escalated to
    // Conflict are excluded — the Conflict error is the report — and
    // harder elems_diags take precedence. Firing skips the recorded
    // pass and the checker: the refusal is the whole report.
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
    });
    let mut checker_ran = elems_diags.is_empty() && !dynamic_refused;
    let mut last_post: Option<Vec<Scope>> = None;
    let mut walk_completed = !dynamic_refused;
    if !dynamic_refused {
        let rec: Gate = Some(Recording { _priv: () });
        a.walk.scopes = vec![boundary_root_scope()];
        a.pin_derived_exprs.clear();
        a.pin_justified_names.clear();
        omni::begin_pass(0, "interleave");
        for stmt in ctx.ast {
            if let Some(post) = &last_post {
                debug_assert_eq!(
                    a.walk.scopes, *post,
                    "the interleaving broke: the walk moved between the checker's snapshots"
                );
            }
            chk.snapshot_pre(&a.walk, &a.holds.moved_severed);
            // Card 48: the statement's recorded binding resolutions —
            // cleared per iteration, filled by the walk's decl/assign
            // arms and infer_expr's identifier arm, read by the
            // checker's mint_caps faces. The walk of this statement
            // completes before its check, so the records are whole.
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
            chk.snapshot_post(&a.walk, &a.holds.moved_severed);
            last_post = Some(a.walk.scopes.clone());
            // Card 48: the statement's recorded binding resolutions —
            // keyed by (stmt id, name) and expression id over the
            // whole subtree, so the checker's recursive check_block
            // faces resolve nested statements from the same maps.
            let stmt_binds = a.holds.stmt_binds.clone();
            let stmt_refs = a.holds.stmt_refs.clone();
            // Card 59: the accumulated (stmt id, name) records ride
            // along — bind_keys is never cleared, so this is the
            // whole recorded resolution history to date, and an
            // expansion re-checking an earlier statement's body
            // reads its decls' keys from it.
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
            // Card 47: the plan is derived from the CONVERGED walk.
            // The recorded pass only recorded the candidate loops; the
            // re-derivation clears the mid-walk state and re-runs the
            // full gate set on the converged per-binding facts, so no
            // plan survives a later refusal (the stale-plan class: a
            // loop whose guard was provably non-negative at its first
            // visit and not afterwards kept its reserve and its fast
            // arm).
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
        if checker_ran {
            chk.finish(&mut a.lattice.unknowns);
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

    let mut facts = a
        .into_recorded(
            adopt_lines,
            static_elems,
            elems_diags,
            chk_facts,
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
    facts.check_row_reads();
    facts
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
    call_tags: BTreeMap<NodeId, Vec<bool>>,
    adopt_lines: BTreeMap<String, usize>,
    static_elems: Vec<crate::shape::Ty>,
    elems_diags: Vec<Diagnostic>,
    chk: checker::CheckFacts,
    // evaluated pre-checker (the phase-order law above), carried here
    // so into_facts emits the same set the checker consumed
    nil_reads: BTreeSet<NodeId>,
    // Tier 3a: the trap set, evaluated beside nil_reads (the lowerer's
    // consume; the checker is not consulted)
    trap_reads: BTreeSet<NodeId>,
    // Tier 3b-iv: the store-trap set, evaluated beside nil_reads (the
    // lowerer's consume; the checker is not consulted — the store
    // trap is a lowering fact, the RHS read's typing is unchanged)
    trap_store_reads: BTreeSet<NodeId>,
    // Tier 3b-i: the probe set, evaluated beside nil_reads — carried
    // through the checker (the nil-literal law's one opened position
    // keys on it) and consumed by the lowerer (the presence mint)
    probe_reads: BTreeSet<NodeId>,
    // Tier 3b: the guarded value's two sets, evaluated beside nil_reads
    // (the lowerer's consume; the checker is not consulted — the
    // guarded value is a lowering fact, the read's typing is unchanged,
    // Q15's invariant)
    guarded_eq_reads: BTreeSet<NodeId>,
    box_exit_reads: BTreeSet<NodeId>,
    // Tier 3b: the two-probe eq set, evaluated beside nil_reads —
    // carried through the checker (the mixed shape's acceptance keys on
    // it) and consumed by the lowerer (the tree / its reduction)
    two_probe_eqs: BTreeSet<NodeId>,
}

impl Analyzer {
    // the carrier chain's tenth slot: the two-probe eq rides beside the
    // guarded value's two (each Tier-3 fact lands one argument, the
    // probe beside the trap, the store trap beside both, the guarded
    // value's two beside the probe, the two-probe eq beside them)
    #[allow(clippy::too_many_arguments)]
    fn into_recorded(
        self,
        adopt_lines: BTreeMap<String, usize>,
        static_elems: Vec<crate::shape::Ty>,
        elems_diags: Vec<Diagnostic>,
        chk: checker::CheckFacts,
        nil_reads: BTreeSet<NodeId>,
        trap_reads: BTreeSet<NodeId>,
        trap_store_reads: BTreeSet<NodeId>,
        probe_reads: BTreeSet<NodeId>,
        guarded_eq_reads: BTreeSet<NodeId>,
        box_exit_reads: BTreeSet<NodeId>,
        two_probe_eqs: BTreeSet<NodeId>,
    ) -> Recorded {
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
            call_tags: self.call_tags,
            adopt_lines,
            static_elems,
            elems_diags,
            chk,
            nil_reads,
            trap_reads,
            trap_store_reads,
            probe_reads,
            guarded_eq_reads,
            box_exit_reads,
            two_probe_eqs,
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

        // Card 45: pre_satisfied is a property of the allocation site —
        // a base is pre-satisfied when one of its real sites is an
        // ffi.new mint's site (the mint was born with its capacity, so
        // the plan's reserve is already answered). The by-name lookup
        // this replaces (`mint_caps.contains(base-name)`) answered any
        // binding that happened to carry the mint's birth name.
        let mint_sites: BTreeSet<usize> = self
            .chk
            .ffi_mints
            .keys()
            .filter_map(|id| self.lattice.sites.get(id).copied())
            .collect();
        for plan in self.layout.reserve_plans.values_mut() {
            plan.pre_satisfied = plan
                .pre_header
                .iter()
                .filter(|pb| pb.sites.iter().any(|s| mint_sites.contains(s)))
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
            ret_path_frees: self.own.ret_path_frees,
            break_path_frees: self.own.break_path_frees,
            ret_path_keep_frees: self.own.ret_path_keep_frees,
            ret_path_keep_temps: self.own.ret_path_keep_temps,
            rebind_frees: self.own.rebind_grants,
            move_poisons: self.own.move_poisons,
            fast_stores: self.layout.fast_stores,
            reserve_plans: self.layout.reserve_plans,
            seal_plans: self.layout.seal_plans,
            border_seals: self.layout.border_seals,
            fill_proofs: std::mem::take(&mut self.layout.fill_proofs),
            site_names: self.chk.site_names,
            stored_ctor_parents: self.own.stored_ctor_parents,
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
            eq_folds: self.chk.eq_folds,
            cell_children,
            fn_scope_keys: self.fn_scope_keys,
            join_tags: self.join_tags,
            call_tags: self.call_tags,
            store_ghost_keeps: self.own.store_ghost_keeps,
            ctor_ghost_keeps: self.own.ctor_ghost_keeps,
            displace_keeps: self.own.displace_keeps,
            release_sites: self.own.release_sites,
            release_keeps: self.own.release_keeps,
            rebind_releases: self.own.rebind_releases,
            rebind_release_keeps: self.own.rebind_release_keeps,
            assign_rebinds: self.own.assign_rebinds,
            poisoned_cell_frees: std::mem::take(&mut self.own.poisoned_cell_frees),
            arm_free_sites: self.own.arm_free_sites,
            arm_rebind_frees: self.own.arm_rebind_frees,
            arm_do_exit_frees: self.own.arm_do_exit_frees,
            arm_root_exit_frees: self.own.arm_root_exit_frees,
            fn_touched: BTreeMap::new(),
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
            closure_fields: self.chk.closure_fields,
            call_fns: self.chk.call_fns,
            ffi_verbs: self.chk.ffi_verbs,
            builtin_verbs: self.chk.builtin_verbs,
            ffi_mints: self.chk.ffi_mints,
            instances: self.chk.instances,
            diagnostics,
        }
    }
}

// Card 47: locate a While by its NodeId — the post-convergence
// re-derivation re-runs detect_fill_loop on the AST's own
// condition/body. Function bodies count: a callee's fill loop
// records at its While arm and must be re-found here.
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
