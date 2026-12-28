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
// O7c (the location-law amendment): own_build.rs is now three siblings — own_inputs.rs (the seam) + own_build.rs (the driver) + own_derive.rs (the derivations).
pub mod own_build;
pub mod own_cfg;
mod own_derive;
pub mod own_facts;
mod own_inputs;
pub mod own_solve;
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
    /// Card P3g: the declaring function (None = the root chunk) — the
    /// owner coordinate the capture maps resolve against.
    decl_fn: Option<NodeId>,
    prov: Option<Prov>,
    scalar_node: Option<usize>,
    binding_gen: u64,
    // Card 60: the binding's compile-time key value — a string or
    // integer literal (or a copy of another binding's const). None is
    // the wildcard: the key is a runtime value the walk cannot pin.
    // Re-derived at every binding write; joined to None when joined
    // sources disagree (join_key_const).
    key_const: Option<GhostKey>,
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
        }
    }
}

type Scope = BTreeMap<String, Binding>;

type CallSiteBorrows = BTreeMap<(NodeId, NodeId), BTreeMap<String, BTreeSet<Option<i64>>>>;
type CallSiteBorrowGhosts = BTreeMap<(NodeId, NodeId), Vec<(String, Option<i64>, usize)>>;
type CallSiteDisplace = BTreeMap<NodeId, BTreeMap<String, BTreeSet<Option<i64>>>>;
type CallSiteBorrowCensus = BTreeMap<(NodeId, usize), (BTreeSet<Option<i64>>, bool)>;

struct WalkState {
    scopes: Vec<Scope>,
    // Card P3a-1: the housed ghosts each open scope can see — kept in
    // strict 1-to-1 lockstep with `scopes` (same pushes, pops and pass
    // resets). A dying binding only spares ghosts housed in its OWN
    // scope chain: a housing in one function's walk must never plan a
    // keep on another function's exit rows (the inline call's return
    // edge resolves before the housing's capture could ever run).
    scope_housed_ghosts: Vec<BTreeSet<usize>>,
    /// Card P3g: the enclosing-function stack at the decl sites —
    /// None = the root chunk. Pushed per walk_fn_def body.
    owner_fn_stack: Vec<Option<NodeId>>,
    changed: bool,
    arm_depth: usize,
    boundary_fix: Option<Ty>,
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
    /// Card P3g: the function whose body the walk is currently inside
    /// (None = the root chunk) — the owner stamped onto every binding
    /// declared there.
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
    /// Card F6a (trap 3): the row ghost → minting ctor SITE reverse
    /// index — the compiled-call gate recovers a caller-held
    /// argument's mint when the binding's own aliases have degraded
    /// to the ghost identity.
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

// Card 60: two consts join to their common value, anything else to the
// wildcard — a const survives a join only when every joined source
// agrees on it. Monotone toward None (the fixpoint's termination
// argument is unchanged).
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
    /// Card P1: the self-returning call rebinds — per statement, the
    /// rebound names whose RHS is a call returning strictly that
    /// argument's position back (the row hands itself to the same
    /// name). The strict faces skip the rebind-death claim and keep
    /// their sites; the mixed faces ride the lowerer's returned-row
    /// keep. Read by the solve's assignment transfer and the lowerer's
    /// rebind-grant emitter.
    self_rebinds: BTreeMap<NodeId, BTreeSet<String>>,
    stored_ctor_parents: BTreeSet<usize>,
    /// Card F6a (trap 3): ctor sites whose tables house rows a COMPILED
    /// callee stores through its parameters — the contains_tables raise
    /// at the mint.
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
    /// Card F6a hardening (compile-diff S3): the severed CAPTURED
    /// bindings, UNFILTERED by alias-site visibility — the S3
    /// capture wall reads the plain sever verdict; the rebind law
    /// keeps its site-filtered view above.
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

/// Card F7 Stage 1, Round 2: the syntactic pass-through edges of one
/// fn body — per call site, the argument positions whose identifier
/// may alias one of the fn's parameters, directly or through the
/// body's alias chains. The roots are SETS (`u` may alias `p1` on one
/// arm and `p2` on another — both propagate), and the discipline is
/// the FrameBorrowProbe's made walk-side, hardened:
///
/// * parameter names seed their own root sets;
/// * an identifier-to-identifier assignment carries the source's root
///   set over, and any other assignment clears it — at `arm_depth == 0`
///   the assignment REPLACES the binding's root set (a straight-line
///   rebind away from the parameter ends the alias), inside an arm or
///   loop body it UNIONS (the arm may not run, so a pre-arm root
///   survives; the store after the `if` cannot know which arm ran);
/// * the assignment lands in the INNERMOST scope containing the name
///   (an outer local rebound inside an arm updates the outer binding,
///   which survives the arm's pop), falling back to the innermost
///   scope for a fresh name;
/// * `local` declarations walk their RHS exprs FIRST (Lua's own
///   evaluation order: `local p = inner_ret(p)` reads the OUTER `p`,
///   and `local a, b = b, a` swaps the pre-decl roots), then insert
///   every declared name's roots into the current scope;
/// * each `if` arm and loop body walks in its own scope with
///   `arm_depth` raised (a root minted inside dies with it); `do ...
///   end` blocks push a scope WITHOUT raising `arm_depth` (they
///   execute unconditionally, and an outer-local assignment updates
///   the outer binding directly);
/// * `for` loops arrive desugared (`do local i = start; while … do
///   do BODY end; i = i + 1 end end`) — the loop variable is a fresh
///   `local` declaration, so it can never inherit a parameter's root,
///   and its body rides the `while`'s raised `arm_depth`;
/// * nested fn literals are skipped — their calls belong to their own
///   body's scan.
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

    /// The innermost scope containing `name` — an assignment to an
    /// outer local (inside an arm, a loop body, or a `do` block)
    /// updates THAT binding, so the root survives the scope's pop —
    /// falling back to the innermost scope for a fresh name.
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

    /// The name's root set after this assignment: REPLACED on a
    /// straight-line path (a rebind away from the parameter ends the
    /// alias), UNIONED inside an arm or loop body (the arm may not
    /// run — a pre-arm root must survive it). An EMPTY set is still
    /// recorded: presence marks the binding's scope, so a later arm
    /// assignment finds the outer binding instead of minting a
    /// rootless one in the arm's own scope.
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
        // The RHS exprs walk FIRST, against the PRE-decl scopes: the
        // declared names do not shadow their own initializers (Lua's
        // evaluation order), so `local p = inner_ret(p)` passes the
        // parameter and `local a, b = b, a` swaps the pre-decl roots.
        for e in exprs {
            crate::visit::walk_expr(self, e)?;
        }
        for (i, name) in names.iter().enumerate() {
            let roots = match exprs.get(i) {
                Some(Expr::Identifier { name: src, .. }) => self.root_of(src),
                _ => BTreeSet::new(),
            };
            // An EMPTY set is still recorded (a fresh `local u = {}`
            // must shadow — and be findable for later assignments —
            // without inheriting an outer root).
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
        // The RHS walks FIRST, against the pre-assignment scopes.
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
        // The loop body may run any number of times (including zero):
        // its own scope, with `arm_depth` raised so its assignments
        // union into the outer bindings instead of replacing them.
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
        // A `do` block executes unconditionally: its own scope, but
        // `arm_depth` UNCHANGED — an outer-local assignment updates
        // the outer binding directly (replace semantics at depth 0).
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
        // Each arm walks against the PRE-arm roots in its own scope
        // with `arm_depth` raised: an arm's assignment UNIONS into the
        // outer bindings (the arm may not run), and a root minted
        // inside the arm dies with it — the store after the `if`
        // cannot know which arm ran, so every arm's new roots stand.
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
        // A nested fn literal's body is its own scan (its own
        // fn-walk entry collects it); this scan never descends.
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
    // O4a fix 3: the names any assignment rebinds anywhere in the
    // program (one pre-analysis AST walk). The sever relaxation
    // reads it: a captured binding that is never rebound cannot
    // diverge from the closure's cell, so the sever's poison
    // protects nothing — the relaxation stops severing exactly
    // there (the owner-cell gate rides beside it in
    // `sever_relaxable`).
    relax_ever_rebound: BTreeSet<String>,
    ctor_lines: Vec<usize>,
    fn_rets: Vec<Option<TableShape>>,
    fn_edge_frames: Vec<Vec<TableShape>>,
    fn_ret_shapes: BTreeMap<NodeId, TableShape>,
    fn_ret_edge_shapes: BTreeMap<NodeId, Vec<TableShape>>,
    join_arm_shapes: BTreeMap<(NodeId, String), (TableShape, TableShape)>,
    join_tags: BTreeMap<NodeId, bool>,
    fn_scope_keys: BTreeMap<NodeId, (NodeId, u8)>,
    fn_body_sites: BTreeSet<usize>,
    fn_params: BTreeMap<NodeId, Vec<String>>,
    fn_store_params: BTreeMap<NodeId, BTreeSet<String>>,
    /// Card F6a Stage 2: the compiled marks (post-fixpoint, pre-check).
    compiled_fns: BTreeSet<NodeId>,
    compiled_calls: BTreeSet<NodeId>,
    compiled_scc: BTreeMap<NodeId, NodeId>,
    fn_parents: BTreeMap<NodeId, NodeId>,
    fn_param_sites: BTreeSet<usize>,
    fn_rebind_borrowed_sites: BTreeMap<NodeId, BTreeSet<usize>>,
    param_cell_ghosts: BTreeMap<(NodeId, String), usize>,
    fn_moved_params: BTreeMap<NodeId, BTreeSet<String>>,
    fn_displace_params: BTreeMap<NodeId, BTreeMap<String, BTreeSet<Option<i64>>>>,
    fn_displace_upvals: BTreeMap<NodeId, BTreeMap<String, BTreeSet<Option<i64>>>>,
    fn_may_displace_params: BTreeMap<NodeId, BTreeMap<String, BTreeSet<Option<i64>>>>,
    fn_may_displace_upvals: BTreeMap<NodeId, BTreeMap<String, BTreeSet<Option<i64>>>>,
    fn_key_stores: BTreeMap<(NodeId, String, Option<i64>), BTreeSet<NodeId>>,
    call_site_borrows: CallSiteBorrows,
    call_site_borrow_ghosts: CallSiteBorrowGhosts,
    call_site_once: BTreeSet<(NodeId, NodeId)>,
    /// Card F7 Stage 1: the transitive displacement records — a
    /// pass-through argument (this call's argument resolves,
    /// syntactically, to an enclosing fn's parameter) makes the
    /// callee's param-store fates the enclosing fn's own: `inner`'s
    /// store through its parameter, fed `outer`'s parameter,
    /// displaces rows only the enclosing call sites can see. DEDICATED
    /// maps — the walk's own displacement facts stay byte-identical
    /// for every existing consumer; these feed the checker's W1
    /// summary and the transitive call-site claims only. Monotone
    /// unions over the fixpoint converge the multi-hop chains and the
    /// recursion SCCs (table-carrying cycles refuse via
    /// `refuse_table_cycles` regardless). Dump-excluded (N1–N4).
    fn_transitive_displace_params: CallSiteDisplace,
    fn_transitive_may_displace_params: CallSiteDisplace,
    /// Card F7 Stage 1: the parameters whose recorded stores ride
    /// inside a loop — the summary's `loop_nested` face. Dump-excluded.
    fn_loop_store_params: BTreeSet<(NodeId, String)>,
    /// Card F7 Stage 1: the syntactic pass-through edges — per call
    /// site, the argument positions whose identifier may alias one of
    /// an enclosing fn's parameters (direct name or through the body's
    /// alias chains, the FrameBorrowProbe's frame-root discipline made
    /// walk-side; Round 2: the roots are SETS, so a may-alias merge
    /// across arms propagates to every parameter it may name).
    /// Computed at each fn's body-walk entry; static facts,
    /// recomputed identically on every fixpoint pass. Dump-excluded.
    fn_passthrough_sites: BTreeMap<NodeId, BTreeMap<usize, BTreeSet<String>>>,
    /// Card F7 Stage 1: the transitive call-site claims — the same
    /// borrower-filtered claim the walk records from a callee's own
    /// displacement facts, computed from the transitive records so a
    /// nested compiled store walls the enclosing call site.
    /// Dump-excluded.
    transitive_call_site_borrows: CallSiteBorrows,
    /// Card F7 Stage 1: the site borrower census — per call site whose
    /// callee has no single fn home (a divergent dispatch's joined
    /// binding, a Ruling-3 capture-free returned fn bound to a local,
    /// among them), the arg positions' claimed keys plus the
    /// dynamic-borrower wildcard. BOTH W1 walls intersect it with the
    /// fate keys (`w1_claim_hits`). Round 2: the merge is a UNION and
    /// the lifecycle matches `call_site_borrows` (never pass-cleared).
    /// Dump-excluded.
    call_site_borrow_census: CallSiteBorrowCensus,
    fn_ret_reads: BTreeMap<NodeId, BTreeMap<String, BTreeSet<Option<i64>>>>,
    fn_ret_read_impure: BTreeSet<NodeId>,
    ret_read_ghosts: BTreeMap<(NodeId, usize, Option<i64>), usize>,
    fn_ret_params: BTreeMap<NodeId, BTreeSet<usize>>,
    /// Card P1: the functions carrying at least one table return that
    /// reaches NO parameter (a fresh ctor or a slot read) — the
    /// strict-alias detection's negative half: a function here never
    /// hands its parameter back verbatim.
    fn_ret_fresh: BTreeSet<NodeId>,
    fn_ret_reach: BTreeMap<NodeId, BTreeSet<usize>>,
    fn_ret_reaches: Vec<BTreeSet<usize>>,
    fn_walk: Vec<(NodeId, Vec<String>)>,
    fn_scope_entries: Vec<usize>,
    fn_def_sites: BTreeMap<NodeId, BTreeMap<String, Option<NodeId>>>,
    fn_captures: BTreeMap<NodeId, BTreeSet<String>>,
    /// O7: the Step-4 deferrals — the would-be `check_row_ownership`
    /// refusals the walk records and continues past; the builder
    /// adjudicates on the solve's displacement evidence.
    step4_deferrals: Vec<super::own_facts::Step4Deferral>,
    fn_capture_depths: BTreeMap<NodeId, BTreeMap<String, usize>>,
    fn_capture_gens: BTreeMap<NodeId, BTreeMap<String, u64>>,
    /// Card P3g: the declaring owner per captured name — the CAPTURER
    /// fn node keys the outer map; the value names the binding's
    /// OWNER function (None = root chunk). NodeId/String only (N3).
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

/// The analysis seam's classic face — `ShapeFacts` alone, the face
/// the direct callers (the bridge's analysis-only tests among them)
/// have always consumed. The builder runs inside it exactly as in
/// `analyze_with_own` and its verdicts are dropped here: the ruled
/// transport is `analyze_stage`'s `Analyzed.own_facts`.
pub fn analyze(ctx: &AnalysisContext<'_>, walk_pins: bool, surface: &Surface) -> ShapeFacts {
    analyze_with_own(ctx, walk_pins, surface).0
}

/// The builder-bearing face: the facts plus the ownership verdicts
/// (Card O1's Step 5.5). The pipeline's `analyze_stage` consumes
/// this one.
pub fn analyze_with_own(
    ctx: &AnalysisContext<'_>,
    walk_pins: bool,
    surface: &Surface,
) -> (ShapeFacts, own_facts::OwnFacts) {
    let plan = crate::surface::CompilePlan::of_surface(surface);
    analyze_with_own_plan(ctx, walk_pins, surface, &plan)
}

/// Card F6a Stage 2: the plan-bearing face — `CompilePlan.overrides`
/// reaches the marking pass; library callers (and the F6a pins) name
/// fns here, never in source.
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
        fn_ret_shapes: BTreeMap::new(),
        fn_ret_edge_shapes: BTreeMap::new(),
        join_arm_shapes: BTreeMap::new(),
        join_tags: BTreeMap::new(),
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
        fn_ret_reads: BTreeMap::new(),
        fn_ret_read_impure: BTreeSet::new(),
        ret_read_ghosts: BTreeMap::new(),
        fn_ret_params: BTreeMap::new(),
        fn_ret_fresh: BTreeSet::new(),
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

    let mut prev_end: Vec<Scope> = Vec::new();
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
        a.fn_def_sites.clear();
        a.fn_captures.clear();
        a.step4_deferrals.clear();
        a.fn_capture_depths.clear();
        a.fn_capture_gens.clear();
        a.fn_capture_owners.clear();
        a.walk_stmts(None, ctx.ast);
        let end = a.walk.scopes.clone();
        let stable = end == prev_end && !a.walk.changed;
        prev_end = end.clone();
        omni::dump_scopes(&format!("end of fixpoint pass {dbg_pass}"), &end);
        if stable {
            break;
        }
    }

    // Card F6a Stage 2: the marking pass — the static call graph and
    // the recursion SCCs over the now-final `fn_def_sites`, BEFORE the
    // checker's first `expand_call` (Ruling 2's ordering mandate).
    let marks = compile_marks::compute(&a, ctx, plan);
    a.compiled_fns = marks.compiled_fns.clone();
    a.compiled_calls = marks.compiled_calls.clone();
    a.compiled_scc = marks.compiled_scc.clone();
    a.fn_parents = marks.fn_parents.clone();

    // Card F6a (Ruling 5 scope): a COMPILED fn whose return passes a
    // parameter through with a TABLE-typed return refuses — the
    // cross-frame row ownership for table-carrying recursion needs
    // the two-pass summary fixpoint (the one-pass summaries recurse
    // on exactly this shape: the pre-existing latent overflow the W5
    // wall hid; F6b lifts it). Scalar and env-read flows compile.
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
        // Card F7 Stage 1: the walk's displacement facts and the
        // Stage-1 transitive enrichment, cloned fixpoint-final — the
        // interleave's recorded pass replays the last fixpoint pass's
        // values exactly, so the clones are current for every site.
        fn_displace_params: a.fn_displace_params.clone(),
        fn_may_displace_params: a.fn_may_displace_params.clone(),
        fn_transitive_displace_params: a.fn_transitive_displace_params.clone(),
        fn_transitive_may_displace_params: a.fn_transitive_may_displace_params.clone(),
        fn_loop_store_params: a.fn_loop_store_params.clone(),
        call_site_borrows: a.call_site_borrows.clone(),
        transitive_call_site_borrows: a.transitive_call_site_borrows.clone(),
        call_site_borrow_census: a.call_site_borrow_census.clone(),
    });
    let mut checker_ran = elems_diags.is_empty() && !dynamic_refused;
    let mut last_post: Option<Vec<Scope>> = None;
    let mut walk_completed = !dynamic_refused;
    if !dynamic_refused {
        let rec: Gate = Some(Recording { _priv: () });
        a.walk.scopes = vec![boundary_root_scope()];
        a.walk.scope_housed_ghosts = vec![BTreeSet::new()];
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

    // Step 5.5 — the ownership builder (Card O1): after the checker's
    // exports are complete and before `into_recorded` drops the
    // Analyzer-internal evidence, both converged Analyzer evidence and
    // complete `instances`/`env_faces` are alive at once. Gated on a
    // clean, checker-backed pass; the reconcile is the no-op O2 lights
    // per residual class, so O1's verdicts ride `Analyzed` dead and
    // every dump and lowering stays byte-identical.
    let own_facts = if checker_ran && a.ledger.diagnostics.is_empty() && elems_diags.is_empty() {
        let param_seeds = {
            let call_callee = own_build::index_call_callees_root(ctx.ast);
            let inputs = own_build::OwnInputs::gather(ctx, &a, &chk_facts, &call_callee);
            let facts = own_build::run(&inputs);
            let seeds = own_build::param_seed_allocs(&facts, &inputs);
            (facts, seeds)
        };
        let (facts, param_seeds) = param_seeds;
        // O7: the capture filter — the temp-row model's builder half.
        // A planned temp (any of the three lanes) whose row a CAPTURED
        // cell houses at its exit dies with that cell's env box, not
        // at the enclosing statement: the free would fire under the
        // box while the closure that reads the row still lives (the
        // S2/S2b released-row fatal). The verdict is the solve's own
        // record rendered — cell_classes name the capture, exit_allocs
        // name the row — never the walk's guess. The owns-flip (the
        // coupled half, in `assemble`) flips exactly such cells when
        // no parent binding names the row, so the pair is causal: the
        // filter alone leaks (the box spares its borrower), the flip
        // alone double-frees.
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
        // The mechanical safety invariant: no walk-planned temp dies
        // under a captured cell — the flip's rows are a subset of the
        // filtered rows, so a teardown free can never race a planned
        // temp free.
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
    // O5: the arbitrated exit-edge rows (the lowerer's one edge map).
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
    adopt_lines: BTreeMap<String, usize>,
    static_elems: Vec<crate::shape::Ty>,
    elems_diags: Vec<Diagnostic>,
    chk: checker::CheckFacts,
    /// Card P3g: carried into ShapeFacts (owner-scoped capture keys).
    fn_capture_owners: BTreeMap<NodeId, BTreeMap<String, Option<NodeId>>>,
    /// Card F6a: carried into ShapeFacts (the compiled-call
    /// contains_tables gate).
    fn_store_params: BTreeMap<NodeId, BTreeSet<String>>,
    /// Card F6a (audit fix 5): the fresh-return `$ret#` verdict.
    fn_ret_fresh: BTreeSet<NodeId>,
    /// Card F6a Stage 2: the compiled marks.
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
}

impl Analyzer {
    #[allow(clippy::too_many_arguments)]
    fn into_recorded(
        self,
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
        // Card F6b Stage 2b (the R3 lift): the checker's route upgrades
        // (the call-through sites routed compiled) ride the checker's
        // own set — the facts' compiled_calls is the MARKS' set plus
        // every upgrade, so the lowerer's route agrees with the
        // checker's.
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
            adopt_lines,
            static_elems,
            elems_diags,
            chk,
            fn_capture_owners,
            fn_store_params: self.fn_store_params,
            fn_ret_fresh: self.fn_ret_fresh,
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
            // Only uncaptured pure ffi.new mints may skip pre-header alm_tbl_reserve:
            // mixed bindings need reserve/layout checks, and captured upvalues can be
            // freed via a closure alias before the loop runs (header_is_sane firewall).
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
            // Card F6a: the compiled marks ride empty until the
            // Stage-2 gate opens; the store-param summary exports for
            // the compiled-call contains_tables raise.
            compiled_fns: self.compiled_fns,
            compiled_calls: self.compiled_calls,
            compiled_scc: self.compiled_scc,
            fn_store_params: self.fn_store_params,
            fn_ret_fresh: self.fn_ret_fresh,
            closure_fields: self.chk.closure_fields,
            call_fns: self.chk.call_fns,
            divergent_calls: self.chk.divergent_calls,
            divergent_targets: self.chk.divergent_targets,
            divergent_home_joins: self.chk.divergent_home_joins,
            compiled_body_checked: self.chk.compiled_body_checked,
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

/// O4a fix 3: the names any assignment rebinds anywhere in the
/// program — one AST walk before the fixpoint, so pass 1's sever
/// decisions already carry the whole program's rebind surface (the
/// fixpoint's forward-only walk cannot see a rebind after the
/// severing statement; this pre-pass is the cross-statement view).
/// Conservative by shape: a same-name shadow elsewhere only ever
/// keeps a sever, never drops one.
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
