mod bridges;
mod impl_guarded;

use impl_guarded::GuardedConsumer;

use crate::abi::LenPolicy;
use crate::ast::{BinOp, CtorKey, Expr, NodeId, Stmt, UnOp};
use crate::diag::Diagnostic;
use crate::ir::{
    AnyReg, BasicBlock, BlockId, Bool, CompiledFn, CompiledParam, DbgBind, Instr, Instruction, Int,
    IrProgram, NewFlags, Ptr, Reg, RegId, RegKind, SourceLoc, TableKey, Terminator, TypedReg,
    repr_of,
};
use crate::shape::BindingKey;
use crate::shape::own::{AllocId, ArmTag, PointKey};
use crate::shape::own_facts::{CellClass, KeepShape, KeepVerdict, OwnFacts};
use crate::shape::{
    ArmFreeEntry, BuiltinVerb, DoExitFree, FfiMint, FfiVerb, InstanceId, Keep, KeyLane,
    LayoutVerdict, ReservePlan, ShapeFacts, TagSrc, Ty, join_ty, pinned_scalar,
};
use crate::surface::Surface;
use bridges::{
    NumPair, NumSingle, OrdPair, any_of, bool_of, int_of, num_pair, num_single, ord_pair,
    pooled_ptr_of, ptr_of, str_lane, string_repr,
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug)]
pub struct LowerError(pub Diagnostic);

pub fn boundary_elem_of(elem: Ty) -> crate::abi::AlmElem {
    match elem {
        Ty::Flt => crate::abi::AlmElem::Float,
        Ty::Bool => crate::abi::AlmElem::Boolean,
        Ty::Str => crate::abi::AlmElem::String,
        Ty::Any => crate::abi::AlmElem::Any,
        Ty::Int | Ty::Tbl(_) | Ty::Unknown(_) => crate::abi::AlmElem::Integer,
        Ty::Ffi | Ty::FfiLib | Ty::Async => crate::abi::AlmElem::Integer,
        Ty::Closure(_) | Ty::ClosureSet(_) => {
            unreachable!("a closure never rides the boundary elem")
        }
        Ty::Pending | Ty::Conflict => unreachable!("flow state never rides the artifact path"),
    }
}

fn join_phi_ty(a: &Ty, b: &Ty) -> Ty {
    if a == b {
        return a.clone();
    }
    // Card F6b Stage 2a (the W6 lift): divergent closure joins merge
    // into the set — the fat pair's fn word joins on the same edges.
    if matches!(a, Ty::Closure(_) | Ty::ClosureSet(_))
        && matches!(b, Ty::Closure(_) | Ty::ClosureSet(_))
    {
        return join_ty(a, b);
    }
    let heap = |t: &Ty| matches!(t, Ty::Tbl(_));
    if heap(a) { a.clone() } else { b.clone() }
}

enum ReturnKind {
    Boundary,
    Inline { ty: Ty },
}

struct ReturnCtx {
    kind: ReturnKind,
    exit: Option<BlockId>,
    /// Card F6b Stage 2a: each return edge carries its returned
    /// value's type — the divergent return fold mints the fat value's
    /// fn word per edge from it (the edge blocks are closed; the
    /// append renders before their terminators).
    args: Vec<(BlockId, AnyReg, Ty)>,
}

/// The update family's mode: the dbg bind re-stamp and the
/// keep-aware store's keep list (the empty default reclaims plain).
#[derive(Default)]
struct UpdateCtx {
    emit_dbg: bool,
    keeps: Vec<Reg<Ptr>>,
}

#[derive(Clone)]
struct Local {
    reg: AnyReg,
    cell: Option<Reg<Ptr>>,
    cell_owns: bool,
    /// Card P3g: the declaring function (None = the root chunk).
    decl_fn: Option<NodeId>,
    capture: Option<usize>,
    ty: Ty,
    layout: LayoutVerdict,
    binding_gen: u64,
    /// O2.5 (F1): the binding's DECLARING walk depth, stamped at
    /// declare time. The suppression lookups key the carrier at this
    /// depth — the own facts key a rebind (and every exit state) at
    /// the declaring binding's key (the walk's find-map), never at
    /// the current nesting, so a rebind or an exit free inside a
    /// nested scope must look up the same key the solve recorded.
    decl_depth: usize,
    /// Card P3b: the binding's DECLARING LOWERER scope index — the
    /// `self.scopes` slot the binding was inserted into, stamped at
    /// declare time. `decl_depth` and `scope_idx` are DIFFERENT
    /// coordinate systems (the walk's fn-relative depth vs the
    /// lowerer's absolute stack index): they coincide only inside an
    /// expansion rooted at the root scope. The pending keep-deaths key
    /// on `scope_idx` so the pop hooks' exact-depth match and the
    /// return-edge rematch scan (which reads absolute `frame.base`)
    /// live in ONE coordinate system; `decl_depth` rides the death for
    /// the walk-coordinate lookups (`self.captured`, the shape's own
    /// maps).
    scope_idx: usize,
    /// Card P3c: the binding is an ENV-MOUNTED CELL VIEW — the face
    /// `enter_env_ctx` declares for a captured boxed binding when a
    /// call expansion mounts its env — and this is the env register the
    /// face was read from (the view's PROVENANCE). The view's box lives
    /// in that env and outlives every individual call expansion, so a
    /// keep-death keyed through the view would free a row a later
    /// call's expansion still reads (the per-call UAF):
    /// `register_keep_death` defers the content row's death to the env
    /// teardown instead of the expansion's pop. The provenance also
    /// arbitrates view construction (`capture_owner_for_view`): a real
    /// binding may stand in for the view only when its cell is the very
    /// box the env holds (`binding_cells[cell]` lists the env among the
    /// holders) — a sibling frame's same-key local shares the walk's
    /// AST-nesting depth but not the box, and must never hijack the
    /// face (the measured `other(g)` cross-frame store).
    env_origin: Option<Reg<Ptr>>,
}

struct BreakCtx {
    exit_block: BlockId,
    phi_vars: Vec<String>,
    breaks: Vec<(BlockId, Vec<Local>)>,
    scope_base: usize,
}

/// One inlined call's frame: the body scopes' raw base, the body's
/// declaring walk depth, and the deaths the return edges rematched onto
/// the returned register (Fix #2a).
/// One pending keep-death (the `keep_deaths` map's value): the kept
/// row's register, the Card P2c orphan verdict (the borrower held ONLY
/// rows this store displaced), and those rows' allocs — the return-edge
/// dying-housing test (the origin must sit inside a dying housing's
/// cell tree on the edge that rematched the death) converts them
/// through `site_index()` there.
#[derive(Clone)]
struct PendingDeath {
    reg: Reg<Ptr>,
    /// Card P3g: the kept binding's DECLARING function — the escape
    /// guard's owner coordinate (a helper fn's Closure-typed return
    /// drops deaths whose decl_fn it captured, even across frames).
    decl_fn: Option<NodeId>,
    /// Card P3b: the declaring binding's WALK depth — the coordinate
    /// `self.captured` (and the shape's own maps) are keyed in. The
    /// death's KEY is the declaring scope index (`scope_idx`); the
    /// walk depth rides so the Closure-return escape filter matches
    /// the capture set without re-deriving it.
    walk_depth: usize,
    orphaned: bool,
    displaced_allocs: BTreeSet<AllocId>,
}

/// A keep-death riding the rematch chain: (original key, the riding
/// register, the Card P2c orphan verdict, the displaced allocs). The
/// same shape serves the frame's `return_deaths`, the pending
/// statement-end queue, and the edge's rematch hand-off.
type CarriedDeath = ((usize, String, u64), RegId, bool, BTreeSet<AllocId>);

/// One inherited keep-death at a re-key: (original key, the orphan
/// verdict, the displaced allocs).
type InheritedDeath = ((usize, String, u64), bool, BTreeSet<AllocId>);

struct FnFrame {
    base: usize,
    walk_depth: usize,
    /// Card F4: the expansion's loop-carried env deaths — (binding
    /// name, carrier register). An env folded onto a loop carrier
    /// inside an expansion leaves `env_regs` (the root drain would
    /// fire it on paths whose survivor named a different slot) and
    /// rides this list instead: every return edge frees the binding's
    /// PATH-LOCAL register (the dominating representative on that
    /// path), so each exit takes down exactly the env its path held.
    carrier_deaths: Vec<(String, Reg<Ptr>)>,
    /// Card P2c: each rematched death carries the edge's `orphaned`
    /// verdict — the returned row was kept at the return edge ONLY by
    /// the return's escape keep (no facts-known co-owner keep on any
    /// edge row), so its single free is safe to emit unconditionally
    /// after the caller's last read. A co-housed row (a surviving
    /// outer/param housing) renders a facts keep and stays on the
    /// conditional detached free. The displaced allocs ride through for
    /// the chained faces (`return h()`): the next return edge re-runs
    /// the dying-sweep test on them.
    return_deaths: Vec<CarriedDeath>,
    /// Card P2a: the frame returned a Closure-typed value — the
    /// captured carriers' rows escape with it, so the frame's DETACHED
    /// faces (the walk-planned entries the fn exit emits, and the
    /// return edge's own keep-lane rows) skip emission. The
    /// keep_deaths half of the same guard rides the Return arm.
    return_escape: bool,
}

struct FreeHandles {
    site_regs: BTreeMap<usize, (Reg<Ptr>, u32)>,
}

struct ActiveReserve {
    loop_id: NodeId,
    bound: Reg<Int>,
    offset: Option<Reg<Int>>,
}

type BindingCells = BTreeMap<RegId, Vec<Reg<Ptr>>>;

pub struct IrLowerer<'a> {
    pub blocks: Vec<BasicBlock>,
    pub diagnostics: Vec<Diagnostic>,
    current_block: BlockId,
    free_reg: RegId,
    scopes: Vec<BTreeMap<String, Local>>,
    reserves: Vec<ActiveReserve>,
    handles: FreeHandles,
    shape: &'a ShapeFacts,
    own_facts: &'a OwnFacts,
    surface: &'a Surface,
    cur_loc: Option<SourceLoc>,
    ghost_keeps: BTreeMap<usize, Reg<Ptr>>,
    // Card P3a-2: the row keeps a cell's teardown must spare — parked
    // here when `emit_frees` skips a box-owned carrier's free (the
    // box's teardown owns the content row's death), so the cell's own
    // free renders them as `table-free-except` keeps.
    cell_teardown_keeps: BindingCells,
    if_tag_regs: BTreeMap<NodeId, Reg<Bool>>,
    call_tag_regs: BTreeMap<NodeId, Reg<Bool>>,

    ctrl_depth: u32,
    return_ctxs: Vec<ReturnCtx>,
    break_ctxs: Vec<BreakCtx>,
    instance_chain: Vec<InstanceId>,
    event_cursor: BTreeMap<(InstanceId, NodeId), usize>,
    env_memos: Vec<EnvMemo>,
    env_regs: Vec<ScopedEnv>,
    reg_len_policies: BTreeMap<u32, LenPolicy>,
    binding_cells: BindingCells,
    fn_frames: Vec<FnFrame>,
    captured: BTreeSet<(Option<NodeId>, usize, String)>,
    cell_contents: BTreeMap<RegId, (Option<NodeId>, usize, String, Ty)>,
    scope_cells: Vec<BTreeSet<RegId>>,
    for_latches: BTreeMap<String, (RegId, RegId)>,
    /// Card P3c: the shadowed bindings, ONE map per lowerer scope —
    /// pushed and popped in lockstep with `self.scopes` (and
    /// `scope_cells`), saved and restored wherever `self.scopes` is.
    /// Card P3b parked shadowed bindings in ONE flat map keyed by the
    /// parking scope's absolute index while every lookup keyed the
    /// binding's WALK depth: the two coordinates coincide only inside
    /// an expansion rooted at the root scope, so a `do g() end` parked
    /// its view at index 2 and the keep's `(1, "r", gen)` lookup
    /// missed (the measured ICE). Keying each park at the binding's
    /// own `decl_depth` inside its own scope's map makes the lookup
    /// depth-correct at any nesting.
    scope_shadowed: Vec<BTreeMap<(usize, String, u64), Local>>,
    /// O3.5 Fix #3: the moves' provenance (target → source) — the
    /// assignment remap matches a kept row's death through the move the
    /// expression lowering minted.
    move_srcs: BTreeMap<RegId, RegId>,
    /// O3.5 Fix #1: the scope-pop death hook's coverage — the plain
    /// exit-free families `emit_scope_frees` just emitted; a pop whose
    /// closure emitted none takes an empty set and fires all.
    exit_cover_stash: BTreeSet<String>,
    /// Card F6a round 2 (the fresh-table return consumed without
    /// returning): per straight-line block, the table-header registers
    /// already freed in it. The solve plans a row's free in
    /// independent families (the return edge's keep lane, the do-exit
    /// sweep, the statement temps), and two families can plan the SAME
    /// row at two points of one block — the recursive caller that
    /// receives a compiled call's fresh table, reads it, and returns
    /// something else frees once at the return edge and again at the
    /// arm exit. Registers are never reused in this IR, so a register
    /// freed earlier in the SAME block is dead on every path through
    /// it: the later emission is a fatal double free, and skipping it
    /// is exact. Cross-block duplicates stay with the families (each
    /// block is its own path).
    block_freed: BTreeMap<BlockId, BTreeSet<RegId>>,
    /// O3b: the derived keeps' pending deaths — each `KeepShape::Name`
    /// keep spares a detached row whose only remaining free is its
    /// borrower's own death; the legacy exit planning is frozen before
    /// the solve runs, so the keep registers the death here and the
    /// scope-pop hooks emit `alm_tbl_free_detached` exactly where the
    /// carrier's register dies. Keyed by the binding's declaring scope
    /// (the walk depth the scope stack mirrors), name and generation;
    /// the value is the register that held the kept row at the store.
    /// O3.5: the `death_planned` name-skip retired — the exact
    /// per-exit-site coverage dedup (Fix #1) decides at each hook, so a
    /// shadowing name no longer silences a death that is owed.
    keep_deaths: BTreeMap<(usize, String, u64), PendingDeath>,
    /// Card P2d: the deferred borrower-box content frees — the env
    /// boxes whose slot-0 occupant is a kept row the escaped class
    /// would otherwise orphan (the env-mounted registration gate and
    /// the Closure-return escape guard both silence the death). The
    /// exit paths emit `alm_tbl_free_detached` over each box's CURRENT
    /// occupant in DESCENDING RegId order (an inner housed row no-ops
    /// while its detached housing is alive; the housing's free then
    /// takes it down) just before the housings and envs free — the
    /// runtime's detached contract makes the emission exact (a
    /// detached row frees exactly once, a still-housed row skips).
    /// Card P3e: each entry carries its drain plan — the lowerer scope
    /// index where the box's death must fire (lower = outer = later
    /// death) and whether the box's row may alias another deferred
    /// row (the escape-face deferrals; the drain's pointer-dedup
    /// cascade fires only when a dedup-capable entry is in the
    /// selected set, so the pre-P3e faces emit byte-identically).
    detached_cell_frees: BTreeMap<RegId, DrainPlan>,
    /// O3.5 Fix #2a: the rematched deaths awaiting their statement's
    /// end — (original key, result register, the edge's `orphaned`
    /// verdict, the displaced allocs — see `FnFrame::return_deaths`);
    /// the resolution drops the covered and emits the rest (a binding
    /// consumer re-keys first).
    pending_return_deaths: Vec<CarriedDeath>,
    /// Card F4: the pre-existing (outer) names the open `If` merges and
    /// `While` loops will phi-join — one set per open construct, pushed
    /// when the construct's `phi_order` is computed and popped when its
    /// join lowers. A closure rebind of one of these names displaces an
    /// env the join's register must carry, so the pre-overwrite reclaim
    /// fires (the straight-line rebinds stay on the root drain — zero
    /// drift on compiling code, which cannot reach here: the Tier-1
    /// guards refuse every closure rebind inside an arm/loop).
    join_names: Vec<BTreeSet<String>>,
    /// Card F4: the open `While` loops' loop-carried env carriers —
    /// one map per loop (name → header phi register). Every env a body
    /// rebind mints folds into its carrier at the assignment, so the
    /// invariant "one entry per loop-carried env, named by a register
    /// that dominates every trip" holds at the loop exit's collapse.
    loop_carriers: Vec<BTreeMap<String, Reg<Ptr>>>,
    /// Card F4 (audit 2): the open `If` merges' PATH-LOCAL reclaims —
    /// one slot per merge, pushed when the arms begin and consumed at
    /// the join. An arm's displaced env frees on ITS OWN path only
    /// (`emit_env_reclaim` with `take == false` keeps the entry alive
    /// for the sibling arm's reclaim); at the join the entries retire
    /// silently — every path already emitted its copy, and a surviving
    /// entry would double-free at the root on the displacing path.
    path_reclaimed: Vec<Vec<RegId>>,
    /// Card F4 (audit 2): the returned loop carriers' registers — a
    /// return edge whose value names a carrier binding re-registers
    /// the env onto the edge's path register; the result phi's fold
    /// consumes these unconditionally (single-edge bodies included —
    /// only F4's returned-carrier shapes ever carry entries here).
    returned_carrier_folds: Vec<Reg<Ptr>>,
    /// Card F4 (Option b): arm-minted borrower boxes whose env was
    /// phi-joined at a merge — the box's raw register does not dominate
    /// a post-join drain, so every drain-site read re-derives the box
    /// THROUGH the joined env register (`alm_tbl_get_skey(%phi_env,
    /// face)` — a fresh dominating load; the runtime's
    /// `null_table_reads_zero!` makes the untaken path read a null box,
    /// and the detached free of a null row is a verified no-op).
    /// Values: (joined env register, the env face key the box rides).
    joined_boxes: BTreeMap<RegId, (Reg<Ptr>, Option<String>)>,
    cur_stmt: Option<NodeId>,
    /// Card F6a (audit fix 4): the compiled fn whose body is currently
    /// lowering — `(fn node, the frame's \`ptr %env\` register)`. Same-SCC
    /// calls inside the body forward this register; \`None\` in the root
    /// stream.
    current_compiled_fn: Option<(NodeId, Reg<Ptr>)>,
    /// Card F6b Stage 1: the fat-closure companion side table — the
    /// env word's register id → the fn word's register id. A fat
    /// closure is the unboxed parallel SSA pair the oversight ruled:
    /// today's closure value register IS the env word, and the
    /// companion fn word names the callee (`@alm_fn_<id>`, materialized
    /// by `bridges::fn_ptr`). The pair BORROWS its env: the env word
    /// keeps its `ScopedEnv`/drain ownership, the fn word is a plain
    /// SSA value with no drop. DORMANT under the Stage-1 guards: the
    /// Stage-2 mint at the closure's creation is the sole writer, so
    /// every hook that reads the table (`carry_fat_fn`,
    /// `fat_join_companion`) is a no-op and the emitted IR is
    /// byte-identical. Keyed by SSA register only — no NodeId/PointId
    /// ordering participates (N1–N4) — and no fact ever leaves this
    /// table (nothing here is dumped).
    fat_fns: BTreeMap<RegId, RegId>,
    /// Card F6b Stage 2a polish (Fix B): the env-carrier phis whose
    /// inputs include a NULL env edge (a capture-free rebind's env
    /// word joined against a capturing home's env). A box held by
    /// such a phi cannot die through the phi's runtime lane walk —
    /// the path where the phi fed null would strand it — so the
    /// root exit's env drain excepts the phi's held root-declared
    /// boxes and their deaths ride the static unheld pass instead.
    /// Keyed by SSA register only (N1–N4); never dumped.
    maybe_null_env_phis: BTreeSet<RegId>,
    /// Card F6b Stage 2b (the R3 return ABI): set while a compiled
    /// body's `return <identifier>` lowers — a capture-free closure
    /// value read through the creation-env route carries the FN WORD
    /// (a `fn-ptr` bitcast, zero allocations) instead of minting an
    /// env box that would escape the isolated frame and strand. The
    /// flag is live only for the direct identifier value (a nested
    /// call's own argument reads keep their own routes).
    r3_return_word: bool,
}

struct EnvMemo {
    stmt: NodeId,
    reg: Reg<Ptr>,
    stored: BTreeSet<String>,
    depths: BTreeMap<String, usize>,
}

/// Card F2+F3: one minted env register with its DRAIN SCOPE — the
/// lowerer scope index at whose close (or whose diverting edges out
/// of the scope) the env's teardown fires, instead of only at the
/// root exit. The stamp is the minting scope (`mint_env`); escape
/// lifting (`lift_env_drain_scope`) LOWERS it when the env outlives
/// its minting scope (a returned closure, an outer-assigned one), so
/// every scope close frees exactly the envs whose lifetime ended
/// with the scope and spares the escaped ones for their lifted
/// drains.
#[derive(Clone, Copy, Debug)]
pub(super) struct ScopedEnv {
    pub(super) reg: Reg<Ptr>,
    pub(super) drain_scope: usize,
}

/// Card P3e: one deferred borrower-box content death's drain plan —
/// the lowerer scope index where it must drain (lower = outer = later
/// death: a box a still-live outer closure reads waits for the outer
/// scope's exit) and whether the box's row may alias another deferred
/// row. The aliasing hazard is the escape-face class itself (two
/// expansions of one closure mint two boxes over ONE row), so only
/// the escape-face deferrals raise the flag; the pre-P3e entries keep
/// the plain sequential emission byte-identically.
#[derive(Clone, Copy)]
struct DrainPlan {
    drain_scope: usize,
    dedup: bool,
}

mod collectors;
mod impl_compiled;
mod impl_core;
mod impl_env;
mod impl_expr;
mod impl_fact_reads;
mod impl_layout_ffi;
mod impl_program;
mod impl_stmt;
