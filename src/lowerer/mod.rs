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
    args: Vec<(BlockId, AnyReg, Ty)>,
    /// Card 3e Family C: the inline call whose join carries a tag phi
    /// (active when `shape.call_join_tags` names the call) — each
    /// inlined `return` plants its edge's `defer` bool here.
    call_tag: Option<NodeId>,
    tag_args: Vec<(BlockId, Reg<Bool>)>,
}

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
    decl_fn: Option<NodeId>,
    capture: Option<usize>,
    ty: Ty,
    layout: LayoutVerdict,
    binding_gen: u64,
    decl_depth: usize,
    scope_idx: usize,
    env_origin: Option<Reg<Ptr>>,
}

struct BreakCtx {
    exit_block: BlockId,
    phi_vars: Vec<String>,
    breaks: Vec<(BlockId, Vec<Local>)>,
    scope_base: usize,
}

#[derive(Clone)]
struct PendingDeath {
    reg: Reg<Ptr>,
    decl_fn: Option<NodeId>,
    walk_depth: usize,
    orphaned: bool,
    displaced_allocs: BTreeSet<AllocId>,
}

type CarriedDeath = ((usize, String, u64), RegId, bool, BTreeSet<AllocId>);

type InheritedDeath = ((usize, String, u64), bool, BTreeSet<AllocId>);

struct FnFrame {
    base: usize,
    walk_depth: usize,
    carrier_deaths: Vec<(String, Reg<Ptr>)>,
    return_deaths: Vec<CarriedDeath>,
    return_escape: bool,
    /// the hidden read-only caller-borrower pointer parameters this
    /// compiled fn's ABI appends (F7 Stage 2b-1): their registers ride
    /// every gated store's keep list
    hidden_keep_regs: Vec<Reg<Ptr>>,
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
    scope_shadowed: Vec<BTreeMap<(usize, String, u64), Local>>,
    move_srcs: BTreeMap<RegId, RegId>,
    exit_cover_stash: BTreeSet<String>,
    block_freed: BTreeMap<BlockId, BTreeSet<RegId>>,
    keep_deaths: BTreeMap<(usize, String, u64), PendingDeath>,
    detached_cell_frees: BTreeMap<RegId, DrainPlan>,
    pending_return_deaths: Vec<CarriedDeath>,
    join_names: Vec<BTreeSet<String>>,
    loop_carriers: Vec<BTreeMap<String, Reg<Ptr>>>,
    path_reclaimed: Vec<Vec<RegId>>,
    returned_carrier_folds: Vec<Reg<Ptr>>,
    joined_boxes: BTreeMap<RegId, (Reg<Ptr>, Option<String>)>,
    cur_stmt: Option<NodeId>,
    current_compiled_fn: Option<(NodeId, Reg<Ptr>)>,
    fat_fns: BTreeMap<RegId, RegId>,
    maybe_null_env_phis: BTreeSet<RegId>,
    r3_return_word: bool,
    //   Card 3b: the names already nulled by the pre-call seam (the
    //   call-arg ctor moves) within the current statement —
    //   `null_moves_of` skips them so the statement-end replay neither
    //   re-nulls redundantly nor clobbers a shadowing decl. Cleared at
    //   every `lower_stmt` entry.
    call_arg_nulled: BTreeSet<String>,
}

struct EnvMemo {
    stmt: NodeId,
    reg: Reg<Ptr>,
    stored: BTreeSet<String>,
    depths: BTreeMap<String, usize>,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct ScopedEnv {
    pub(super) reg: Reg<Ptr>,
    pub(super) drain_scope: usize,
}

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
