mod bridges;
mod impl_guarded;

use impl_guarded::GuardedConsumer;

use crate::abi::LenPolicy;
use crate::ast::{BinOp, CtorKey, Expr, NodeId, Stmt, UnOp};
use crate::diag::Diagnostic;
use crate::ir::{
    AnyReg, BasicBlock, BlockId, Bool, DbgBind, Instr, Instruction, Int, IrProgram, NewFlags, Ptr,
    Reg, RegId, RegKind, SourceLoc, TableKey, Terminator, TypedReg, repr_of,
};
use crate::shape::{
    ArmFreeEntry, BuiltinVerb, DoExitFree, FfiMint, FfiVerb, InstanceId, Keep, KeyLane,
    LayoutVerdict, ReservePlan, ShapeFacts, TagSrc, Ty, pinned_scalar,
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
        Ty::Closure(_) => unreachable!("a closure never rides the boundary elem"),
        Ty::Pending | Ty::Conflict => unreachable!("flow state never rides the artifact path"),
    }
}

fn join_phi_ty(a: &Ty, b: &Ty) -> Ty {
    if a == b {
        return a.clone();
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
    args: Vec<(BlockId, AnyReg)>,
}

#[derive(Clone)]
struct Local {
    reg: AnyReg,
    cell: Option<Reg<Ptr>>,
    // Card 6 (model A, D5 ruled 12-08): whether this binding's boxed cell
    // OWNS the row it holds — true only for a captured binding whose value
    // is its own table construction and whose name no rebind ever touches.
    // An owning cell's runtime walk frees the row at cell death, so the
    // binding's own exit frees stay skipped; a non-owning cell is minted
    // contains_tables-clear and every release the walk plans for the
    // binding fires explicitly, unboxed through the cell's slot 0. Meaningful
    // only when `cell` is Some and the type is a table.
    cell_owns: bool,
    capture: Option<usize>,
    ty: Ty,
    layout: LayoutVerdict,
    // mirrors the walk's Binding.binding_gen: bumped on every same-scope
    // redeclaration of the name in this scope; captures resolve by
    // (name, depth, binding_gen)
    binding_gen: u64,
}

struct BreakCtx {
    exit_block: BlockId,
    phi_vars: Vec<String>,
    breaks: Vec<(BlockId, Vec<Local>)>,
    scope_base: usize,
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
    surface: &'a Surface,
    cur_loc: Option<SourceLoc>,
    ghost_keeps: BTreeMap<usize, Reg<Ptr>>,
    if_tag_regs: BTreeMap<NodeId, Reg<Bool>>,
    call_tag_regs: BTreeMap<NodeId, Reg<Bool>>,

    ctrl_depth: u32,
    return_ctxs: Vec<ReturnCtx>,
    break_ctxs: Vec<BreakCtx>,
    instance_chain: Vec<InstanceId>,
    event_cursor: BTreeMap<(InstanceId, NodeId), usize>,
    env_memos: Vec<EnvMemo>,
    env_regs: Vec<Reg<Ptr>>,
    reg_len_policies: BTreeMap<u32, LenPolicy>,
    binding_cells: BindingCells,
    fn_frames: Vec<(usize, usize)>,
    captured: BTreeSet<(usize, String)>,
    // Card 6 (model A): every name any rebind map records — a rebound
    // binding's cell never owns, whichever nature it starts with: the
    // rebind lanes (the unboxed displacement frees, the releases) plan
    // the row deaths instead, and the cell's own walk must not claim
    // anything a later store may borrow.
    rebound: BTreeSet<String>,
    // The borrower cells' register faces: cell -> (walk depth, name,
    // content ty). A borrower cell's content has no runtime walk (the
    // contains_tables flag is clear, Card 6's demotion); its freer is
    // the env-drain's read-back when the walk's own death free was
    // poison-suppressed (the facts' poisoned_cell_frees gate).
    cell_contents: BTreeMap<RegId, (usize, String, Ty)>,
    scope_cells: Vec<BTreeSet<RegId>>,
    // Card 42b: the inclusive-for latch. The numeric-for desugar latches
    // the bound as `for$limit` (lim + 1) and guards on it; the lexer
    // rejects `$`, so the name is unwritable by a program and the decl is
    // desugar-guaranteed. The map carries the latch add's two operands
    // (lim, lim+1) from the decl to the While arm's wrapped-path fork.
    // Every new for replaces the entry and only a guard naming the latch
    // reads one — no stale read is constructible.
    for_latches: BTreeMap<String, (RegId, RegId)>,
    // same-scope shadows archive the displaced Local under its
    // generation: a capture pinned at a closure's creation still reads
    // the binding it saw, even after a Lua-legal redeclaration
    // replaced the slot's live entry
    shadowed: BTreeMap<(usize, String, u64), Local>,
    cur_stmt: Option<NodeId>,
}

struct EnvMemo {
    stmt: NodeId,
    reg: Reg<Ptr>,
    stored: BTreeSet<String>,
    depths: BTreeMap<String, usize>,
}

mod collectors;
mod impl_core;
mod impl_env;
mod impl_expr;
mod impl_fact_reads;
mod impl_layout_ffi;
mod impl_program;
mod impl_stmt;
