use super::instr::{DbgBind, Instruction, SourceLoc, Terminator};
use super::reg::{AnyReg, BlockId, Ptr, Reg};
use crate::abi::AlmElem;
use crate::ast::NodeId;
use crate::shape::Ty;

#[derive(Debug, Clone)]
pub struct BasicBlock {
    pub id: BlockId,
    pub instrs: Vec<Instruction>,
    pub locs: Vec<Option<SourceLoc>>,
    pub terminator: Option<Terminator>,
    pub term_loc: Option<SourceLoc>,
    pub dbg_values: Vec<DbgBind>,
}

impl BasicBlock {
    pub fn new(id: BlockId) -> Self {
        Self {
            id,
            instrs: Vec::new(),
            locs: Vec::new(),
            terminator: None,
            term_loc: None,
            dbg_values: Vec::new(),
        }
    }
}

/// Card F6a: one compiled parameter — the fn's declared name, the
/// parameter register the body reads, and its fixed monomorphic type
/// (the first call site's `signature`, per the checker's law).
#[derive(Debug, Clone)]
pub struct CompiledParam {
    pub name: String,
    pub reg: AnyReg,
    pub ty: Ty,
}

/// Card F6a: one user fn lowered as a standalone compiled body — the
/// `define internal <ret> @alm_fn_<id>(ptr %env, <typed params>)` the
/// backend emits. `env_reg` is always parameter 0 (the F6b hook stays
/// clean: a future `{fn_ptr, env_ptr}` pair names exactly these). The
/// blocks carry global dense ids shared with the root body's
/// numbering; their labels are fn-scoped (`fn<i>_b<n>`), spelled by
/// the render/backend label maps.
#[derive(Debug, Clone)]
pub struct CompiledFn {
    pub fn_node: NodeId,
    pub symbol: String,
    pub env_reg: Reg<Ptr>,
    pub params: Vec<CompiledParam>,
    pub ret: Ty,
    pub blocks: Vec<BasicBlock>,
}

#[derive(Debug, Clone)]
pub struct IrProgram {
    pub blocks: Vec<BasicBlock>,
    /// Card F6a: the compiled bodies, lowered after the root stream.
    /// Empty on every compile that marks no fns (the Stage-1 wall) —
    /// the root IR structures and dumps are byte-identical then.
    pub fns: Vec<CompiledFn>,
    pub boundary_elem: Option<AlmElem>,
    pub entry: EntryKind,
    pub source_file: std::path::PathBuf,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum EntryKind {
    #[default]
    Lib,
    Exe {
        args: bool,
    },
}
