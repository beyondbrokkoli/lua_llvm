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

#[derive(Debug, Clone)]
pub struct CompiledParam {
    pub name: String,
    pub reg: AnyReg,
    pub ty: Ty,
}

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
