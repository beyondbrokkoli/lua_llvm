use super::instr::{DbgBind, Instruction, SourceLoc, Terminator};
use super::reg::BlockId;
use crate::abi::AlmElem;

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
pub struct IrProgram {
    pub blocks: Vec<BasicBlock>,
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
