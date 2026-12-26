use super::BindingKey;
use super::WalkState;
use super::omni;
use crate::shape::TableShape;
use crate::shape::facts::{BuiltinVerb, FfiMint, FfiVerb, FnDef, InstanceId, InstanceInfo};

use crate::ast::NodeId;
use crate::diag::Diagnostic;
use crate::shape::ty::Ty;
use crate::surface::DivMode;
use std::collections::{BTreeMap, BTreeSet};
pub(super) use type_helpers::type_name;

mod expand_call;
mod impl_closure_faces;
mod impl_core;
mod impl_expr;
mod impl_expr_helpers;
mod impl_fact_writers;
mod impl_ffi;
mod impl_scopes;
mod impl_stmt;
mod type_helpers;

fn snap_of(walk: &WalkState, severed: &BTreeMap<String, BTreeSet<usize>>) -> WalkSnap {
    let mut binds = BTreeMap::new();
    let mut scalars = BTreeMap::new();
    let mut fns = BTreeMap::new();
    for (name, bind) in &walk.scopes[0] {
        binds.insert(name.clone(), bind.shape.clone());
        if let Some(id) = bind.scalar_node {
            scalars.insert(name.clone(), id);
        }
        fns.insert(name.clone(), bind.fn_ptr);
    }
    WalkSnap {
        binds,
        scalars,
        fns,
        severed: severed
            .iter()
            .filter(|(name, _)| walk.scopes[0].contains_key(*name))
            .map(|(name, sites)| (name.clone(), sites.clone()))
            .collect(),
    }
}

#[derive(Clone)]
enum ReturnCtx {
    Boundary,
    Internal(Ty),
}

struct Frame {
    types: BTreeMap<String, Ty>,
    keys: BTreeMap<String, BindingKey>,
    fns: BTreeMap<String, Option<NodeId>>,
    born: BTreeSet<String>,
    captures: BTreeSet<String>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum ScalarElem {
    Int,
    Flt,
    Bool,
}

impl ScalarElem {
    fn ty(self) -> Ty {
        match self {
            ScalarElem::Int => Ty::Int,
            ScalarElem::Flt => Ty::Flt,
            ScalarElem::Bool => Ty::Bool,
        }
    }

    fn esize(self) -> i64 {
        match self {
            ScalarElem::Int | ScalarElem::Flt => 8,
            ScalarElem::Bool => 1,
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct CdefRow {
    pub elem: Option<ScalarElem>,
    pub capacity: Option<i64>,
}

#[derive(Clone)]
pub(super) struct WalkSnap {
    binds: BTreeMap<String, TableShape>,
    scalars: BTreeMap<String, usize>,
    fns: BTreeMap<String, Option<NodeId>>,
    severed: BTreeMap<String, BTreeSet<usize>>,
}

pub(super) struct CheckCtx {
    pub index_base: i64,
    pub div_mode: DivMode,
    pub adopt_lines: BTreeMap<String, usize>,
    pub sites: BTreeMap<NodeId, usize>,
    pub elems: Vec<Ty>,
    pub nil_reads: BTreeSet<NodeId>,
    pub probe_reads: BTreeSet<NodeId>,
    pub two_probe_eqs: BTreeSet<NodeId>,
    pub fn_def_sites: BTreeMap<NodeId, BTreeMap<String, Option<NodeId>>>,
    pub fn_captures: BTreeMap<NodeId, BTreeSet<String>>,
    pub fn_capture_depths: BTreeMap<NodeId, BTreeMap<String, usize>>,
    pub fn_capture_gens: BTreeMap<NodeId, BTreeMap<String, u64>>,
    pub fn_body_depths: BTreeMap<NodeId, usize>,
}

pub(super) struct CheckFacts {
    pub local_types: BTreeMap<(NodeId, InstanceId, String), Ty>,
    pub fn_defs: BTreeMap<NodeId, FnDef>,
    pub call_fns: BTreeMap<NodeId, BTreeSet<NodeId>>,
    pub env_faces: BTreeMap<NodeId, BTreeMap<String, Ty>>,
    pub env_face_depths: BTreeMap<NodeId, BTreeMap<String, usize>>,
    pub env_face_gens: BTreeMap<NodeId, BTreeMap<String, u64>>,
    pub fn_capture_depths: BTreeMap<NodeId, BTreeMap<String, usize>>,
    pub fn_capture_gens: BTreeMap<NodeId, BTreeMap<String, u64>>,
    /// Card F4 (W4): the straight-line fn-literal rebinds whose
    /// literal captures a block-local — the binding rides the ENV
    /// route (the lowerer eager-mints at the assignment and mounts the
    /// env face at every call through the name). Keyed by the
    /// assignment statement, valued by the fn literal's node.
    pub env_route_rebinds: BTreeMap<NodeId, NodeId>,
    pub closure_fields: BTreeMap<(usize, String), NodeId>,
    pub ffi_verbs: BTreeMap<NodeId, FfiVerb>,
    pub builtin_verbs: BTreeMap<NodeId, BuiltinVerb>,
    pub ffi_mints: BTreeMap<NodeId, FfiMint>,
    pub instances: BTreeMap<InstanceId, InstanceInfo>,
    pub boundary_elem: Option<Ty>,
    pub boundary_reads: BTreeSet<NodeId>,
    pub site_names: BTreeMap<usize, String>,
    pub eq_folds: BTreeMap<NodeId, bool>,
    pub diagnostics: Vec<Diagnostic>,
}

pub(super) struct Checker {
    frames: Vec<Frame>,
    root_fns: BTreeMap<String, Option<NodeId>>,
    top: BTreeMap<String, Ty>,
    cur_decls: BTreeSet<String>,
    snap: WalkSnap,
    decl_snap: WalkSnap,
    ctx: CheckCtx,
    return_ctxs: Vec<ReturnCtx>,
    inline_stack: Vec<NodeId>,
    expansion_frame_bases: Vec<usize>,
    expansion_params: Vec<Vec<String>>,
    instance_stack: Vec<InstanceId>,
    expansion_break_bases: Vec<usize>,
    seed_read: bool,
    boundary_reads: BTreeSet<NodeId>,
    len_deferrals: Vec<(Ty, Option<usize>)>,
    closure_elem_deferrals: Vec<(Ty, Option<usize>)>,
    cur_stmt: Option<NodeId>,
    cur_stmt_line: Option<usize>,
    loop_depth: usize,
    fn_defs: BTreeMap<NodeId, FnDef>,
    call_fns: BTreeMap<NodeId, BTreeSet<NodeId>>,
    env_faces: BTreeMap<NodeId, BTreeMap<String, Ty>>,
    env_face_depths: BTreeMap<NodeId, BTreeMap<String, usize>>,
    env_face_gens: BTreeMap<NodeId, BTreeMap<String, u64>>,
    capture_tys: BTreeMap<NodeId, BTreeMap<String, Ty>>,
    /// Card F4 (W4): the straight-line fn-literal rebinds whose
    /// literal captures a block-local — stamped at the rebind so the
    /// lowerer eager-mints and the calls mount the env face.
    env_route_rebinds: BTreeMap<NodeId, NodeId>,
    closure_fields: BTreeMap<(usize, String), NodeId>,
    expansion_envs: Vec<Option<BTreeMap<String, Ty>>>,
    env_overrides: Vec<BTreeMap<String, Ty>>,
    cond_depth: usize,
    /// Card F1: the frame index each open conditional arm/loop began
    /// at (pushed at `begin_scope`, popped at `end_scope`) — the
    /// Tier-1 escape guards read the innermost floor to refuse
    /// closures escaping their arm/loop until F4's null-phi teardown.
    cond_floors: Vec<usize>,
    /// Card F1: the frame index each inlined callee's body was checked
    /// under (pushed/popped around the expansion's `check_block`) — a
    /// floor at or above this base belongs to THIS callee's own arms,
    /// one below belongs to an outer caller's (whose closures the
    /// callee legitimately returns).
    fn_base_frames: Vec<usize>,
    ffi_verbs: BTreeMap<NodeId, FfiVerb>,
    builtin_verbs: BTreeMap<NodeId, BuiltinVerb>,
    ffi_mints: BTreeMap<NodeId, FfiMint>,
    cdef_registry: BTreeMap<String, CdefRow>,
    mint_caps: BTreeMap<BindingKey, i64>,
    binds: BTreeMap<String, BindingKey>,
    refs: BTreeMap<NodeId, BindingKey>,
    bind_keys_all: BTreeMap<(NodeId, String), BindingKey>,
    displaced: BTreeMap<BindingKey, Ty>,
    index_base: i64,
    instances: BTreeMap<InstanceId, InstanceInfo>,
    instance_next: u32,
    local_types: BTreeMap<(NodeId, InstanceId, String), Ty>,
    bare_sites: BTreeMap<(NodeId, InstanceId, String), usize>,
    boundary_elem: Option<Ty>,
    site_names: BTreeMap<usize, String>,
    eq_folds: BTreeMap<NodeId, bool>,
    diagnostics: Vec<Diagnostic>,
    stmt_position_call: bool,
}
