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
    // Card 59: the binding each entry denotes — the walk's recorded
    // key, stamped at every installation (decls, expansion params,
    // capture inserts). A same-scope shadow replaces the entry and
    // the type with it; the key is what tells the capture stamps that
    // the binding they pinned is no longer the one this frame holds.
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
    // Card 13d: the proven-absent read nodes, evaluated at the
    // fixpoint's end and threaded here so every type decision sees the
    // absent read on the first try (the phase-order law)
    pub nil_reads: BTreeSet<NodeId>,
    // Tier 3b-i: the probe set beside nil_reads — the eq probe's
    // bracket reads. The nil-literal law's one opened position keys on
    // the union: a nil operand beside a read in nil_reads folds (13d
    // extended), one beside a read in probe_reads lowers the presence
    // call. Both sets record only under the gate (--nil=minimal, the
    // default — D1's flip); under --nil=zero they are empty, so the
    // law's refusal holds there by construction — without a second
    // gate flag.
    pub probe_reads: BTreeSet<NodeId>,
    // Tier 3b: the two-probe eq set beside the probe set — the eq/ne
    // comparisons whose BOTH operands are bracket reads (Card 21). The
    // mixed shape's acceptance keys on it: exactly one operand proven
    // absent makes the comparison a nil-probe comparison (the absent
    // side IS the nil value, 13d's law), so every elem face compares
    // against nil — the probe's own law — and the cross-type law does
    // not apply. Empty on the default surface (the recorder is
    // flag-gated), so nothing changes there by construction.
    pub two_probe_eqs: BTreeSet<NodeId>,
    pub fn_def_sites: BTreeMap<NodeId, BTreeMap<String, Option<NodeId>>>,
    pub fn_captures: BTreeMap<NodeId, BTreeSet<String>>,
    pub fn_capture_depths: BTreeMap<NodeId, BTreeMap<String, usize>>,
    pub fn_capture_gens: BTreeMap<NodeId, BTreeMap<String, u64>>,
    // Card 59: each fn body scope's walk depth — the param
    // bindings' key depth (Card 47: the body scope, gen 0). The
    // expansion's param declarations stamp it so a shadow's
    // displacement archives the param under its recorded key.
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
    pub closure_fields: BTreeMap<(usize, String), NodeId>,
    pub ffi_verbs: BTreeMap<NodeId, FfiVerb>,
    pub builtin_verbs: BTreeMap<NodeId, BuiltinVerb>,
    pub ffi_mints: BTreeMap<NodeId, FfiMint>,
    pub instances: BTreeMap<InstanceId, InstanceInfo>,
    pub boundary_elem: Option<Ty>,
    pub site_names: BTreeMap<usize, String>,
    // Card 13d: the eq folds the checker ruled (see ShapeFacts::eq_folds)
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
    len_deferrals: Vec<(Ty, Option<usize>)>,
    cur_stmt: Option<NodeId>,
    cur_stmt_line: Option<usize>,
    loop_depth: usize,
    fn_defs: BTreeMap<NodeId, FnDef>,
    call_fns: BTreeMap<NodeId, BTreeSet<NodeId>>,
    env_faces: BTreeMap<NodeId, BTreeMap<String, Ty>>,
    env_face_depths: BTreeMap<NodeId, BTreeMap<String, usize>>,
    env_face_gens: BTreeMap<NodeId, BTreeMap<String, u64>>,
    // the capture types a closure's binding had at its creation,
    // stamped at bind_function — the one moment that is definition
    // time for every creation shape (create_closure's faces cover
    // closures in expression position; bind_function covers the
    // `local f = function() … end` and `f = function() … end`
    // bindings, whose bodies are checked only at call expansion).
    // A same-scope shadow after creation cannot rewrite them.
    capture_tys: BTreeMap<NodeId, BTreeMap<String, Ty>>,
    closure_fields: BTreeMap<(usize, String), NodeId>,
    expansion_envs: Vec<Option<BTreeMap<String, Ty>>>,
    env_overrides: Vec<BTreeMap<String, Ty>>,
    cond_depth: usize,
    ffi_verbs: BTreeMap<NodeId, FfiVerb>,
    builtin_verbs: BTreeMap<NodeId, BuiltinVerb>,
    ffi_mints: BTreeMap<NodeId, FfiMint>,
    cdef_registry: BTreeMap<String, CdefRow>,
    // Card 48: keyed by the mint's BINDING key — the walk's recorded
    // resolution of the decl that bound the ffi.new. A same-named
    // binding in another scope is a different key and never answers
    // for the mint's capacity (the by-name lookup this replaced
    // measured an outer scope's plain table against a mint its
    // binding never held — the mint_caps_shadow false refusal). The
    // caps of dead bindings stay in the map, unreferenced: keys are
    // unique per binding, so a stale entry is unreachable, not
    // misapplied.
    mint_caps: BTreeMap<BindingKey, i64>,
    // Card 48: the current top-level statement's recorded binding
    // resolutions (set by the analyzer's interleave before
    // check_stmt; the maps cover the whole subtree, so the
    // recursive check_block faces resolve nested statements too).
    binds: BTreeMap<String, BindingKey>,
    refs: BTreeMap<NodeId, BindingKey>,
    // Card 59: the walk's accumulated (decl/assign stmt id, name) →
    // key records, merged per statement — every resolution the walk
    // ever recorded, so an EXPANSION's re-check of an earlier
    // statement's body (whose per-statement view is not current)
    // still reads the recorded key of the decl it re-checks. The
    // per-statement `binds` above stays the mint_caps view.
    bind_keys_all: BTreeMap<(NodeId, String), BindingKey>,
    // Card 59: the type a binding had when a same-scope shadow
    // displaced it, keyed by the displaced binding's recorded key.
    // The capture stamps answer from here when the live scope's
    // name entry denotes a different binding than the walk pinned —
    // the shadow between an enclosing closure's creation and its
    // call that hijacked the nested view (Card 11's residual). An
    // entry is written only by a displacement, so an empty archive
    // is today's resolution exactly.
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
