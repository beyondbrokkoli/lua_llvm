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

mod compiled_calls;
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

fn snap_of(
    walk: &WalkState,
    severed: &BTreeMap<String, BTreeSet<usize>>,
    capture_severed: &BTreeSet<String>,
) -> WalkSnap {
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
        capture_severed: capture_severed
            .iter()
            .filter(|name| walk.scopes[0].contains_key(*name))
            .cloned()
            .collect(),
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
    /// Card F6a hardening (compile-diff S3): the severed CAPTURED
    /// bindings (post-relaxation) — a compiled fn's capture of one
    /// rides the poison whose env-drain contract is per-creation.
    capture_severed: BTreeSet<String>,
}

/// Card F7 Stage 1: one parameter position's displacement fate — the
/// keys the fn's body (or its transitive compiled callees through
/// pass-through arguments) stores rows through. `None` = a dynamic
/// key, which overlaps every live borrower of the table
/// (`ghost_borrows_cell`'s None-key predicate answers the same law on
/// the claim side). Position-keyed, never name-keyed (the W1 lesson:
/// two targets' parameters may share a spelling while meaning
/// different positions). Checker-internal — minted from the walk's
/// displacement records inside the once-guard body check, consumed by
/// the call-site wall only; never serialized, never dumped (N1–N4).
#[derive(Default, Clone)]
pub(super) struct ParamFate {
    pub table_param: bool,
    pub displace_keys: BTreeSet<Option<i64>>,
    pub may_displace_keys: BTreeSet<Option<i64>>,
    pub loop_nested: bool,
}

/// Card F7 Stage 1: one compiled fn's interprocedural param-store
/// summary — the W1 wall's per-fn fact, replacing the name-keyed
/// `stored_params` set.
#[derive(Default, Clone)]
pub(super) struct FnSummary {
    pub params: Vec<ParamFate>,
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
    /// Card F6a Stage 2: the compiled marks, computed by the
    /// pre-expansion marking pass (never by a source annotation).
    pub compiled_calls: BTreeSet<NodeId>,
    pub compiled_scc: BTreeMap<NodeId, NodeId>,
    /// Card F6a Stage 2: every compiled-marked fn (the graph targets —
    /// the compiled mode's whole mark set). The S3 capture walls read
    /// it to count a binding's compiled capturers.
    pub compiled_fns: BTreeSet<NodeId>,
    /// Card F6b Stage 2b: each inner closure's parent fn literal (the
    /// marking collector's static map) — the capture walls' "this env
    /// will mint inside a compiled frame" detector.
    pub fn_parents: BTreeMap<NodeId, NodeId>,
    /// Card F7 Stage 1: the walk's displacement facts and the Stage-1
    /// transitive enrichment, cloned fixpoint-final (the interleave
    /// replays the last pass's values exactly). The `FnSummary` mint
    /// and the narrowed W1 wall's per-site claims read them.
    /// Checker-internal — never serialized, never dumped (N1–N4).
    pub fn_displace_params: super::CallSiteDisplace,
    pub fn_may_displace_params: super::CallSiteDisplace,
    pub fn_transitive_displace_params: super::CallSiteDisplace,
    pub fn_transitive_may_displace_params: super::CallSiteDisplace,
    pub fn_loop_store_params: BTreeSet<(NodeId, String)>,
    pub call_site_borrows: super::CallSiteBorrows,
    pub transitive_call_site_borrows: super::CallSiteBorrows,
    /// Card F7 Stage 1: the site borrower census (the unresolved-callee
    /// sites' arg bindings' claimed keys + the dynamic-borrower
    /// wildcard) — both W1 walls' claim source where the per-callee
    /// claims cannot key the site. Dump-excluded.
    pub call_site_borrow_census: super::CallSiteBorrowCensus,
}

pub(super) struct CheckFacts {
    pub local_types: BTreeMap<(NodeId, InstanceId, String), Ty>,
    pub fn_defs: BTreeMap<NodeId, FnDef>,
    pub call_fns: BTreeMap<NodeId, BTreeSet<NodeId>>,
    /// Card F6b Stage 2b (the R3 lift): the compiled-call route's site
    /// set — the MARKS' set plus every route upgrade the checker made
    /// (the call-through sites routed compiled). The lowerer's route
    /// reads it, so the two routes agree. Dump-excluded.
    pub compiled_calls: BTreeSet<NodeId>,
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
    /// Card F6b Stage 2a: the divergent-dispatch witness and the
    /// fn-home flow's join witness (see ShapeFacts). Dump-excluded.
    pub divergent_calls: BTreeMap<NodeId, Vec<NodeId>>,
    pub divergent_targets: BTreeSet<NodeId>,
    pub divergent_home_joins: BTreeMap<(NodeId, String), NodeId>,
    /// Card F6b Stage 2a: every fn whose body the compiled route
    /// CHECKED (the once-guard set) — `lower_compiled_fn`'s guard reads
    /// it so an un-checked body can never lower with an unresolved
    /// `ensure_fn_ret` ret. Dump-excluded.
    pub compiled_body_checked: BTreeSet<NodeId>,
    pub site_names: BTreeMap<usize, String>,
    pub eq_folds: BTreeMap<NodeId, bool>,
    pub diagnostics: Vec<Diagnostic>,
}

/// Card F6b Stage 2a polish (Fix C): the binding coordinate the
/// checker-internal fn-home flow maps key on — `(owner, frame slot,
/// name)`. The owner is the fn whose body is being checked (the
/// compiled check's fn when one is checked, else the innermost inline
/// expansion; None for the root stream), so sibling and nested
/// functions' own `local f` never share an entry. The frame slot is
/// the binding's absolute frame index, with the ROOT sentinel
/// (`usize::MAX`) for the frame-less root-stream bindings a `top`
/// row carries; the decl path addresses the frame the new binding
/// lands in, the read path the innermost frame holding the name —
/// the two coincide for every binding a read can reach. Entries
/// persist across the interleave's per-statement snapshots (the
/// checker-level discipline), and every fresh declaration clears its
/// own coordinate, so a reused slot self-heals. Checker-internal:
/// never serialized, never dumped (N1–N4).
pub(super) type BindingCoord = (Option<NodeId>, usize, String);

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
    /// Card F6b Stage 2a: the divergent-dispatch witness (see
    /// ShapeFacts::divergent_calls) and the fn-home flow's join witness.
    divergent_calls: BTreeMap<NodeId, Vec<NodeId>>,
    divergent_targets: BTreeSet<NodeId>,
    divergent_home_joins: BTreeMap<(NodeId, String), NodeId>,
    /// Card F6b Stage 2a: the DIVERGENT FLOW override — a name whose
    /// arm/loop rebind joined into a target set reads its flow type
    /// HERE, ahead of the frames (the interleave's per-statement
    /// snapshots restore the frame/top state, so the join's write must
    /// ride a map that persists across passes — the same discipline
    /// `env_route_rebinds` follows). Installed by the rebind lift;
    /// cleared by a fresh `declare_var` of the name and updated by a
    /// straight-line rebind (whose value then replaces the flow).
    /// Keyed by the binding COORDINATE (Card F6b Stage 2a polish, Fix
    /// C — see `BindingCoord`). Dump-excluded.
    divergent_flow_tys: BTreeMap<BindingCoord, Ty>,
    /// Card F6b Stage 2a: each name's FIRST fn home (the decl-time
    /// binding) — the fn-home flow's pre-construct fn. The walk
    /// pre-registers an arm's rebind home before the checker's
    /// assignment runs, so the CURRENT home cannot witness the
    /// pre-construct fn; the first binding is immutable and
    /// pass-stable. Keyed by the binding COORDINATE (Fix C — a
    /// shadowed `local f` or a sibling/nested fn's own `f` never
    /// shares an entry). Checker-internal (the lowerer reads the
    /// `divergent_home_joins` witness instead). Dump-excluded.
    original_homes: BTreeMap<BindingCoord, NodeId>,
    /// The open conditional/loop constructs' stmt ids (the If and While
    /// walks push/pop) — the fn-home flow's join witness keys the
    /// innermost construct.
    cond_constructs: Vec<NodeId>,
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
    /// Card F6a Stage 2: the compiled-call route — the once-guard so a
    /// compiled fn's body type-checks exactly once (zero instances),
    /// the SCC union-face stamp memo, the fn whose body is being
    /// compiled-checked (the Ruling-6 return guard reads it), and the
    /// per-SCC intra-cycle types the finish-time table-cycle check
    /// resolves.
    body_checked: BTreeSet<NodeId>,
    /// Card F7 Stage 1: per compiled fn, the position-keyed param-store
    /// summary the call-site wall (W1) reads at every dispatch —
    /// checker-internal, dump-excluded (N1–N4).
    fn_summaries: BTreeMap<NodeId, FnSummary>,
    /// Card F6a hardening (compile-diff S3): the root-stream tracker —
    /// locals bound to a compiled-marked call's table return, and the
    /// (base, key) slots a same-frame local row-borrowed off one. The
    /// store wall reads it under `--compile=compiled` only.
    call_result_locals: BTreeSet<String>,
    frame_row_borrows: BTreeMap<(String, String), BTreeSet<String>>,
    /// Card F6a hardening (compile-diff S3): fn-value aliases of
    /// compiled-marked fns — their calls dispatch compiled too.
    compiled_fn_aliases: BTreeSet<String>,
    scc_faces_applied: BTreeSet<NodeId>,
    checking_compiled: Option<NodeId>,
    cycle_call_tys: BTreeMap<NodeId, Vec<Ty>>,
    /// Card F6a round 2 (Ruling 6): per compiled fn, the body locals
    /// whose value IS an env-borrowed table — an env capture's table,
    /// directly or through a chain of such locals. `return alias`
    /// must refuse exactly like `return cap_tbl`: the alias shares
    /// the callee's env housing across the frame boundary. Keyed by
    /// the fn node; the verdict is name-scoped (a redeclaration or a
    /// fresh assignment replaces it).
    compiled_env_aliases: BTreeMap<NodeId, BTreeSet<String>>,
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
