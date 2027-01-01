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
    /// `param_row_read` ORs across the body's returns: the call marks
    /// `call_param_row_reads` when ANY return path hands back a
    /// param-row-read expression (Card 3e Family A) — storing the call
    /// result into a ctor/cell refuses even for mixed-return callees,
    /// while plain local bindings (`local r = g(a, c)`) stay unaffected:
    /// their join is the shape lane's `ArmSplit` business, never a
    /// checker-side store wall.
    Internal(Ty, bool),
}

struct Frame {
    types: BTreeMap<String, Ty>,
    keys: BTreeMap<String, BindingKey>,
    fns: BTreeMap<String, Option<NodeId>>,
    born: BTreeSet<String>,
    captures: BTreeSet<String>,
    /// Card 3e Family A: names bound to a param of an active expansion
    /// or to another param alias (`local u = t`).
    pub(super) param_aliases: BTreeSet<String>,
    /// Card 3e Family A: names bound to a param-row-read expression
    /// (`local x = t[0]`, a forwarded read call, …) — storing one of
    /// these (or a read rooted in one) into a cell refuses.
    pub(super) param_row_reads: BTreeSet<String>,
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
    capture_severed: BTreeSet<String>,
}

#[derive(Default, Clone)]
pub(super) struct ParamFate {
    pub table_param: bool,
    pub displace_keys: BTreeSet<Option<i64>>,
    pub may_displace_keys: BTreeSet<Option<i64>>,
    pub loop_nested: bool,
}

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
    pub compiled_calls: BTreeSet<NodeId>,
    pub compiled_scc: BTreeMap<NodeId, NodeId>,
    pub compiled_fns: BTreeSet<NodeId>,
    pub fn_parents: BTreeMap<NodeId, NodeId>,
    pub fn_displace_params: super::CallSiteDisplace,
    pub fn_may_displace_params: super::CallSiteDisplace,
    pub fn_transitive_displace_params: super::CallSiteDisplace,
    pub fn_transitive_may_displace_params: super::CallSiteDisplace,
    pub fn_loop_store_params: BTreeSet<(NodeId, String)>,
    pub call_site_borrows: super::CallSiteBorrows,
    pub transitive_call_site_borrows: super::CallSiteBorrows,
    pub call_site_borrow_census: super::CallSiteBorrowCensus,
    pub call_site_key_borrowers: super::CallSiteKeyBorrowers,
    /// the claimed keys backed by the shadowed-out binding registry —
    /// refusal-only (F7 P0 Finding 1): `w1_lift_candidate` refuses any
    /// hitting key present here, even when a live non-shadowed borrower
    /// also backs it
    pub call_site_shadowed_claims: super::CallSiteShadowedClaims,
    pub fn_key_stores: BTreeMap<(NodeId, String, Option<i64>), BTreeSet<NodeId>>,
    pub addr_taken: BTreeSet<NodeId>,
    pub root_returned: BTreeSet<String>,
    pub ret_origin: BTreeMap<NodeId, crate::shape::RetOrigin>,
    pub call_origins: BTreeMap<NodeId, crate::shape::RetOrigin>,
    /// Stage 2b-2b: the pure-passthrough summaries (fn -> the single
    /// grounded param's index), verified against
    /// `ret_origin == ParamRowAttached` and empty displace keys
    pub pure_passthrough: BTreeMap<NodeId, usize>,
    /// Stage 2b-2b: the pure attached param-row reads (fn -> param
    /// index -> read keys), verified the same way — the W1
    /// call-result-borrower lift's and the FrameBorrowProbe's summary
    pub ret_param_reads: BTreeMap<NodeId, ParamReads>,
    /// Stage 2b-2b: the walk's chain-resolved call-arg sites
    /// `(call id, arg position)` — the widened W1 non-identifier-arg
    /// face requires the marker AND the Checker's own re-verification
    pub passthrough_claim_sites: BTreeSet<(NodeId, usize)>,
}

pub(super) struct CheckFacts {
    pub local_types: BTreeMap<(NodeId, InstanceId, String), Ty>,
    pub fn_defs: BTreeMap<NodeId, FnDef>,
    pub call_fns: BTreeMap<NodeId, BTreeSet<NodeId>>,
    pub compiled_calls: BTreeSet<NodeId>,
    pub env_faces: BTreeMap<NodeId, BTreeMap<String, Ty>>,
    pub env_face_depths: BTreeMap<NodeId, BTreeMap<String, usize>>,
    pub env_face_gens: BTreeMap<NodeId, BTreeMap<String, u64>>,
    pub fn_capture_depths: BTreeMap<NodeId, BTreeMap<String, usize>>,
    pub fn_capture_gens: BTreeMap<NodeId, BTreeMap<String, u64>>,
    pub env_route_rebinds: BTreeMap<NodeId, NodeId>,
    pub closure_fields: BTreeMap<(usize, String), NodeId>,
    pub ffi_verbs: BTreeMap<NodeId, FfiVerb>,
    pub builtin_verbs: BTreeMap<NodeId, BuiltinVerb>,
    pub ffi_mints: BTreeMap<NodeId, FfiMint>,
    pub instances: BTreeMap<InstanceId, InstanceInfo>,
    pub boundary_elem: Option<Ty>,
    pub boundary_reads: BTreeSet<NodeId>,
    pub divergent_calls: BTreeMap<NodeId, Vec<NodeId>>,
    pub divergent_targets: BTreeSet<NodeId>,
    pub divergent_home_joins: BTreeMap<(NodeId, String), NodeId>,
    pub compiled_body_checked: BTreeSet<NodeId>,
    pub compiled_store_keeps: BTreeMap<NodeId, Vec<(usize, String)>>,
    /// the caller-borrower plan per lifted W1 call site: the live
    /// borrower bindings' walk-scope (depth, name) pairs recorded at
    /// borrow time (F7 Stage 2b-1)
    pub compiled_call_keeps: BTreeMap<NodeId, Vec<(usize, String)>>,
    /// per compiled fn: how many hidden read-only borrower-pointer
    /// parameters its ABI appends (0 = no lift — the pre-2b-1 ABI)
    pub fn_hidden_arity: BTreeMap<NodeId, usize>,
    /// the callee's own row stores that must carry the hidden caller
    /// pointers in their keep list, keyed by the store's NodeId
    pub hidden_keep_stores: BTreeSet<NodeId>,
    pub site_names: BTreeMap<usize, String>,
    pub eq_folds: BTreeMap<NodeId, bool>,
    pub diagnostics: Vec<Diagnostic>,
}

use super::RetReadKey;

pub(super) type BindingCoord = (Option<NodeId>, usize, String);

/// the read keys of a verified attached ret summary (Stage 2b-2b):
/// param index -> the key KINDS (`RetReadKey`) — the own lane emits
/// the exact `SlotLane` from them and the FrameBorrowProbe spells the
/// exact key
pub(super) type ParamReads = BTreeMap<usize, BTreeSet<RetReadKey>>;

/// a call site whose W1 wall was suppressed pending the fold's
/// component-wide verdict: the borrower backing, the hitting keys, and
/// the names the refusal needs if the fold disqualifies the callee
pub(super) struct W1LiftCandidate {
    pub callee: NodeId,
    pub borrower: (usize, String),
    pub keys: BTreeSet<i64>,
    pub name: String,
    pub param: String,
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
    divergent_calls: BTreeMap<NodeId, Vec<NodeId>>,
    divergent_targets: BTreeSet<NodeId>,
    divergent_home_joins: BTreeMap<(NodeId, String), NodeId>,
    divergent_flow_tys: BTreeMap<BindingCoord, Ty>,
    original_homes: BTreeMap<BindingCoord, NodeId>,
    cond_constructs: Vec<NodeId>,
    env_faces: BTreeMap<NodeId, BTreeMap<String, Ty>>,
    env_face_depths: BTreeMap<NodeId, BTreeMap<String, usize>>,
    env_face_gens: BTreeMap<NodeId, BTreeMap<String, u64>>,
    capture_tys: BTreeMap<NodeId, BTreeMap<String, Ty>>,
    env_route_rebinds: BTreeMap<NodeId, NodeId>,
    closure_fields: BTreeMap<(usize, String), NodeId>,
    expansion_envs: Vec<Option<BTreeMap<String, Ty>>>,
    env_overrides: Vec<BTreeMap<String, Ty>>,
    cond_depth: usize,
    body_checked: BTreeSet<NodeId>,
    fn_summaries: BTreeMap<NodeId, FnSummary>,
    call_result_locals: BTreeSet<(usize, String)>,
    /// Stage 2b-2b: the tracked passthrough locals — call results whose
    /// callee is a verified pure passthrough. The W1 fail-closed guard
    /// exempts them (their rows answer through the base's effective
    /// sites); a non-passthrough rebind retires the entry
    passthrough_locals: BTreeSet<(usize, String)>,
    call_result_origins: BTreeMap<(usize, String), crate::shape::RetOrigin>,
    frame_row_borrows: BTreeMap<(String, String), BTreeSet<(usize, String)>>,
    /// the borrowers a same-scope re-decl shadowed out while a closure
    /// still reads them (F7 P0, W7' face): `track_frame_borrow`'s decl
    /// path keeps their `frame_row_borrows` entries and records them
    /// here instead of retiring, so `compiled_call_result_store_plan`
    /// refuses the store instead of minting a keep plan onto the
    /// re-declared binding's register (the repr-law ICE)
    captured_shadowed_borrows: BTreeSet<(usize, String)>,
    compiled_store_keeps: BTreeMap<NodeId, Vec<(usize, String)>>,
    compiled_fn_aliases: BTreeSet<String>,
    /// the W1 wall suppressions awaiting the fold's component-wide
    /// verdict (F7 Stage 2b-1) — keyed by the call site
    w1_lift_candidates: BTreeMap<NodeId, W1LiftCandidate>,
    /// the fold's surviving lifts: the caller-borrower plans, the
    /// per-callee hidden arities, and the gated stores
    w1_call_keeps: BTreeMap<NodeId, Vec<(usize, String)>>,
    w1_hidden_arity: BTreeMap<NodeId, usize>,
    w1_hidden_keep_stores: BTreeSet<NodeId>,
    scc_faces_applied: BTreeSet<NodeId>,
    checking_compiled: Option<NodeId>,
    /// Card 3e Family A: call expressions whose every return path hands
    /// back a param-row-read (the auto lane reads the inlined body's
    /// `ReturnCtx` flag; the compiled lane reads `ret_origin` minus the
    /// pure passthroughs) — a ctor store or cell store of such a call
    /// refuses.
    call_param_row_reads: BTreeSet<NodeId>,
    cycle_call_tys: BTreeMap<NodeId, Vec<Ty>>,
    compiled_env_aliases: BTreeMap<NodeId, BTreeSet<String>>,
    cond_floors: Vec<usize>,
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
    /// the at-decl / at-assignment binding types the checker's own walk
    /// computes, recorded for the compiled-body borrow probe (F7 P0b):
    /// entries may carry `Ty::Unknown(lattice-id)` — the probe build
    /// resolves them through the lattice after `check_block`, so a bare
    /// decl's type arrives via the assignment's unification by
    /// construction, never by reconstruction. Gated to
    /// `checking_compiled && inline_stack.is_empty()` at both write
    /// sites: inlined callees never pollute a caller's map, and the
    /// once-guard keeps `(stmt, name)` keys collision-free.
    probe_decl_tys: BTreeMap<(NodeId, String), Ty>,
    boundary_elem: Option<Ty>,
    site_names: BTreeMap<usize, String>,
    eq_folds: BTreeMap<NodeId, bool>,
    diagnostics: Vec<Diagnostic>,
    stmt_position_call: bool,
}

/// The root chunk's returned names, collected before the walk so the
/// W7' plan predicate sees the whole root body's returns regardless of
/// statement order. Only identifiers in VALUE position of a `return`
/// expression are collected — an identifier under an index/field
/// dereference (`return q[0]`) is a read of the row, not the row
/// escaping. Does not descend into fn literals: a nested fn's returns
/// belong to that fn's own body check.
#[derive(Default)]
pub(crate) struct ReturnedCollector {
    pub(crate) returned: BTreeSet<String>,
    in_return: bool,
    mode_read: bool,
    copies: Vec<(String, String)>,
}

impl ReturnedCollector {
    /// The returned-name set closed over identifier copies: `local y =
    /// r` / `y = r` feeds a returned binding from a copied one, so a
    /// copy destination in the set pulls its source in (to the
    /// fixed point) — the alias cannot launder a borrowed row past
    /// the pre-pass.
    pub(crate) fn finish(self) -> BTreeSet<String> {
        let mut set = self.returned;
        loop {
            let mut changed = false;
            for (dst, src) in &self.copies {
                if set.contains(dst) && set.insert(src.clone()) {
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        set
    }
}

impl crate::visit::Visitor for ReturnedCollector {
    type Break = std::convert::Infallible;

    fn visit_return(
        &mut self,
        value: Option<&crate::ast::Expr>,
        _loc: crate::ast::Loc,
        _id: crate::ast::NodeId,
    ) -> Result<(), Self::Break> {
        let saved_in = self.in_return;
        let saved_read = self.mode_read;
        self.in_return = true;
        self.mode_read = false;
        if let Some(e) = value {
            crate::visit::walk_expr(self, e)?;
        }
        self.in_return = saved_in;
        self.mode_read = saved_read;
        Ok(())
    }

    fn visit_identifier(&mut self, name: &str, _id: crate::ast::NodeId) -> Result<(), Self::Break> {
        if self.in_return && !self.mode_read {
            self.returned.insert(name.to_string());
        }
        Ok(())
    }

    fn visit_index(
        &mut self,
        obj: &crate::ast::Expr,
        key: &crate::ast::Expr,
        _id: crate::ast::NodeId,
    ) -> Result<(), Self::Break> {
        let saved = self.mode_read;
        self.mode_read = true;
        crate::visit::walk_expr(self, obj)?;
        self.mode_read = saved;
        crate::visit::walk_expr(self, key)
    }

    fn visit_field(
        &mut self,
        obj: &crate::ast::Expr,
        _name: &str,
        _id: crate::ast::NodeId,
    ) -> Result<(), Self::Break> {
        let saved = self.mode_read;
        self.mode_read = true;
        let r = crate::visit::walk_expr(self, obj);
        self.mode_read = saved;
        r
    }

    fn visit_call(
        &mut self,
        callee: &crate::ast::Expr,
        args: &[crate::ast::Expr],
        _id: crate::ast::NodeId,
    ) -> Result<(), Self::Break> {
        let saved = self.mode_read;
        self.mode_read = true;
        crate::visit::walk_expr(self, callee)?;
        self.mode_read = saved;
        for a in args {
            crate::visit::walk_expr(self, a)?;
        }
        Ok(())
    }

    fn visit_function(
        &mut self,
        _params: &[String],
        _body: &[crate::ast::Stmt],
        _id: crate::ast::NodeId,
    ) -> Result<(), Self::Break> {
        Ok(())
    }

    fn visit_local_decl(
        &mut self,
        names: &[String],
        exprs: &[crate::ast::Expr],
        _loc: crate::ast::Loc,
        _id: crate::ast::NodeId,
    ) -> Result<(), Self::Break> {
        for (name, expr) in names.iter().zip(exprs.iter()) {
            if let crate::ast::Expr::Identifier { name: src, .. } = expr {
                self.copies.push((name.clone(), src.clone()));
            }
        }
        for e in exprs {
            crate::visit::walk_expr(self, e)?;
        }
        Ok(())
    }

    fn visit_assignment(
        &mut self,
        name: &str,
        expr: &crate::ast::Expr,
        _loc: crate::ast::Loc,
        _id: crate::ast::NodeId,
    ) -> Result<(), Self::Break> {
        if let crate::ast::Expr::Identifier { name: src, .. } = expr {
            self.copies.push((name.to_string(), src.clone()));
        }
        crate::visit::walk_expr(self, expr)
    }
}
