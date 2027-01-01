use super::core::LayoutVerdict;
use crate::ast::{Expr, NodeId, Stmt};
use crate::diag::Diagnostic;
use crate::shape::Ty;
use crate::shape::analyzer::BindingKey;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, PartialEq, Debug)]
pub enum Keep {
    Name(String),
    Ghost(usize),
}

#[derive(Clone, Debug)]
pub struct DoExitFree {
    pub site: usize,
    pub carrier: String,
    pub keeps: Vec<Keep>,
    pub detached: bool,
    pub keep_lane: bool,
    pub key: Option<BindingKey>,
    pub by_site: bool,
}

impl DoExitFree {
    pub fn plain(site: usize, carrier: String, keeps: Vec<Keep>) -> Self {
        Self {
            site,
            carrier,
            keeps,
            detached: false,
            keep_lane: false,
            key: None,
            by_site: false,
        }
    }

    pub fn release(site: usize, carrier: String) -> Self {
        Self {
            site,
            carrier,
            keeps: Vec::new(),
            detached: true,
            keep_lane: false,
            key: None,
            by_site: false,
        }
    }

    pub fn release_with_keeps(site: usize, carrier: String, keeps: Vec<Keep>) -> Self {
        Self {
            site,
            carrier,
            keeps,
            detached: true,
            keep_lane: false,
            key: None,
            by_site: false,
        }
    }
}

#[derive(Clone, Debug)]
pub struct TempFree {
    pub site: usize,
    pub keeps: Vec<Keep>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TagSrc {
    If(NodeId),
    Call(NodeId),
}

#[derive(Clone)]
pub struct ArmFreeEntry {
    pub carrier: String,
    pub tag: TagSrc,
    pub nothing_on: bool,
    pub keeps: Vec<Keep>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum KeyShape {
    Guard,
    GuardOffset(i64),
}

#[derive(Debug, Clone, Copy)]
pub struct FillProof {
    pub prefix_run: bool,
}

#[derive(Clone, Debug)]
pub struct FastStoreElig {
    pub loop_id: NodeId,
    pub base: BindingKey,
    pub key: KeyShape,
    pub row_reserve: bool,
}

#[derive(Clone, Debug)]
pub struct SealPlan {
    pub k: i64,
    pub step: i64,
}

#[derive(Clone, Debug)]
pub struct PlanBase {
    pub key: BindingKey,
    pub sites: BTreeSet<usize>,
}

impl PlanBase {
    pub fn name(&self) -> &str {
        &self.key.name
    }
}

#[derive(Clone, Debug)]
pub struct ReservePlan {
    pub pre_header: Vec<PlanBase>,
    pub pre_satisfied: BTreeSet<BindingKey>,
    pub nested: Vec<BindingKey>,
    pub guard_key: BindingKey,
    pub ctor_reserves: BTreeSet<NodeId>,
    pub key_offset: Option<i64>,
}

#[derive(Clone)]
pub struct FnDef {
    pub params: Vec<String>,
    pub body: Vec<Stmt>,
    pub ret: Ty,
    pub signature: Option<Vec<Ty>>,
}

impl FnDef {
    pub fn body(&self) -> &[Stmt] {
        &self.body
    }
}

#[derive(Clone, Debug)]
pub struct FfiMint {
    pub name: String,
    pub elem: Ty,
    pub capacity: i64,
}

#[derive(Clone)]
pub enum FfiVerb {
    Load,
    ArgKind,
    Cdef,
    New { name: String },
    Sizeof { bytes: i64 },
    AsyncCreate,
    AsyncResume,
    AsyncYield,
    AsyncStatus,
    AsyncClose,
    Drive { base: String, sym: String },
}

#[derive(Clone)]
pub enum BuiltinVerb {
    Assert,
    Error,
    ToNumber,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum KeyLane {
    Int,
    Str,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum NilKey {
    Int(i64),
    Str(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InstanceId(u32);

impl InstanceId {
    pub const ROOT: InstanceId = InstanceId(0);

    pub const fn raw(self) -> u32 {
        self.0
    }

    pub(crate) fn mint_next(counter: &mut u32) -> InstanceId {
        *counter = counter.checked_add(1).expect("InstanceId overflow");
        InstanceId(*counter)
    }
}

#[derive(Clone, Debug)]
pub struct InstanceInfo {
    pub call: Option<NodeId>,
    pub fn_node: Option<NodeId>,
    pub params: Vec<String>,
    pub body: Vec<Stmt>,
    pub frame_base: usize,
    pub break_base: usize,
    pub env_face: Option<BTreeMap<String, Ty>>,
    pub ret: Option<Ty>,
    pub children: BTreeMap<NodeId, BTreeSet<InstanceId>>,
    pub direct_parent: Option<(InstanceId, NodeId)>,
    pub creation_envs: BTreeMap<NodeId, NodeId>,
    pub closure_calls: BTreeSet<NodeId>,
    pub index_key_lanes: BTreeMap<NodeId, KeyLane>,
    pub access_elems: BTreeMap<NodeId, Ty>,
}

/// the return-origin classification (Stage 2b-2a). The join over all
/// return paths of a fn, closed over forwarding calls:
/// - `FreshOwned`: every returned table is freshly allocated (or a
///   `FreshOwned` call result) — the caller plain-frees it.
/// - `LocalHousingTransfer`: every returned table is a row of a
///   callee-local housing whose housing dies at the callee exit while
///   sparing the row — the row is a transferred orphan; the caller
///   plain-frees it. Conservatively treated as possibly-detached for
///   container re-insertion.
/// - `ParamRowAttached`: every returned table is a still-attached row
///   (or the table itself) of a parameter — the caller's argument
///   lifecycle owns it; the caller mints NO ownership death.
/// - `ParamRowDisplaced`: some returned path is an alias of a param
///   row whose slot the body displaces (the swap idiom) — the row is
///   detached by the keep-planned store; the caller frees it with
///   `alm_tbl_free_detached` (a no-op when the classification was
///   conservative and the row is still attached).
/// - `Mixed`: the return paths disagree (fresh/housing vs param,
///   attached vs displaced) or the origin is unknown — the compiled
///   call refuses.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum RetOrigin {
    FreshOwned,
    LocalHousingTransfer,
    ParamRowAttached,
    ParamRowDisplaced,
    #[default]
    Mixed,
}

impl RetOrigin {
    /// the monotone join: a fn's summary is the least upper bound of
    /// its return paths. `FreshOwned` and `LocalHousingTransfer` join
    /// to `LocalHousingTransfer` (the same plain-free death contract,
    /// the stricter container guard); any join across the
    /// plain-free/detached/no-death boundary is `Mixed`.
    pub fn join(self, other: RetOrigin) -> RetOrigin {
        use RetOrigin::*;
        if self == other {
            return self;
        }
        match (self, other) {
            (FreshOwned, LocalHousingTransfer) | (LocalHousingTransfer, FreshOwned) => {
                LocalHousingTransfer
            }
            _ => Mixed,
        }
    }

    /// does a returned value of this origin possibly carry
    /// `detached == 1` into the caller (the D5 container guard)?
    pub fn may_detach(self) -> bool {
        matches!(
            self,
            RetOrigin::LocalHousingTransfer | RetOrigin::ParamRowDisplaced
        )
    }
}

#[derive(Clone)]
pub struct ShapeFacts {
    pub sites: BTreeMap<NodeId, usize>,
    pub elems: Vec<Ty>,
    pub layouts: Vec<LayoutVerdict>,
    pub free_sites: BTreeSet<NodeId>,
    pub free_keeps: BTreeMap<NodeId, Vec<Keep>>,
    pub do_exit_frees: BTreeMap<(NodeId, u8), Vec<DoExitFree>>,
    pub root_exit_frees: Vec<DoExitFree>,
    pub stmt_temp_frees: BTreeMap<NodeId, Vec<TempFree>>,
    pub cond_temp_frees: BTreeMap<NodeId, Vec<usize>>,
    pub arm_temp_frees: BTreeMap<NodeId, Vec<usize>>,
    pub exit_edge_frees: BTreeMap<NodeId, Vec<DoExitFree>>,
    pub rebind_frees: BTreeMap<NodeId, BTreeMap<String, Vec<Keep>>>,
    pub self_rebind_frees: BTreeMap<NodeId, BTreeSet<String>>,
    pub join_tags: BTreeMap<NodeId, bool>,
    /// Card 3e Family C: per-call-site join tags — each return
    /// statement of the callee mapped to its `defer` bool.
    pub call_join_tags: BTreeMap<NodeId, BTreeMap<NodeId, bool>>,
    pub store_ghost_keeps: BTreeMap<NodeId, Vec<usize>>,
    pub ctor_ghost_keeps: BTreeMap<NodeId, Vec<(usize, usize)>>,
    pub release_sites: BTreeSet<NodeId>,
    pub release_keeps: BTreeMap<NodeId, Vec<Keep>>,
    pub rebind_releases: BTreeMap<NodeId, BTreeSet<String>>,
    pub rebind_release_keeps: BTreeMap<(NodeId, String), Vec<Keep>>,
    pub poisoned_cell_frees: BTreeSet<(Option<NodeId>, usize, String)>,
    pub arm_free_sites: BTreeMap<NodeId, Vec<ArmFreeEntry>>,
    pub arm_do_exit_frees: BTreeMap<(NodeId, u8), Vec<ArmFreeEntry>>,
    pub arm_root_exit_frees: Vec<ArmFreeEntry>,
    /// Card 3e Family C: `ArmSplit` frees on `Stmt::Return` edges.
    pub arm_exit_edge_frees: BTreeMap<NodeId, Vec<ArmFreeEntry>>,
    pub move_poisons: BTreeMap<NodeId, BTreeSet<String>>,
    //   Card 3b: the call-arg ctor moves, keyed on the `Expr::Call`'s
    //   NodeId — the lowerer nulls these names right after the call's
    //   arguments are lowered and before the (inlined) callee body runs,
    //   so the parked local's register reads null inside the callee
    //   (the q10 pre-call seam).
    pub call_arg_move_poisons: BTreeMap<NodeId, BTreeSet<String>>,
    //   eq_folds — (i) + (ii): its own KEYING NOTE below.
    pub fast_stores: BTreeMap<NodeId, FastStoreElig>,
    pub reserve_plans: BTreeMap<NodeId, ReservePlan>,
    pub seal_plans: BTreeMap<NodeId, BTreeMap<BindingKey, SealPlan>>,
    pub border_seals: BTreeMap<NodeId, BTreeMap<BindingKey, i64>>,
    pub for_control_reads: BTreeSet<NodeId>,
    pub seal_withheld: BTreeSet<NodeId>,
    pub fill_proofs: BTreeMap<usize, FillProof>,
    pub site_names: BTreeMap<usize, String>,
    pub stored_ctor_parents: BTreeSet<usize>,
    pub substitutions: BTreeMap<usize, Ty>,
    pub row_reads: BTreeMap<usize, (String, usize)>,
    pub cell_children: BTreeMap<usize, BTreeSet<usize>>,
    pub fn_scope_keys: BTreeMap<NodeId, (NodeId, u8)>,
    pub fn_touched: BTreeMap<NodeId, BTreeSet<String>>,
    pub origins: BTreeMap<NodeId, NodeId>,
    pub fn_capture_depths: BTreeMap<NodeId, BTreeMap<String, usize>>,
    pub fn_capture_gens: BTreeMap<NodeId, BTreeMap<String, u64>>,
    pub env_route_rebinds: BTreeMap<NodeId, NodeId>,
    pub fn_capture_owners: BTreeMap<NodeId, BTreeMap<String, Option<NodeId>>>,
    pub fn_body_depths: BTreeMap<NodeId, usize>,
    pub compiled_fns: BTreeSet<NodeId>,
    pub compiled_calls: BTreeSet<NodeId>,
    pub compiled_scc: BTreeMap<NodeId, NodeId>,
    pub contains_tables_forced: BTreeSet<usize>,
    pub fn_store_params: BTreeMap<NodeId, BTreeSet<String>>,
    /// the legacy "some return is a table-typed non-bare-param expression"
    /// predicate, renamed from `fn_ret_fresh` (the name promised freshness
    /// the predicate never tested — the Stage 2b-2a naming-contract fix).
    /// Its one remaining consumer is the own-layer self-rebind gate
    /// (`walk.rs` `call_strict`); the return-death contract consumes
    /// `ret_origin` instead.
    pub fn_ret_nonparam_table: BTreeSet<NodeId>,
    /// the return-origin classification (Stage 2b-2a): per fn, the join
    /// over all `Stmt::Return` paths closed to a fixpoint over
    /// forwarding/recursive calls. Drives the `$ret#` death contract and
    /// the W7 returned-borrower relaxation.
    pub ret_origin: BTreeMap<NodeId, RetOrigin>,
    pub boundary_elem: Option<Ty>,
    pub local_types: BTreeMap<(NodeId, InstanceId, String), Ty>,
    pub fn_defs: BTreeMap<NodeId, FnDef>,
    pub env_faces: BTreeMap<NodeId, BTreeMap<String, Ty>>,
    pub env_face_depths: BTreeMap<NodeId, BTreeMap<String, usize>>,
    pub env_face_gens: BTreeMap<NodeId, BTreeMap<String, u64>>,
    pub closure_fields: BTreeMap<(usize, String), NodeId>,
    pub call_fns: BTreeMap<NodeId, BTreeSet<NodeId>>,
    pub divergent_calls: BTreeMap<NodeId, Vec<NodeId>>,
    pub divergent_targets: BTreeSet<NodeId>,
    pub divergent_home_joins: BTreeMap<(NodeId, String), NodeId>,
    pub compiled_body_checked: BTreeSet<NodeId>,
    pub compiled_store_keeps: BTreeMap<NodeId, Vec<(usize, String)>>,
    /// the caller-borrower plan per lifted W1 call site: walk-scope
    /// (depth, name) pairs recorded at borrow time (F7 Stage 2b-1)
    pub compiled_call_keeps: BTreeMap<NodeId, Vec<(usize, String)>>,
    /// per compiled fn: the hidden read-only borrower-pointer parameter
    /// count its ABI appends (0/absent = the pre-2b-1 ABI)
    pub fn_hidden_arity: BTreeMap<NodeId, usize>,
    /// the callee's row stores that must carry the hidden caller
    /// pointers in their keep list
    pub hidden_keep_stores: BTreeSet<NodeId>,
    pub ffi_verbs: BTreeMap<NodeId, FfiVerb>,
    pub builtin_verbs: BTreeMap<NodeId, BuiltinVerb>,
    pub ffi_mints: BTreeMap<NodeId, FfiMint>,
    pub instances: BTreeMap<InstanceId, InstanceInfo>,
    pub nil_written_int: BTreeMap<usize, BTreeSet<i64>>,
    pub nil_written_str: BTreeMap<usize, BTreeSet<String>>,
    pub nil_dyn_int: BTreeSet<usize>,
    pub nil_dyn_str: BTreeSet<usize>,
    pub nil_escaped: BTreeSet<usize>,
    pub nil_read_candidates: BTreeMap<NodeId, BTreeSet<(usize, NilKey)>>,
    pub nil_reads: BTreeSet<NodeId>,
    pub trap_reads: BTreeSet<NodeId>,
    pub trap_store_reads: BTreeSet<NodeId>,
    pub probe_reads: BTreeSet<NodeId>,
    pub guarded_eq_reads: BTreeSet<NodeId>,
    pub box_exit_reads: BTreeSet<NodeId>,
    pub boundary_reads: BTreeSet<NodeId>,
    pub two_probe_eqs: BTreeSet<NodeId>,
    // instead of a comparison. KEYING NOTE (the Gemini pass, 12-07, the
    pub eq_folds: BTreeMap<NodeId, bool>,
    pub ctor_lines: Vec<usize>,
    pub adopt_lines: BTreeMap<String, usize>,
    pub diagnostics: Vec<Diagnostic>,
}

impl ShapeFacts {
    pub fn value_origin(&self, mut id: NodeId) -> NodeId {
        while let Some(&prev) = self.origins.get(&id) {
            id = prev;
        }
        id
    }

    pub fn elem_of(&self, ctor: &Expr) -> Ty {
        let id = self.sites[&ctor.id()];
        let elem = self.elems[id].clone();
        self.resolve_elem_type(elem)
    }

    fn resolve_elem_type(&self, ty: Ty) -> Ty {
        match &ty {
            Ty::Unknown(id) => match self.substitutions.get(id) {
                Some(resolved) => self.resolve_elem_type(resolved.clone()),
                None => ty,
            },
            Ty::Tbl(inner) => {
                let resolved = self.resolve_elem_type((**inner).clone());
                Ty::Tbl(Box::new(resolved))
            }
            _ => ty,
        }
    }

    pub fn resolved(&self, ty: &Ty) -> Ty {
        self.resolve_elem_type(ty.clone())
    }

    pub fn check_row_reads(&mut self) {
        let reads: Vec<(usize, String, usize)> = self
            .row_reads
            .iter()
            .map(|(&base, (name, depth))| (base, name.clone(), *depth))
            .collect();
        let mut reported: BTreeSet<usize> = BTreeSet::new();
        for (base, name, depth) in reads {
            let mut level: BTreeSet<usize> =
                self.cell_children.get(&base).cloned().unwrap_or_default();
            for _pierce in 2..=depth {
                let mut next: BTreeSet<usize> = BTreeSet::new();
                for row in level {
                    if reported.insert(row)
                        && matches!(
                            self.resolve_elem_type(self.elems[row].clone()),
                            Ty::Unknown(_)
                        )
                    {
                        let line = self.ctor_lines[row];
                        self.diagnostics.push(
                            Diagnostic::ty(format!(
                                "a row of '{name}' is read before it is \
                                 ever given a value (table site #{row})"
                            ))
                            .with_site(Some(line)),
                        );
                    }
                    if let Some(kids) = self.cell_children.get(&row) {
                        next.extend(kids.iter().copied());
                    }
                }
                level = next;
            }
        }
    }

    pub fn is_free(&self, stmt: &Stmt) -> bool {
        self.free_sites.contains(&stmt.id())
    }
}
