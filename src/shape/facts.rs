// node identity is this compilation's: ids are 0..n in deterministic
// parse-and-splice order — the main chunk's parse (including parse-time
// desugars), then depth-first require resolution (per required module:
// parse and module desugar, then its nested requires, then its splice
// glue); comparing ids for program order is forbidden — program order is
// the CFG's, not the counter's. (The minter: `Mint` in `src/ast.rs`.)
//
// the ownership pass's facts are typed-index keyed (`own.rs`); no new
// bare-usize fact family may be added to `ShapeFacts`.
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
    // (O3b retired the `Slot` variant with the legacy cross-frame keep
    // planner: the derived verdicts carry `KeepShape::Slot` on
    // `OwnFacts` — the boxed carrier's slot-0 row — and the store's
    // own-lane occupant keep is the borrower-key keep now.)
}

#[derive(Clone, Debug)]
pub struct DoExitFree {
    pub site: usize,
    pub carrier: String,
    pub keeps: Vec<Keep>,
    pub detached: bool,
    /// O5: the lane the row renders in — the keep lane (the escape
    /// skip, then the keeps resolution) or the plain lane
    /// (`emit_frees`). A detached row renders `table_free_detached`
    /// on both lanes (the lane is IR-inert for it).
    pub keep_lane: bool,
    /// O5: the derived rows' exact binding key — the lowerer resolves
    /// the carrier by key across the active scope stack. The
    /// arbitrated fallback rows ride the walk-era name (`None`).
    pub key: Option<BindingKey>,
    /// O7: the derived keep-temps row — the site IS the row's
    /// register (an anonymous ctor base no binding-keyed carrier can
    /// name); the lowerer resolves it through the site registers, not
    /// a carrier. The keep is the return's escape (the lowerer adds
    /// it): the base frees except the returned row — the skeleton
    /// rpkt rendered, now the solve's own record.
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

    /// The instance's raw number — for census and debug messages.
    /// Reading is legal anywhere; construction is `mint_next`'s alone
    /// (and this module's `ROOT`), so no module outside this one can
    /// forge an `InstanceId` from a bare integer.
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Mints the next instance from the checker walk's counter —
    /// fails loud on overflow. The first mint is 1; `ROOT` is 0.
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
    /// P3d: the DIRECT parent edge — the caller frame on the expansion
    /// stack at the minting call site (not the P2e outermost anchor
    /// `children` files the kid under). The own-derivation's ancestor
    /// climbs read each hop's pre-call states at ITS OWN call site, so
    /// they need the direct chain; `None` on ROOT (no caller).
    pub direct_parent: Option<(InstanceId, NodeId)>,
    pub creation_envs: BTreeMap<NodeId, NodeId>,
    pub closure_calls: BTreeSet<NodeId>,
    pub index_key_lanes: BTreeMap<NodeId, KeyLane>,
    pub access_elems: BTreeMap<NodeId, Ty>,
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
    /// O5: the exit-edge frees — the arbitrated merge of the solve's
    /// derived verdicts (`OwnFacts::exit_edge_frees`) with the walk's
    /// rows where the derivation has no cover. The lowerer renders
    /// this one map at the Return/Break edges.
    pub exit_edge_frees: BTreeMap<NodeId, Vec<DoExitFree>>,
    pub rebind_frees: BTreeMap<NodeId, BTreeMap<String, Vec<Keep>>>,
    /// Card P1: the self-returning call rebinds — per statement, the
    /// rebound names whose RHS is a call handing that name's own row
    /// back (strictly param i, arg[i] the name). The lowerer spares
    /// the returned row in these grants' keep lists; not rendered in
    /// any dump section.
    pub self_rebind_frees: BTreeMap<NodeId, BTreeSet<String>>,
    pub join_tags: BTreeMap<NodeId, bool>,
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
    pub move_poisons: BTreeMap<NodeId, BTreeSet<String>>,
    //   eq_folds — (i) + (ii): its own KEYING NOTE below.
    pub fast_stores: BTreeMap<NodeId, FastStoreElig>,
    pub reserve_plans: BTreeMap<NodeId, ReservePlan>,
    pub seal_plans: BTreeMap<NodeId, BTreeMap<BindingKey, SealPlan>>,
    pub border_seals: BTreeMap<NodeId, BTreeMap<BindingKey, i64>>,
    // Card 79: the desugared for's numeric control reads (the init
    // decl's and the for$limit latch's bare bracket reads). The
    // boundary filter rides the checker's boundary_reads family at
    // the lowering — a boundary slot's unresolved elem slips past the
    // numeric refusals the local twins die at compile ("'<' requires
    // numeric operands"), so the control read lowers as the trap
    // (die on absent) instead of the plain read that silently
    // rendered Int(0) and ran zero iterations.
    pub for_control_reads: BTreeSet<NodeId>,
    // Card 78: the loops whose exit seals withhold on the run lanes —
    // a closure body whose bound is not a literal. The border map is
    // already minted without them (it has no reserve-lane consumer);
    // the span seal still mints (the reserve lane's stamp face and
    // the span parks are untouched) and the LOWERER declines its
    // emission under LenMode::Run for these loops — the drain answers
    // the extent honestly instead of a call-variant stamp.
    pub seal_withheld: BTreeSet<NodeId>,
    pub fill_proofs: BTreeMap<usize, FillProof>,
    pub site_names: BTreeMap<usize, String>,
    pub stored_ctor_parents: BTreeSet<usize>,
    pub substitutions: BTreeMap<usize, Ty>,
    pub row_reads: BTreeMap<usize, (String, usize)>,
    pub cell_children: BTreeMap<usize, BTreeSet<usize>>,
    pub fn_scope_keys: BTreeMap<NodeId, (NodeId, u8)>,
    pub fn_touched: BTreeMap<NodeId, BTreeSet<String>>,
    // N2: the Mint's provenance map — desugar temp -> the original
    // source expr whose value it carries. Consumed by `value_origin`
    // ONLY under the Origin Separation Law (its doc); never printed by
    // dump.rs (--dump-shape stays byte-identical).
    pub origins: BTreeMap<NodeId, NodeId>,
    pub fn_capture_depths: BTreeMap<NodeId, BTreeMap<String, usize>>,
    pub fn_capture_gens: BTreeMap<NodeId, BTreeMap<String, u64>>,
    /// Card F4 (W4): the straight-line fn-literal rebinds whose
    /// literal captures a block-local — the assignment statement
    /// keyed to the fn literal's node. The lowerer eager-mints the
    /// env at the assignment; the calls through the name mount the
    /// env face. NodeId keys only; never printed by dump.rs
    /// (--dump-shape stays byte-identical).
    pub env_route_rebinds: BTreeMap<NodeId, NodeId>,
    /// Card P3g: the declaring owner per captured name (capturer fn
    /// node keyed). NodeId/String only; never printed by dump.rs.
    pub fn_capture_owners: BTreeMap<NodeId, BTreeMap<String, Option<NodeId>>>,
    pub fn_body_depths: BTreeMap<NodeId, usize>,
    /// Card F6a: the compiled-emission marks — the fn nodes lowered as
    /// standalone defines, the call sites routed to them, and the
    /// recursion-SCC representative per member (member → its SCC's
    /// anchor, the union-face coordinate). NodeId keys only; never
    /// printed by dump.rs (--dump-shape stays byte-identical).
    /// Stage 1: empty in every mode — the marks open with the Stage-2
    /// gate (W5 still walls recursion).
    pub compiled_fns: BTreeSet<NodeId>,
    pub compiled_calls: BTreeSet<NodeId>,
    pub compiled_scc: BTreeMap<NodeId, NodeId>,
    /// Card F6a: the ctor sites whose tables house rows a COMPILED
    /// callee stores through its parameters — the contains_tables
    /// raise at the mint (the runtime's child-lane reclaim takes the
    /// callee-stored rows down with the housing; the solve's detached
    /// frees stay exact). Site keys only; never printed by dump.rs.
    /// Stage 1: empty — the population lands with the Stage-2 marks.
    pub contains_tables_forced: BTreeSet<usize>,
    /// Card F6a: the fn params that receive stores inside the fn body
    /// (the analyzer's `fn_store_params`, exported for the
    /// compiled-call gate). NodeId + param names only; never printed
    /// by dump.rs.
    pub fn_store_params: BTreeMap<NodeId, BTreeSet<String>>,
    /// Card F6a (audit fix 5): the fns whose table return reaches NO
    /// parameter — a FRESH row leaving the fn. The compiled call's
    /// caller-owned `$ret#` death keys on this verdict (a param
    /// pass-through return registers nothing; the caller already owns
    /// the argument). NodeId keys only; never printed by dump.rs.
    pub fn_ret_fresh: BTreeSet<NodeId>,
    pub boundary_elem: Option<Ty>,
    pub local_types: BTreeMap<(NodeId, InstanceId, String), Ty>,
    pub fn_defs: BTreeMap<NodeId, FnDef>,
    pub env_faces: BTreeMap<NodeId, BTreeMap<String, Ty>>,
    pub env_face_depths: BTreeMap<NodeId, BTreeMap<String, usize>>,
    pub env_face_gens: BTreeMap<NodeId, BTreeMap<String, u64>>,
    pub closure_fields: BTreeMap<(usize, String), NodeId>,
    pub call_fns: BTreeMap<NodeId, BTreeSet<NodeId>>,
    /// Card F6b Stage 2a: the DIVERGENT dispatch witness — the call
    /// sites that took the multi-target compiled route, with their
    /// merge-ordered target sets, and every target so dispatched.
    /// `call_fns` accumulates across inline instances (a site keyed by
    /// its AST node is shared), so it can name a multi-entry set for a
    /// per-instance MONO site; these two are populated ONLY where the
    /// value's type was the set at the call. Dump-excluded internal
    /// facts (N1–N4: the targets ride in merge order — source order —
    /// never NodeId order; the verdicts over them are
    /// order-independent).
    pub divergent_calls: BTreeMap<NodeId, Vec<NodeId>>,
    pub divergent_targets: BTreeSet<NodeId>,
    /// Card F6b Stage 2a: the fn-HOME flow's divergent join witness —
    /// an arm/loop fn-literal rebind over a name whose value was an fn
    /// home (the literal's Unknown value node) records the join
    /// construct's stmt and the PRE-CONSTRUCT fn the home named, so the
    /// lowerer's join mints the old fn's fn word on the pre edge (the
    /// runtime dispatch then selects the taken arm's fn — the dead-arm
    /// semantics stay exact). Dump-excluded.
    pub divergent_home_joins: BTreeMap<(NodeId, String), NodeId>,
    /// Card F6b Stage 2a: the fns whose bodies the compiled route
    /// checked (the once-guard set, published for
    /// `lower_compiled_fn`'s guard). Dump-excluded.
    pub compiled_body_checked: BTreeSet<NodeId>,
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
    /// Resolves a desugar-temp node to the original source expression
    /// whose value it carries (walking chains transitively; returns `id`
    /// unchanged when `id` has no recorded origin).
    ///
    /// ORIGIN SEPARATION LAW: `value_origin()` is legal ONLY for
    /// expression-property lookups (e.g. ctor site, index-read lane,
    /// absent-probe status, closure-value identity). A point-, control-,
    /// or death-keyed fact (liveness, move-poison, release/free site,
    /// displacement keep, `PointKey`) MUST NEVER resolve through
    /// `value_origin()` — a temp and its origin share value provenance,
    /// never program point.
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
