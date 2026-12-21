// Card O1: the ownership solver — the abstract domain, the statement
// transfer functions, and the two passes (the forward dataflow over
// `rpo()`, the backward borrower liveness) that Gemini's ruling
// (Q-2/Q-3/Q-6) placed on top of N3's arenas and N4's CFG.
//
// The domain is the ruled Hybrid v1.5: `PointState = Bottom |
// Reachable(EnvState)` — the phantom `ArmExit`s a diverted arm leaves
// behind stay `Bottom` and never contribute to a join — with a finite
// enum lattice per cell (`OwnState` × points-to) and per slot
// (`SlotVal`). Every join is monotone toward the top; every transfer
// is a monotone function of its input state; the per-instance
// fixpoint therefore converges to the unique least fixpoint
// regardless of visit order (Knaster–Tarski), and the visit order
// itself is deterministic (`rpo()` — the CFG's own program order; no
// `NodeId` is ever compared for order, the determinism law's line).
//
// Scope discipline mirrors `own_cfg`: the solver walks ONLY the
// instance's own body statements — a nested `Expr::Function` is
// another instance's territory (treated as a creation site: the
// captured cells' snapshot is what crosses the instance boundary).
//
// The evaluator threads one mutable `EnvState` through Lua's
// evaluation order inside a statement (Q-3a: statement-level
// `Before → After` points, expression transfer inside the transfer —
// left-to-right values before bindings, `And`/`Or` fork-and-join on
// cloned states, bottom-up call arguments). Allocations are
// compilation-global (`AllocId` wraps the site index), so a caller's
// slot knowledge flows into a callee's entry and a callee's summary
// flows back — the p5/f1 corridor.
//
// The solver never interns and never panics on an evidence miss: the
// driver pre-interns the body's binding cells and pre-joins the
// per-instance evidence into one view, and every lookup miss degrades
// to a conservative no-op (a scalar value, an unknown callee, an
// untracked allocation) — O1's verdicts are dead transport, and the
// lowerer's decisions stay the legacy machinery's until O2 lights the
// reconcile.

use super::BindingKey;
use super::own::{AllocId, CellId, CellKey, OwnArena, PointId, PointKey, SlotLane};
use super::own_cfg::OwnCfg;
use crate::ast::{BinOp, CtorKey, Expr, NodeId, Stmt, UnOp};
use crate::shape::facts::InstanceId;
use crate::shape::helpers::const_key_value;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

// ---------------------------------------------------------------------------
// the domain
// ---------------------------------------------------------------------------

/// The per-point lattice: `Bottom` (unreachable — a diverted arm's
/// phantom exit) or a reachable environment state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PointState {
    Bottom,
    Reachable(EnvState),
}

/// One reachable program point's abstract environment: the tracked
/// cells, the tracked slots, and the allocations the OUTSIDE world
/// (a caller's live borrowers, a creator's) already borrows — the
/// fact a callee needs to tell a fresh row from a borrowed one.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct EnvState {
    pub cells: BTreeMap<CellId, CellVal>,
    pub slots: BTreeMap<(AllocId, SlotLane), SlotVal>,
    pub externally_borrowed: BTreeSet<AllocId>,
}

/// A cell's abstract value: the ownership state plus the rows the
/// cell's value points to. (The transport's `CellClass` is derived at
/// the capture boundary from the snapshot's own state — the class
/// never steers a transfer in v1.5, so it is not a lattice dimension
/// here.)
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CellVal {
    pub own: OwnState,
    pub allocs: BTreeSet<AllocId>,
    /// Card P3e: the escaped closures this cell's value carries —
    /// per captured face, the CREATOR-side cell's state at the
    /// creation. Joined monotonically (key union, per-key join);
    /// empty for every non-closure value. The storing frame
    /// downstream reads these to derive the escape-direction
    /// displace keeps the in-scope scan cannot see.
    pub closure_faces: BTreeMap<BindingKey, CellVal>,
}

/// A slot's abstract content: the rows housed at `(alloc, lane)` and
/// the points that stored through the slot.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SlotVal {
    pub allocs: BTreeSet<AllocId>,
    pub displaced_by: BTreeSet<PointId>,
}

/// The ownership state of a cell or an expression value. The ruled
/// v1.5 lattice: `Uninit` at the bottom, the middle states
/// incomparable, `MaybeMoved` the top — so `Owned ⊔ Borrowed(_)`,
/// `Owned ⊔ Moved` and every other distinct-pair join land on
/// `MaybeMoved`, while two borrows join their sources.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum OwnState {
    #[default]
    Uninit,
    Owned,
    Borrowed(BTreeSet<BorrowSource>),
    Moved,
    MaybeMoved,
}

impl OwnState {
    /// The lattice's bottom — a cell with no value yet.
    pub fn uninit() -> OwnState {
        OwnState::Uninit
    }

    /// The lattice's join — monotone, associative, commutative.
    pub fn join(a: &OwnState, b: &OwnState) -> OwnState {
        match (a, b) {
            (OwnState::Uninit, x) => x.clone(),
            (x, OwnState::Uninit) => x.clone(),
            (OwnState::MaybeMoved, _) | (_, OwnState::MaybeMoved) => OwnState::MaybeMoved,
            // A2 (O1.5): `Moved ⊔ Moved` is `Moved` — the join's
            // idempotence. Without this arm the identical pair widened
            // to the top, spinning spurious worklist rounds through
            // untouched loops and destroying the definite-moved
            // precision O4's keep derivation needs.
            (OwnState::Moved, OwnState::Moved) => OwnState::Moved,
            (OwnState::Moved, _) | (_, OwnState::Moved) => OwnState::MaybeMoved,
            (OwnState::Owned, OwnState::Owned) => OwnState::Owned,
            (OwnState::Borrowed(s1), OwnState::Borrowed(s2)) => {
                let mut joined = s1.clone();
                joined.extend(s2.iter().cloned());
                OwnState::Borrowed(joined)
            }
            // Distinct incomparable middles: the top.
            (OwnState::Owned, OwnState::Borrowed(_)) | (OwnState::Borrowed(_), OwnState::Owned) => {
                OwnState::MaybeMoved
            }
        }
    }

    /// Is a read through this state a use-after-move? (The O2 card's
    /// refusal trigger; recorded here as the state's own question.)
    pub fn is_use_after_move(&self) -> bool {
        matches!(self, OwnState::Moved | OwnState::MaybeMoved)
    }
}

/// Why a borrow holds: which slot, which creator's upvalue, which
/// parameter boundary.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BorrowSource {
    Slot {
        alloc: AllocId,
        lane: SlotLane,
    },
    Upval {
        creator: InstanceId,
        key: BindingKey,
    },
    Param(usize),
}

/// An expression's abstract value inside one statement's transfer:
/// ephemeral by design (Q-3a) — only a binding makes it a cell.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExprVal {
    pub own: OwnState,
    pub allocs: BTreeSet<AllocId>,
    pub source_cell: Option<CellId>,
    /// Card P3e: the escaped closures the value carries — the
    /// creation's capture faces, or a call's callee ret faces. Empty
    /// for every scalar value.
    pub closure_faces: BTreeMap<BindingKey, CellVal>,
}

impl ExprVal {
    pub fn scalar() -> ExprVal {
        ExprVal {
            own: OwnState::Uninit,
            allocs: BTreeSet::new(),
            source_cell: None,
            closure_faces: BTreeMap::new(),
        }
    }

    fn join(a: &ExprVal, b: &ExprVal) -> ExprVal {
        let mut allocs = a.allocs.clone();
        allocs.extend(b.allocs.iter().copied());
        let mut closure_faces = a.closure_faces.clone();
        for (key, face) in &b.closure_faces {
            let slot = closure_faces.entry(key.clone()).or_default();
            slot.join(face);
        }
        ExprVal {
            own: OwnState::join(&a.own, &b.own),
            allocs,
            source_cell: if a.source_cell == b.source_cell {
                a.source_cell
            } else {
                None
            },
            closure_faces,
        }
    }
}

/// The seed a closure instance's entry carries for one captured
/// cell: the creator-side cell's value at the creation point, the
/// slots of the rows it points to, and the allocations the
/// creator's other cells already borrow.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct UpvalSeed {
    pub val: CellVal,
    pub slots: BTreeMap<(AllocId, SlotLane), SlotVal>,
    pub borrowed: BTreeSet<AllocId>,
}

impl UpvalSeed {
    /// The monotone join — a re-solve grows seeds, never shrinks them.
    pub fn join(&mut self, other: &UpvalSeed) {
        self.val.own = OwnState::join(&self.val.own, &other.val.own);
        self.val.allocs.extend(other.val.allocs.iter().copied());
        for (k, v) in &other.slots {
            let slot = self.slots.entry(k.clone()).or_default();
            slot.allocs.extend(v.allocs.iter().copied());
            slot.displaced_by.extend(v.displaced_by.iter().copied());
        }
        self.borrowed.extend(other.borrowed.iter().copied());
    }
}

// ---------------------------------------------------------------------------
// joins
// ---------------------------------------------------------------------------

impl CellVal {
    pub(super) fn join(&mut self, other: &CellVal) {
        self.own = OwnState::join(&self.own, &other.own);
        self.allocs.extend(other.allocs.iter().copied());
        // Card P3e: the escaped closure faces join by key — the same
        // monotone vocabulary the rows ride (a re-solve grows a face,
        // never shrinks it).
        for (key, face) in &other.closure_faces {
            let slot = self.closure_faces.entry(key.clone()).or_default();
            slot.join(face);
        }
    }
}

impl SlotVal {
    pub(super) fn join(&mut self, other: &SlotVal) {
        self.allocs.extend(other.allocs.iter().copied());
        self.displaced_by.extend(other.displaced_by.iter().copied());
    }
}

impl EnvState {
    /// The environment join: per-key union for both maps, `∪` for the
    /// borrowed set. A key missing on one side takes the other side's
    /// value (the binding does not exist on that path — its facts
    /// cannot be contradicted there).
    pub fn join(&mut self, other: &EnvState) {
        for (id, v) in &other.cells {
            let cell = self.cells.entry(*id).or_default();
            cell.join(v);
        }
        for (k, v) in &other.slots {
            let slot = self.slots.entry(k.clone()).or_default();
            slot.join(v);
        }
        self.externally_borrowed
            .extend(other.externally_borrowed.iter().copied());
    }

    pub fn joined(a: &EnvState, b: &EnvState) -> EnvState {
        let mut out = a.clone();
        out.join(b);
        out
    }
}

impl PointState {
    /// The per-point join: `Bottom ⊔ x = x` — an unreachable
    /// predecessor contributes nothing (Finding 2's phantom exits).
    pub fn join(a: &PointState, b: &PointState) -> PointState {
        match (a, b) {
            (PointState::Bottom, x) => x.clone(),
            (x, PointState::Bottom) => x.clone(),
            (PointState::Reachable(x), PointState::Reachable(y)) => {
                PointState::Reachable(EnvState::joined(x, y))
            }
        }
    }
}

// ---------------------------------------------------------------------------
// the effects the solve derives
// ---------------------------------------------------------------------------

/// The summary's per-parameter effect: the rows the body moved out of
/// the parameter and the stores through it that displaced content.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ParamEffect {
    pub moved: BTreeSet<MovedEffect>,
    pub displaced: BTreeSet<DisplaceSite>,
}

impl ParamEffect {
    /// The monotone join across re-solves.
    pub fn join(&mut self, other: &ParamEffect) {
        self.moved.extend(other.moved.iter().cloned());
        self.displaced.extend(other.displaced.iter().cloned());
    }

    pub fn is_read_only(&self) -> bool {
        self.moved.is_empty() && self.displaced.is_empty()
    }
}

/// Where a moved row went: into which parameter's allocation, at
/// which lane.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct MovedEffect {
    pub into_param: Option<usize>,
    pub into_lane: Option<SlotLane>,
}

/// One store's displacement record: the store, its lane, what it
/// displaced, what replaced it, and the flags the conditional
/// rulings read.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct DisplaceSite {
    pub stmt: NodeId,
    pub lane: SlotLane,
    pub displaced_allocs: BTreeSet<AllocId>,
    pub stored_allocs: BTreeSet<AllocId>,
    pub strong: bool,
    pub includes_fresh_unborrowed: bool,
    pub is_conditional: bool,
}

/// What a callee returns, as the caller reads it.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum RetEffect {
    #[default]
    NonTable,
    Fresh(BTreeSet<AllocId>),
    AliasOfParam(usize),
    AliasOfUpval(BindingKey),
    BorrowOfParamSlot {
        param: usize,
        lane: SlotLane,
    },
    Unknown,
}

impl RetEffect {
    /// The join over a body's returns (and over re-solves).
    pub fn join(a: &RetEffect, b: &RetEffect) -> RetEffect {
        use RetEffect::*;
        match (a, b) {
            (NonTable, x) => x.clone(),
            (x, NonTable) => x.clone(),
            (Unknown, _) | (_, Unknown) => Unknown,
            (Fresh(a), Fresh(b)) => {
                let mut set = a.clone();
                set.extend(b.iter().copied());
                Fresh(set)
            }
            (AliasOfParam(p), AliasOfParam(q)) if p == q => AliasOfParam(*p),
            (AliasOfUpval(k), AliasOfUpval(m)) if k == m => AliasOfUpval(k.clone()),
            (BorrowOfParamSlot { param: p, lane: l }, BorrowOfParamSlot { param: q, lane: m })
                if p == q && l == m =>
            {
                BorrowOfParamSlot {
                    param: *p,
                    lane: l.clone(),
                }
            }
            _ => Unknown,
        }
    }

    /// The caller-side state a returned value lands in (A3, O1.5):
    /// a scalar return owns nothing (`Uninit`), a fresh table is
    /// `Owned`, an alias is a borrowed cell, and `Unknown` — a
    /// widened or mixed table return — is the TOP, never the bottom.
    /// Mapping `Unknown` to `Uninit` made a callee's summary widening
    /// SHRINK the caller's state (`Owned` down to `Uninit`) —
    /// anti-monotone, silently dropping mixed-ownership returns. The
    /// top keeps the dataflow monotone: a widened summary can only
    /// raise the caller's state.
    pub fn own_state(&self) -> OwnState {
        match self {
            RetEffect::Fresh(_) => OwnState::Owned,
            RetEffect::NonTable => OwnState::Uninit,
            RetEffect::Unknown => OwnState::MaybeMoved,
            RetEffect::AliasOfParam(_)
            | RetEffect::AliasOfUpval(_)
            | RetEffect::BorrowOfParamSlot { .. } => OwnState::Borrowed(BTreeSet::new()),
        }
    }
}

/// One instance's summary: what a caller needs to apply the callee's
/// effects at the call site.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct InstanceSummary {
    pub param_effects: Vec<ParamEffect>,
    pub upval_effects: BTreeMap<BindingKey, BTreeSet<DisplaceSite>>,
    pub ret: RetEffect,
    /// Card P3e: the ret faces the body's returns joined — the caller
    /// reads them at the call and binds them onto the receiving
    /// binding's cell. Part of the summary equality, so a grown face
    /// map dirties the callers exactly like a grown `ret` does.
    pub ret_closure_faces: BTreeMap<BindingKey, CellVal>,
}

impl InstanceSummary {
    /// The monotone join across re-solves.
    pub fn join(&mut self, other: &InstanceSummary) {
        for (i, effect) in other.param_effects.iter().enumerate() {
            if let Some(mine) = self.param_effects.get_mut(i) {
                mine.join(effect);
            } else {
                self.param_effects.push(effect.clone());
            }
        }
        for (key, sites) in &other.upval_effects {
            self.upval_effects
                .entry(key.clone())
                .or_default()
                .extend(sites.iter().cloned());
        }
        self.ret = RetEffect::join(&self.ret, &other.ret);
        // Card P3e: the ret faces join by key — monotone across
        // re-solves like every summary dimension.
        for (key, face) in &other.ret_closure_faces {
            let slot = self.ret_closure_faces.entry(key.clone()).or_default();
            slot.join(face);
        }
    }
}

/// What the caller must know to apply one call: the joined effects
/// over the call's callee instances, plus the resolved allocations
/// the return value points to (the driver resolves them from the
/// seeds it holds).
#[derive(Debug, Clone)]
pub struct CallEffects {
    pub param_effects: Vec<ParamEffect>,
    pub ret: RetEffect,
    pub ret_allocs: BTreeSet<AllocId>,
    /// O6 (the alias-call un-blinding): the callee's exit slot
    /// contents for the rows it returns Fresh — the housing gap's
    /// heal. The callee's exit slots rode no `RetEffect`, so a
    /// caller's store through a call-fresh base named the slot while
    /// its contents stayed invisible (the blind event: displaced=0,
    /// only `blind_slots` recorded). Fresh rows have no caller-side
    /// prior contents, so the callee's exit map is the definitive
    /// one. Alias returns ride the caller's own slots — no
    /// inheritance there.
    pub exit_slots: BTreeMap<(AllocId, SlotLane), SlotVal>,
    /// Upvalue cells the callee displaced. The solver applies the
    /// keys it owns itself; the rest ride back to the driver, which
    /// routes them into the creator's next solve.
    pub upval_displaced: BTreeMap<BindingKey, BTreeSet<DisplaceSite>>,
    /// Card P3e: the returned closures' escaped faces, joined over the
    /// call's callee instances — the caller binds them onto the
    /// receiving binding's cell.
    pub ret_closure_faces: BTreeMap<BindingKey, CellVal>,
}

/// The driver's oracle: solving one call demand-driven. Implemented
/// by `own_build` (it owns the universe, the pending entries and the
/// round loop; its mutable state is `RefCell`d so the whole solve
/// shares one borrow); the solver only knows the interface.
pub trait CalleeOracle {
    /// The call's joined effects. `args` are the evaluated argument
    /// values in order; `state` is the caller's state at the call
    /// (the oracle reads the slots the args' allocations carry so the
    /// callee's entry sees the caller's housing).
    fn effects_for(&self, call_id: NodeId, args: &[ExprVal], state: &EnvState) -> CallEffects;
}

/// One instance's solve. Everything is borrowed or precomputed — the
/// solve itself never interns (the fixpoint-hygiene line: ids and
/// edges are frozen at construction) and never panics on an evidence
/// miss.
pub struct Solver<'a> {
    pub instance: InstanceId,
    pub cfg: &'a OwnCfg,
    pub arena: &'a OwnArena,
    pub stmts: BTreeMap<NodeId, &'a Stmt>,
    pub param_keys: Vec<BindingKey>,
    pub param_cells: BTreeMap<CellId, usize>,
    pub owned_keys: BTreeSet<BindingKey>,
    pub creation_captures: &'a BTreeMap<NodeId, BTreeMap<String, BindingKey>>,
    pub summary_allocs: BTreeSet<AllocId>,
    pub local_allocs: BTreeSet<AllocId>,
    pub conditional: BTreeSet<NodeId>,
    pub ref_keys: &'a BTreeMap<NodeId, BindingKey>,
    pub bind_keys: &'a BTreeMap<(NodeId, String), BindingKey>,
    /// Card P1: the self-returning call rebinds (the walk's flag) —
    /// the strict face's ownership conservation reads this at the
    /// assignment transfer.
    pub self_rebinds: &'a BTreeMap<NodeId, BTreeSet<String>>,
    pub sites: &'a BTreeMap<NodeId, usize>,
    pub origins: &'a BTreeMap<NodeId, NodeId>,
    pub ctor_lines: &'a [usize],
    pub index_key_lanes: &'a BTreeMap<NodeId, crate::shape::facts::KeyLane>,
    pub index_base: i64,
    // O4a: the read-time move policy's recording. `cur_stmt` marks
    // the statement whose transfer is evaluating (the refusal sites'
    // anchor). `moved_reads` records reads of bindings whose cell
    // state is `Moved` at the read (the interproc twin of the local
    // `check_uses` law). `released_reads` records slot reads loading
    // rows a scalar write already released (the detached-free class —
    // the `p5c_u_nil` face), as owner binding → housing binding.
    // `housed_own` names the rows the instance's own stores and ctor
    // entries housed (the lowerer sees these — no detached free fires
    // for them); `released` names the released rows with their owning
    // binding. All `RefCell`d: the transfer's immutable-self
    // evaluators record into them, and every set only grows (the
    // fixpoint's monotone re-derivations re-insert idempotently).
    pub cur_stmt: std::cell::RefCell<Option<NodeId>>,
    pub moved_reads: std::cell::RefCell<BTreeMap<NodeId, BTreeSet<BindingKey>>>,
    pub released_reads: std::cell::RefCell<BTreeMap<NodeId, BTreeSet<(BindingKey, BindingKey)>>>,
    pub housed_own: std::cell::RefCell<BTreeSet<usize>>,
    pub released: std::cell::RefCell<BTreeMap<usize, BindingKey>>,
}

/// The solve's mutable accumulators — the effects that outlive one
/// statement's transfer. Every field absorbs a re-derivation
/// monotonically (sets re-insert idempotently; the ret joins), so
/// one accumulator survives the whole fixpoint.
#[derive(Debug)]
struct Acc {
    ret: RetEffect,
    param_effects: BTreeMap<usize, ParamEffect>,
    upval_displaced: BTreeMap<BindingKey, BTreeSet<DisplaceSite>>,
    foreign_upval_displaced: BTreeMap<BindingKey, BTreeSet<DisplaceSite>>,
    snapshots: BTreeMap<NodeId, BTreeMap<BindingKey, UpvalSeed>>,
    /// O2: the lifetime write join — every `LocalDecl`/`Assignment`
    /// write's value (state + rows), joined per binding (A4/H-2: the
    /// capture-site classification alone misses declaration and
    /// rebind states).
    writes: BTreeMap<BindingKey, CellVal>,
    /// O2: the bindings' joined state at every reachable point (the
    /// suppression evidence — the exit points' per-key states).
    point_states: BTreeMap<PointId, BTreeMap<BindingKey, CellVal>>,
    /// O2 (C-1): rebind statements whose carrier's pre-overwrite
    /// state borrowed an upvalue — the legacy rebind grant's release
    /// of that row is wrong across the capture boundary.
    rebind_suppressions: BTreeMap<NodeId, BTreeSet<BindingKey>>,
    /// O2: rebind statements whose carrier's pre-overwrite state was
    /// `MaybeMoved` — the builder runs the upvalue-intersection test
    /// and refuses loud when it holds.
    mixed_rebinds: BTreeMap<NodeId, BTreeSet<BindingKey>>,
    /// O2 (C-6's predicate): every slot a store displaced, keyed by
    /// the slot's own (alloc, lane). The durable displacement record —
    /// a later strong replace resets the slot's `displaced_by`, and
    /// the routed entry seeds never set it, so the in-state mark
    /// cannot decide housed-vs-displaced at an exit.
    displaced_slots: BTreeSet<(AllocId, SlotLane)>,
    /// O2: the fresh rows this instance received from calls (the
    /// `Fresh` returns) — the allocs a captured cell may OWN. An
    /// alloc minted elsewhere (a param seed, an upvalue seed) stays
    /// the minting instance's: the cell holding it is a borrower.
    fresh_allocs: BTreeSet<AllocId>,
    /// O2 (C-6): the CAPTURED cells' overwrites' displaced rows, keyed
    /// by the cell's key — a captured cell's content change detaches
    /// the old housing from the owner's tree (a borrower whose housing
    /// rode it is no longer housed). A body-local's rebind does NOT
    /// detach anything (the row stays in its owner's tree).
    capture_displaced: BTreeMap<BindingKey, BTreeSet<AllocId>>,
    /// O3b: the per-store displacement records the builder's keep
    /// derivation reads (the pre-store faces, captured at the store's
    /// own point — see `StoreEvent`). Joined monotonically across
    /// re-solves: the converged record is the fixpoint's own.
    store_events: BTreeMap<NodeId, StoreEvent>,
    /// O3b: the pre-call slot maps, captured at each call's evaluation
    /// inside the transfer — the ancestor walk expands the callee's
    /// doomed set through the caller's EXACT pre-call tree (the same
    /// state the oracle seeded the callee from).
    call_slots: BTreeMap<NodeId, BTreeMap<(AllocId, SlotLane), SlotVal>>,
    /// O5 scratch: the return value's rows per Return statement — the
    /// reach evidence the edge-frees derivation partitions
    /// keep-lane/plain-lane from.
    return_allocs: BTreeMap<NodeId, BTreeSet<AllocId>>,
    /// O5 scratch: the slot map at every Return/Break `Before` point —
    /// the tree-closure edges the edge-frees derivation partitions
    /// from.
    edge_slots: BTreeMap<NodeId, BTreeMap<(AllocId, SlotLane), SlotVal>>,
    /// Card P3e: the returned closures' escaped faces, joined across
    /// the body's returns — the summary transport the caller reads at
    /// the call (the mirror of the `RetEffect` itself).
    ret_closure_faces: BTreeMap<BindingKey, CellVal>,
}

impl Default for Acc {
    fn default() -> Self {
        Acc {
            ret: RetEffect::NonTable,
            param_effects: BTreeMap::new(),
            upval_displaced: BTreeMap::new(),
            foreign_upval_displaced: BTreeMap::new(),
            snapshots: BTreeMap::new(),
            writes: BTreeMap::new(),
            point_states: BTreeMap::new(),
            rebind_suppressions: BTreeMap::new(),
            mixed_rebinds: BTreeMap::new(),
            displaced_slots: BTreeSet::new(),
            fresh_allocs: BTreeSet::new(),
            capture_displaced: BTreeMap::new(),
            store_events: BTreeMap::new(),
            call_slots: BTreeMap::new(),
            return_allocs: BTreeMap::new(),
            edge_slots: BTreeMap::new(),
            ret_closure_faces: BTreeMap::new(),
        }
    }
}

/// One store's operands, bundled so the transfer reads as the
/// statement's shape: the statement and its point, the evaluated
/// base, the resolved lane, the evaluated value.
struct StoreInput<'v> {
    stmt: NodeId,
    point: PointId,
    obj_val: &'v ExprVal,
    lane: SlotLane,
    val: &'v ExprVal,
}

/// O3b's per-store record: everything the builder's keep derivation
/// needs about ONE `obj[key] = value` statement, captured at the
/// store's own `Before` point inside the transfer (never from the
/// exit views — later stores overwrite those). Three faces:
///
/// * `displaced_allocs` — the rows the store's may-aliasing slots
///   are KNOWN to hold pre-store (the direct doomed set);
/// * `doomed` — the transitive closure of those rows over the
///   pre-store `state.slots` (the whole subtree the runtime's
///   reclaim would free);
/// * `blind_slots` — the slots the store replaces at runtime whose
///   contents the model has NEVER seen (the call-through return's
///   housing gap: the callee's exit slots ride no `RetEffect`, so a
///   caller's row read through a call-fresh base names the slot
///   while its contents stay invisible). A borrower whose borrow
///   SOURCE names a blind slot may be the runtime occupant — the
///   derivation keeps it (the runtime's `mark_detached` makes the
///   keep exact: a kept row that was never the occupant detaches
///   nothing).
///
/// `obj_source` is the base expression's binding cell, if it named
/// one — the exact overwritten root binding the derivation excludes
/// (unless it also borrows a strict descendant of the doomed set).
#[derive(Debug, Clone)]
pub struct StoreEvent {
    pub pre_point: PointId,
    pub displaced_allocs: BTreeSet<AllocId>,
    pub doomed: BTreeSet<AllocId>,
    pub blind_slots: BTreeSet<(AllocId, SlotLane)>,
    pub obj_source: Option<BindingKey>,
    /// Card 7's law, restated for the derivation: a dynamic-key store
    /// is keepable only where the legacy ghost chain reached — the
    /// upvalue/local-alias route, whose captured-cell chain carries the
    /// borrower's ghost. A PARAM-routed dynamic store (the store's base
    /// is a parameter cell) never matched that chain: the cell ghost is
    /// a fiction with no row bases, so the standing may-displace fatal
    /// stands there (measured `param_displace_cond_dyn_key`: the
    /// shift-routing arbitration splits on the keep, the fatal stands
    /// until a card can see through the arm).
    pub dyn_lane: bool,
    pub param_routed: bool,
    /// The RHS value's binding cell, if the value came from one — the
    /// PF-O3-SELF face: a borrower whose rows are the store's own new
    /// occupant is spared by the runtime's `old == new` guard
    /// (`reclaim_displaced_child` returns before the keeps are
    /// consulted), so the derivation excludes it when every one of its
    /// doomed rows is among the DIRECTLY displaced allocs. A strict
    /// descendant (a row hanging under a displaced row) still keeps.
    pub rhs_source: Option<BindingKey>,
}

impl StoreEvent {
    /// The monotone join across re-solves: every face only grows.
    fn join(&mut self, other: &StoreEvent) {
        self.displaced_allocs
            .extend(other.displaced_allocs.iter().copied());
        self.doomed.extend(other.doomed.iter().copied());
        self.blind_slots.extend(other.blind_slots.iter().cloned());
        if self.obj_source.is_none() {
            self.obj_source = other.obj_source.clone();
        }
        self.dyn_lane = self.dyn_lane || other.dyn_lane;
        self.param_routed = self.param_routed && other.param_routed;
        if self.rhs_source.is_none() {
            self.rhs_source = other.rhs_source.clone();
        }
    }
}

/// The per-instance solve output: everything the driver needs to
/// assemble `OwnFacts`, route summaries, and (from O2 on) reconcile
/// the legacy sweep.
#[derive(Debug, Default)]
pub struct SolveOutput {
    /// The joined state at the instance's exit (`None` — the exit is
    /// unreachable: every path loops forever).
    pub exit_state: Option<EnvState>,
    /// The summary the instance's body joins into.
    pub summary: InstanceSummary,
    /// Upvalue cells the body displaced whose keys this instance does
    /// not own (the driver routes them to the creator's next solve).
    pub foreign_upval_displaced: BTreeMap<BindingKey, BTreeSet<DisplaceSite>>,
    /// The creation snapshots: per `Expr::Function` node, the
    /// creator-side cell value + slots + external borrows per
    /// captured key.
    pub snapshots: BTreeMap<NodeId, BTreeMap<BindingKey, UpvalSeed>>,
    /// Per binding key: the joined own state at the exit.
    pub exit_states: BTreeMap<BindingKey, OwnState>,
    /// Per binding key: the joined points-to at the exit.
    pub exit_allocs: BTreeMap<BindingKey, BTreeSet<AllocId>>,
    /// O2: the bindings' joined state at every reachable point (the
    /// builder reads the exit points' states for the suppression
    /// derivation and the mixed-exit refusals).
    pub point_states: BTreeMap<PointId, BTreeMap<BindingKey, CellVal>>,
    /// O2: the lifetime write join (A4/H-2's full-lifetime
    /// classification input).
    pub writes: BTreeMap<BindingKey, CellVal>,
    /// O2 (C-1): rebind statements whose carrier's pre-overwrite
    /// state borrowed an upvalue.
    pub rebind_suppressions: BTreeMap<NodeId, BTreeSet<BindingKey>>,
    /// O2: rebind statements whose carrier's pre-overwrite state was
    /// `MaybeMoved` (the builder runs the upvalue-intersection test).
    pub mixed_rebinds: BTreeMap<NodeId, BTreeSet<BindingKey>>,
    /// O2 (C-6): every slot a store displaced — the durable
    /// displacement record the still-housed predicate reads.
    pub displaced_slots: BTreeSet<(AllocId, SlotLane)>,
    /// O2: the fresh rows this instance received from calls.
    pub fresh_allocs: BTreeSet<AllocId>,
    /// O2 (C-6): the captured cells' overwrites' displaced rows.
    pub capture_displaced: BTreeMap<BindingKey, BTreeSet<AllocId>>,
    /// O3b: the per-store displacement records (the keep derivation's
    /// input — see `StoreEvent`).
    pub store_events: BTreeMap<NodeId, StoreEvent>,
    /// O3b: the pre-call slot maps (the ancestor walk's expansion
    /// input).
    pub call_slots: BTreeMap<NodeId, BTreeMap<(AllocId, SlotLane), SlotVal>>,
    /// O4a: the moved-read faces — the `(line, binding key)` of
    /// every read whose binding's cell state is `Moved` at the read.
    /// Sorted and deduped; the builder's refusal derivation reads
    /// them.
    pub moved_reads: Vec<(u32, BindingKey)>,
    /// O4a: the released-housing read faces — the
    /// `(line, owner key, housing key)` of every slot read whose
    /// loaded rows a scalar write already released. Sorted and
    /// deduped.
    pub released_reads: Vec<(u32, BindingKey, BindingKey)>,
    /// O5 scratch: the return value's rows per Return statement (the
    /// reach evidence).
    pub return_allocs: BTreeMap<NodeId, BTreeSet<AllocId>>,
    /// O5 scratch: the slot map at every Return/Break `Before` point.
    pub edge_slots: BTreeMap<NodeId, BTreeMap<(AllocId, SlotLane), SlotVal>>,
}

impl<'a> Solver<'a> {
    /// The forward fixpoint over `rpo()`, then the backward borrower
    /// liveness, then the outcome assembly.
    pub fn solve(&self, entry: &EnvState, oracle: &dyn CalleeOracle) -> SolveOutput {
        let rpo: Vec<PointId> = self.cfg.rpo().to_vec();
        let reachable: BTreeSet<usize> = rpo.iter().map(|p| p.raw() as usize).collect();
        let entry_point = self.cfg.entry();
        let exit_point = self.cfg.exit();

        let mut out_state: Vec<PointState> = vec![PointState::Bottom; self.arena.point_count()];
        out_state[entry_point.raw() as usize] = PointState::Reachable(entry.clone());

        // --- Pass A: the forward dataflow (a worklist over rpo) ---
        // One accumulator survives the whole fixpoint: every
        // re-derivation joins monotonically (sets re-insert
        // idempotently, the ret joins), so the converged effects are
        // the fixpoint's own.
        let mut acc = Acc::default();
        let mut queued: BTreeSet<PointId> = rpo.iter().copied().collect();
        while let Some(&point) = queued.iter().next() {
            queued.remove(&point);
            // The in-state: the join over the reachable predecessors'
            // out-states; the entry's in-state is the seed itself (no
            // edge ever targets the entry).
            let in_state = if point == entry_point {
                PointState::Reachable(entry.clone())
            } else {
                let mut joined = PointState::Bottom;
                for pred in self.cfg.predecessors(point) {
                    let pred_out = &out_state[pred.raw() as usize];
                    joined = PointState::join(&joined, pred_out);
                }
                joined
            };
            // O2: record the bindings' state at this reachable point
            // (joined — a re-derivation may carry a larger state).
            self.record_point_state(point, &in_state, &mut acc);
            let out = self.transfer(point, in_state, &mut acc, oracle);
            if out_state[point.raw() as usize] != out {
                out_state[point.raw() as usize] = out;
                for succ in self.cfg.successors(point) {
                    if reachable.contains(&(succ.raw() as usize)) {
                        queued.insert(succ);
                    }
                }
            }
        }

        // --- the outcome ---
        self.assemble(exit_point, &out_state, acc)
    }

    /// One point's transfer. Identity for every point but the
    /// statement heads: the statement work happens at
    /// `Before(stmt)` (the linear statements' whole effect; the
    /// branch/loop conditions on their way to `CondExit`).
    fn transfer(
        &self,
        point: PointId,
        in_state: PointState,
        acc: &mut Acc,
        oracle: &dyn CalleeOracle,
    ) -> PointState {
        let PointState::Reachable(mut state) = in_state else {
            return PointState::Bottom;
        };
        if let PointKey::Before(id) = self.arena.point_key(point)
            && let Some(stmt) = self.stmts.get(id)
        {
            *self.cur_stmt.borrow_mut() = Some(*id);
            match stmt {
                // The branch/loop conditions ride the head's
                // transfer; the dispatch itself is the `CondExit`
                // identity.
                Stmt::While { condition, .. } | Stmt::If { condition, .. } => {
                    self.eval_expr(condition, &mut state, acc, oracle);
                }
                other => self.apply_stmt(other, point, &mut state, acc, oracle),
            }
            *self.cur_stmt.borrow_mut() = None;
        }
        PointState::Reachable(state)
    }

    /// One statement's transfer, in Lua's evaluation order.
    fn apply_stmt(
        &self,
        stmt: &Stmt,
        point: PointId,
        state: &mut EnvState,
        acc: &mut Acc,
        oracle: &dyn CalleeOracle,
    ) {
        match stmt {
            Stmt::LocalDecl {
                names, exprs, id, ..
            } => {
                // The values evaluate left-to-right BEFORE the
                // bindings (Q-3a; the desugared tuple's order already
                // rides the `Do` chain).
                let mut vals = Vec::with_capacity(exprs.len());
                for e in exprs {
                    vals.push(self.eval_expr(e, state, acc, oracle));
                }
                for (name, val) in names.iter().zip(vals) {
                    let Some(key) = self.bind_keys.get(&(*id, name.clone())) else {
                        continue;
                    };
                    let Some(cell) = self.arena.cell_id(&CellKey::Binding(key.clone())) else {
                        continue;
                    };
                    if let OwnState::Owned = val.own
                        && let Some(src) = val.source_cell
                    {
                        self.move_source(src, state, acc);
                    }
                    // O4A-SCRATCH: the release probe (a re-declaration
                    // over a live cell rides the same detached-free
                    // class).
                    if let Some(old) = state.cells.get(&cell).cloned()
                        && !old.allocs.is_empty()
                        && matches!(val.own, OwnState::Uninit)
                    {
                        let mut newly = Vec::new();
                        {
                            let housed = self.housed_own.borrow();
                            let already = self.released.borrow();
                            for a in &old.allocs {
                                let idx = a.site_index();
                                if state.slots.values().any(|sv| sv.allocs.contains(a))
                                    && !housed.contains(&idx)
                                    && !already.contains_key(&idx)
                                {
                                    newly.push((idx, key.clone()));
                                }
                            }
                        }
                        for (idx, owner) in newly {
                            self.released.borrow_mut().insert(idx, owner);
                        }
                    }
                    state.cells.insert(
                        cell,
                        CellVal {
                            own: val.own.clone(),
                            allocs: val.allocs.clone(),
                            // Card P3e: the binding carries the value's
                            // escaped closure faces (a closure literal's
                            // capture snapshot rides its binding).
                            closure_faces: val.closure_faces.clone(),
                        },
                    );
                    // O2: the declaration write joins the lifetime
                    // classification (A4/H-2).
                    let joined = acc.writes.entry(key.clone()).or_default();
                    joined.join(&CellVal {
                        own: val.own.clone(),
                        allocs: val.allocs.clone(),
                        closure_faces: val.closure_faces.clone(),
                    });
                }
            }
            Stmt::Assignment { name, expr, id, .. } => {
                let val = self.eval_expr(expr, state, acc, oracle);
                if let Some(key) = self.bind_keys.get(&(*id, name.clone()))
                    && let Some(cell) = self.arena.cell_id(&CellKey::Binding(key.clone()))
                {
                    // C-1 (O2): the rebind-release suppression reads
                    // the PRE-overwrite state, after the RHS has
                    // evaluated (the RHS cannot legally re-enter, but
                    // the order is the sound one by construction). An
                    // old value that borrows an upvalue must not be
                    // released by the legacy rebind grant — the walk
                    // inside the closure cannot see the creator's
                    // continued ownership of the row. `MaybeMoved`
                    // records for the builder's fail-loud test.
                    let old_val = state.cells.get(&cell).cloned();
                    if let Some(old) = &old_val {
                        match &old.own {
                            OwnState::Borrowed(sources) => {
                                if sources
                                    .iter()
                                    .any(|s| matches!(s, BorrowSource::Upval { .. }))
                                {
                                    acc.rebind_suppressions
                                        .entry(*id)
                                        .or_default()
                                        .insert(key.clone());
                                }
                            }
                            OwnState::MaybeMoved => {
                                acc.mixed_rebinds
                                    .entry(*id)
                                    .or_default()
                                    .insert(key.clone());
                            }
                            _ => {}
                        }
                    }
                    // O2 (C-6): a CAPTURED cell's overwrite detaches
                    // its old housing from the owner's tree — the
                    // routed record tells the owner's still-housed
                    // predicate. A body-local's rebind detaches
                    // nothing.
                    if let Some(old) = &old_val
                        && !old.allocs.is_empty()
                        && self
                            .creation_captures
                            .values()
                            .any(|m| m.values().any(|k| k == key))
                    {
                        acc.capture_displaced
                            .entry(key.clone())
                            .or_default()
                            .extend(old.allocs.iter().copied());
                    }
                    if let OwnState::Owned = val.own
                        && let Some(src) = val.source_cell
                    {
                        self.move_source(src, state, acc);
                    }
                    // O4A-SCRATCH: the release probe — a scalar write
                    // dropping a cell whose rows ride call-routed
                    // housing releases them (the detached-free class).
                    if let Some(old) = &old_val
                        && !old.allocs.is_empty()
                        && matches!(val.own, OwnState::Uninit)
                    {
                        let mut newly = Vec::new();
                        {
                            let housed = self.housed_own.borrow();
                            let already = self.released.borrow();
                            for a in &old.allocs {
                                let idx = a.site_index();
                                if state.slots.values().any(|sv| sv.allocs.contains(a))
                                    && !housed.contains(&idx)
                                    && !already.contains_key(&idx)
                                {
                                    newly.push((idx, key.clone()));
                                }
                            }
                        }
                        for (idx, owner) in newly {
                            self.released.borrow_mut().insert(idx, owner);
                        }
                    }
                    // Card P1: the strict self-rebind — the callee
                    // handed this cell's own row back (ret
                    // alias-of-param i, arg[i] is this name). The call
                    // moved the cell and the return brought the row
                    // home: conserve ownership instead of the demoted
                    // borrow. Only the strict face takes the restore —
                    // its value face is the demoted `Borrowed(∅)`;
                    // the mixed face's `MaybeMoved` join already
                    // carries both arms honestly, and a borrowed
                    // donor (never flagged — the flag needs a real
                    // site) keeps the value's own face.
                    let self_strict = self.self_rebinds.get(id).is_some_and(|s| s.contains(name))
                        && matches!(&val.own, OwnState::Borrowed(s) if s.is_empty());
                    let write_own = if self_strict {
                        match old_val.as_ref().map(|o| &o.own) {
                            Some(OwnState::Moved) | Some(OwnState::Owned) => OwnState::Owned,
                            _ => val.own.clone(),
                        }
                    } else {
                        val.own.clone()
                    };
                    state.cells.insert(
                        cell,
                        CellVal {
                            own: write_own.clone(),
                            allocs: val.allocs.clone(),
                            closure_faces: val.closure_faces.clone(),
                        },
                    );
                    // O2: the rebind write joins the lifetime
                    // classification (A4/H-2).
                    let joined = acc.writes.entry(key.clone()).or_default();
                    joined.join(&CellVal {
                        own: write_own,
                        allocs: val.allocs.clone(),
                        closure_faces: val.closure_faces.clone(),
                    });
                }
            }
            Stmt::IndexAssign {
                obj,
                key,
                value,
                id,
                ..
            } => {
                // Lua's order: the base, the key, the value.
                let obj_val = self.eval_expr(obj, state, acc, oracle);
                let lane = self.eval_store_lane(key, state, acc, oracle);
                let val = self.eval_expr(value, state, acc, oracle);
                let input = StoreInput {
                    stmt: *id,
                    point,
                    obj_val: &obj_val,
                    lane,
                    val: &val,
                };
                self.apply_store(input, state, acc);
            }
            Stmt::Print { exprs, .. } => {
                for e in exprs {
                    self.eval_expr(e, state, acc, oracle);
                }
            }
            Stmt::Expr { expr, .. } => {
                self.eval_expr(expr, state, acc, oracle);
            }
            Stmt::Return { value, id, .. } => {
                let val = match value {
                    Some(e) => self.eval_expr(e, state, acc, oracle),
                    None => ExprVal::scalar(),
                };
                // O5 scratch: the per-return value record — the reach
                // evidence (joined monotonically across re-solves).
                acc.return_allocs
                    .entry(*id)
                    .or_default()
                    .extend(val.allocs.iter().copied());
                let effect = self.derive_ret(&val, state);
                acc.ret = RetEffect::join(&acc.ret, &effect);
                // Card P3e: the returned closure's escaped faces join
                // the summary transport — the caller reads them at the
                // call, the mirror of the `RetEffect` itself.
                for (key, face) in &val.closure_faces {
                    let slot = acc.ret_closure_faces.entry(key.clone()).or_default();
                    slot.join(face);
                }
            }
            // The diversions and blocks ride the CFG's edges; their
            // bodies are separate statements with their own points.
            Stmt::Do { .. } | Stmt::While { .. } | Stmt::If { .. } | Stmt::Break { .. } => {}
        }
    }

    /// The `obj[key] = value` transfer: the displaced set, the
    /// strong/weak slot update, and the value's move.
    fn apply_store(&self, input: StoreInput<'_>, state: &mut EnvState, acc: &mut Acc) {
        let StoreInput {
            stmt,
            point,
            obj_val,
            lane,
            val,
        } = input;
        // The displaced set: everything the store's may-aliasing
        // slots currently hold.
        let mut displaced: BTreeSet<AllocId> = BTreeSet::new();
        for a in &obj_val.allocs {
            let keys: Vec<(AllocId, SlotLane)> = state
                .slots
                .keys()
                .filter(|(alloc, l)| alloc == a && l.may_alias(&lane))
                .cloned()
                .collect();
            for k in keys {
                if let Some(slot) = state.slots.get(&k) {
                    displaced.extend(slot.allocs.iter().copied());
                }
            }
        }
        // Fresh vs borrowed: an allocation no tracked cell borrows
        // and no outside world borrows is fresh-unborrowed.
        let borrowed: BTreeSet<AllocId> = state
            .cells
            .values()
            .flat_map(|c| c.allocs.iter().copied())
            .chain(state.externally_borrowed.iter().copied())
            .collect();
        let includes_fresh_unborrowed = displaced.iter().any(|x| !borrowed.contains(x));

        // O3b: the per-store record — captured BEFORE the slot update
        // below mutates `state.slots` (the pre-store faces; the exit
        // views are already too late). The doomed closure walks the
        // pre-store slots down from the known displaced rows; the
        // blind face names the slots the store replaces at runtime
        // whose contents the model has never seen (the strong-store
        // lane is enumerable; a dynamic lane aliases anything, so the
        // blind face stays empty there and the known contents carry
        // the record).
        if !obj_val.allocs.is_empty() {
            // The blind face exists only where the runtime can actually
            // reclaim: a store whose value carries no row lands on the
            // scalar/any lanes (`alm_tbl_set`/`alm_tbl_set_any` —
            // BorrowedHandle, no reclaim), so its absent slot's
            // occupant is a scalar no keep can spare.
            let mut blind_slots: BTreeSet<(AllocId, SlotLane)> = BTreeSet::new();
            if !val.allocs.is_empty() && !matches!(lane, SlotLane::Dyn(_)) {
                // A constant-lane store replaces exactly `(a, lane)` at
                // runtime — an absent slot is the model's blind spot.
                for a in &obj_val.allocs {
                    if !state.slots.contains_key(&(*a, lane.clone())) {
                        blind_slots.insert((*a, lane.clone()));
                    }
                }
            }
            let mut doomed: BTreeSet<AllocId> = displaced.clone();
            let mut queue: Vec<AllocId> = displaced.iter().copied().collect();
            while let Some(a) = queue.pop() {
                for ((alloc, _), sv) in &state.slots {
                    if *alloc != a {
                        continue;
                    }
                    for b in &sv.allocs {
                        if doomed.insert(*b) {
                            queue.push(*b);
                        }
                    }
                }
            }
            let obj_source = obj_val
                .source_cell
                .map(|cell| self.arena.cell_key(cell))
                .and_then(|key| match key {
                    CellKey::Binding(key) => Some(key.clone()),
                    _ => None,
                });
            let event = StoreEvent {
                pre_point: point,
                displaced_allocs: displaced.clone(),
                doomed,
                blind_slots,
                obj_source,
                dyn_lane: matches!(lane, SlotLane::Dyn(_)),
                param_routed: obj_val
                    .source_cell
                    .is_some_and(|cell| self.param_cells.contains_key(&cell)),
                rhs_source: val
                    .source_cell
                    .map(|cell| self.arena.cell_key(cell))
                    .and_then(|key| match key {
                        CellKey::Binding(key) => Some(key.clone()),
                        _ => None,
                    }),
            };
            match acc.store_events.entry(stmt) {
                std::collections::btree_map::Entry::Occupied(mut slot) => {
                    slot.get_mut().join(&event);
                }
                std::collections::btree_map::Entry::Vacant(slot) => {
                    slot.insert(event);
                }
            }
        }

        // Strong vs weak (Gemini's rule): a strong update replaces
        // the slot only for a singleton non-summary allocation at a
        // constant lane.
        let strong = match (obj_val.allocs.len(), obj_val.allocs.iter().next()) {
            (1, Some(a)) => !self.summary_allocs.contains(a) && !matches!(lane, SlotLane::Dyn(_)),
            _ => false,
        };
        if strong {
            let a = obj_val.allocs.iter().next().expect("singleton");
            state.slots.insert(
                (*a, lane.clone()),
                SlotVal {
                    allocs: val.allocs.clone(),
                    displaced_by: BTreeSet::from([point]),
                },
            );
            // O4a: the instance's own stores house their rows (the
            // lowerer sees these; no release fires for them).
            self.housed_own
                .borrow_mut()
                .extend(val.allocs.iter().map(|x| x.site_index()));
        } else {
            for a in &obj_val.allocs {
                let entry = state.slots.entry((*a, lane.clone())).or_default();
                entry.allocs.extend(val.allocs.iter().copied());
                entry.displaced_by.insert(point);
                // The weak update also reaches every existing
                // may-aliasing lane of the same allocation.
                let keys: Vec<(AllocId, SlotLane)> = state
                    .slots
                    .keys()
                    .filter(|(alloc, l)| *alloc == *a && l.may_alias(&lane) && *l != lane)
                    .cloned()
                    .collect();
                for k in keys {
                    let other = state.slots.entry(k).or_default();
                    other.allocs.extend(val.allocs.iter().copied());
                    other.displaced_by.insert(point);
                }
            }
        }

        // The value's move: housing an Owned row moves its source.
        if let OwnState::Owned = val.own
            && let Some(src) = val.source_cell
        {
            let param_index = self.param_cells.get(&src).copied();
            self.move_source(src, state, acc);
            // The param-move summary: the row moved into a slot.
            if let Some(param) = param_index {
                let into_param = obj_val
                    .source_cell
                    .and_then(|c| self.param_cells.get(&c).copied());
                let into_lane = match &lane {
                    SlotLane::Dyn(_) => None,
                    const_lane => Some(const_lane.clone()),
                };
                acc.param_effects
                    .entry(param)
                    .or_default()
                    .moved
                    .insert(MovedEffect {
                        into_param,
                        into_lane,
                    });
            }
        }

        // The displacement records: cross-boundary only — a store
        // through a parameter or through a captured alias.
        //
        // O2 (C-6): the store's displaced SLOTS ride the output
        // regardless — the still-housed predicate reads them at the
        // exits (the in-state `displaced_by` is reset by a later
        // strong replace and never set by the routed entry seeds).
        if !displaced.is_empty() {
            for a in &obj_val.allocs {
                acc.displaced_slots.insert((*a, lane.clone()));
            }
            if !strong {
                for a in &obj_val.allocs {
                    let keys: Vec<(AllocId, SlotLane)> = state
                        .slots
                        .keys()
                        .filter(|(alloc, l)| *alloc == *a && l.may_alias(&lane) && *l != lane)
                        .cloned()
                        .collect();
                    for k in keys {
                        acc.displaced_slots.insert(k);
                    }
                }
            }
        }
        if displaced.is_empty() {
            return;
        }
        let site = DisplaceSite {
            stmt,
            lane: lane.clone(),
            displaced_allocs: displaced.clone(),
            stored_allocs: val.allocs.clone(),
            strong,
            includes_fresh_unborrowed,
            is_conditional: self.conditional.contains(&stmt),
        };
        if let Some(src) = obj_val.source_cell
            && let Some(param) = self.param_cells.get(&src)
        {
            acc.param_effects
                .entry(*param)
                .or_default()
                .displaced
                .insert(site.clone());
        }
        if let OwnState::Borrowed(sources) = &obj_val.own {
            let mut keyed: BTreeMap<BindingKey, DisplaceSite> = BTreeMap::new();
            for source in sources {
                if let BorrowSource::Upval { key, .. } = source {
                    keyed.entry(key.clone()).or_insert_with(|| site.clone());
                }
            }
            for (key, s) in keyed {
                if self.owned_keys.contains(&key) {
                    acc.upval_displaced.entry(key).or_default().insert(s);
                } else {
                    acc.foreign_upval_displaced
                        .entry(key)
                        .or_default()
                        .insert(s);
                }
            }
        }
    }

    /// Moves a source cell's ownership away (the moved law's state
    /// face): an `Owned` cell becomes `Moved`; a borrower stays a
    /// borrower; an already-moved cell stays moved.
    fn move_source(&self, src: CellId, state: &mut EnvState, _acc: &mut Acc) {
        if let Some(cell) = state.cells.get_mut(&src)
            && let OwnState::Owned = cell.own
        {
            cell.own = OwnState::Moved;
        }
    }

    /// Evaluates an expression bottom-up in Lua's order, threading
    /// the state's mutations (ctor entry moves, call effects) through
    /// `state` and the derived effects through `acc`.
    fn eval_expr(
        &self,
        expr: &Expr,
        state: &mut EnvState,
        acc: &mut Acc,
        oracle: &dyn CalleeOracle,
    ) -> ExprVal {
        match expr {
            Expr::Integer { .. }
            | Expr::Float { .. }
            | Expr::Boolean { .. }
            | Expr::String { .. }
            | Expr::Nil { .. }
            | Expr::SysAllocCount { .. }
            | Expr::SysExecCount { .. }
            | Expr::FfiModule { .. }
            | Expr::AsyncModule { .. } => ExprVal::scalar(),
            Expr::Identifier { id, .. } => self.eval_identifier(*id, state),
            Expr::TableCtor { entries, id, .. } => self.eval_ctor(entries, *id, state, acc, oracle),
            Expr::Field { obj, name, .. } => {
                let base = self.eval_expr(obj, state, acc, oracle);
                self.eval_slot_read(base, SlotLane::ConstStr(Arc::from(name.as_str())), state)
            }
            Expr::Index { obj, key, .. } => {
                let base = self.eval_expr(obj, state, acc, oracle);
                let lane = self.eval_key_lane(key, state, acc, oracle);
                self.eval_slot_read(base, lane, state)
            }
            Expr::UnaryOp { op, expr, .. } => match op {
                // `#t` reads through the base; the value itself is a
                // scalar (the length), not the row.
                UnOp::Len => {
                    self.eval_expr(expr, state, acc, oracle);
                    ExprVal::scalar()
                }
                _ => {
                    self.eval_expr(expr, state, acc, oracle);
                    ExprVal::scalar()
                }
            },
            Expr::BinaryOp {
                op, left, right, ..
            } => match op {
                BinOp::And | BinOp::Or => {
                    // The fork-and-join: the right operand evaluates
                    // on a clone of the post-left state; the paths
                    // join.
                    let left = self.eval_expr(left, state, acc, oracle);
                    let mut rhs_state = state.clone();
                    let right = self.eval_expr(right, &mut rhs_state, acc, oracle);
                    state.join(&rhs_state);
                    ExprVal::join(&left, &right)
                }
                _ => {
                    self.eval_expr(left, state, acc, oracle);
                    self.eval_expr(right, state, acc, oracle);
                    ExprVal::scalar()
                }
            },
            Expr::Function { id, .. } => {
                // The creation: snapshot the captured cells from THIS
                // instance's state — this instance is the creator.
                // Card P3e: the creation ALSO stamps the closure value
                // with its escaped faces (the captured cells' states),
                // so a storing frame downstream can derive the
                // escape-direction keep.
                let mut closure_faces: BTreeMap<BindingKey, CellVal> = BTreeMap::new();
                if let Some(captures) = self.creation_captures.get(id) {
                    let borrowed_all: BTreeSet<AllocId> = state
                        .cells
                        .values()
                        .flat_map(|c| c.allocs.iter().copied())
                        .chain(state.externally_borrowed.iter().copied())
                        .collect();
                    let mut snap = BTreeMap::new();
                    for key in captures.values() {
                        let Some(cell) = self.arena.cell_id(&CellKey::Binding(key.clone())) else {
                            continue;
                        };
                        let val = state.cells.get(&cell).cloned().unwrap_or_default();
                        let mut slots = BTreeMap::new();
                        for a in &val.allocs {
                            let keys: Vec<(AllocId, SlotLane)> = state
                                .slots
                                .keys()
                                .filter(|(alloc, _)| alloc == a)
                                .cloned()
                                .collect();
                            for k in keys {
                                if let Some(slot) = state.slots.get(&k) {
                                    slots.insert(k, slot.clone());
                                }
                            }
                        }
                        // The allocations the creator's OTHER cells
                        // borrow: the callee must not mistake them
                        // for fresh rows.
                        let mut borrowed: BTreeSet<AllocId> = borrowed_all.clone();
                        for x in &val.allocs {
                            borrowed.remove(x);
                        }
                        snap.insert(
                            key.clone(),
                            UpvalSeed {
                                val,
                                slots,
                                borrowed,
                            },
                        );
                    }
                    if !snap.is_empty() {
                        let entry = acc.snapshots.entry(*id).or_default();
                        for (key, seed) in snap {
                            entry.entry(key).or_default().join(&seed);
                        }
                    }
                    // Card P3e: the escaped faces — a captured cell
                    // whose state names rows, a borrow, or its own
                    // nested faces rides the closure value (the
                    // creator's state at the creation; a captured
                    // closure's own faces ride inside its cell value,
                    // so a closure capturing a closure transports
                    // transitively).
                    for cap_key in captures.values() {
                        let Some(cell) = self.arena.cell_id(&CellKey::Binding(cap_key.clone()))
                        else {
                            continue;
                        };
                        let cval = state.cells.get(&cell).cloned().unwrap_or_default();
                        if cval.allocs.is_empty()
                            && !matches!(cval.own, OwnState::Borrowed(_))
                            && cval.closure_faces.is_empty()
                        {
                            continue;
                        }
                        let slot = closure_faces.entry(cap_key.clone()).or_default();
                        slot.join(&cval);
                    }
                }
                ExprVal {
                    own: OwnState::Uninit,
                    allocs: BTreeSet::new(),
                    source_cell: None,
                    closure_faces,
                }
            }
            Expr::Call { callee, args, id } => {
                self.eval_expr(callee, state, acc, oracle);
                let mut arg_vals = Vec::with_capacity(args.len());
                for a in args {
                    arg_vals.push(self.eval_expr(a, state, acc, oracle));
                }
                // O3b: the pre-call slot map — the caller's exact slot
                // tree at this call's evaluation. The ancestor walk
                // expands a callee's doomed set through it (the same
                // state the oracle seeds the callee's entry from).
                // Joined monotonically across re-solves.
                let entry = acc.call_slots.entry(*id).or_default();
                for (k, v) in &state.slots {
                    let slot = entry.entry(k.clone()).or_default();
                    slot.join(v);
                }
                let effects = oracle.effects_for(*id, &arg_vals, state);
                self.apply_call_effects(&effects, &arg_vals, state, acc);
                if matches!(effects.ret, RetEffect::Fresh(_)) {
                    // O2: the fresh rows the caller received — the
                    // allocs its cells may own.
                    acc.fresh_allocs.extend(effects.ret_allocs.iter().copied());
                }
                ExprVal {
                    own: effects.ret.own_state(),
                    allocs: effects.ret_allocs.clone(),
                    source_cell: None,
                    // Card P3e: the callee's ret faces ride the value —
                    // the caller's binding carries them to its stores.
                    closure_faces: effects.ret_closure_faces.clone(),
                }
            }
        }
    }

    /// A name read: a body binding resolves to its cell; a capture
    /// resolves through the creator's snapshot — and never moves the
    /// upvalue.
    fn eval_identifier(&self, id: NodeId, state: &EnvState) -> ExprVal {
        let Some(key) = self.ref_keys.get(&id) else {
            return ExprVal::scalar();
        };
        let Some(cell) = self.arena.cell_id(&CellKey::Binding(key.clone())) else {
            return ExprVal::scalar();
        };
        if !self.owned_keys.contains(key) {
            // A capture: the value rides the creator's snapshot (the
            // driver seeds it into the entry), and the read is a
            // borrow — the upvalue itself is never moved (Gemini's
            // Identifier rule).
            let val = state.cells.get(&cell).cloned().unwrap_or_default();
            let mut sources = BTreeSet::new();
            sources.insert(BorrowSource::Upval {
                creator: self.instance,
                key: key.clone(),
            });
            return ExprVal {
                own: OwnState::Borrowed(sources),
                allocs: val.allocs.clone(),
                source_cell: None,
                // Card P3e: a captured closure's own faces ride the
                // snapshot's cell value (the transitive transport).
                closure_faces: val.closure_faces.clone(),
            };
        }
        let val = state.cells.get(&cell).cloned().unwrap_or_default();
        // O4a: the moved-read face — the read-time state of the
        // binding cell itself. Only a definite `Moved` refuses (the
        // card's measured predicate; a `MaybeMoved` read refuses only
        // with an upvalue alias on a reaching path — the reconcile's
        // existing vocabulary owns that class).
        if matches!(val.own, OwnState::Moved)
            && let Some(stmt) = *self.cur_stmt.borrow()
        {
            self.moved_reads
                .borrow_mut()
                .entry(stmt)
                .or_default()
                .insert(key.clone());
        }
        ExprVal {
            own: val.own,
            allocs: val.allocs.clone(),
            source_cell: Some(cell),
            closure_faces: val.closure_faces.clone(),
        }
    }

    /// A table constructor: one allocation, its entries evaluated
    /// left-to-right (a table-valued entry moves its source and is
    /// housed into the entry's lane), the ctor value `Owned`.
    fn eval_ctor(
        &self,
        entries: &[(CtorKey, Expr)],
        id: NodeId,
        state: &mut EnvState,
        acc: &mut Acc,
        oracle: &dyn CalleeOracle,
    ) -> ExprVal {
        let Some(alloc) = self.ctor_alloc(id) else {
            // An untracked ctor (no site fact): evaluate for the
            // effects, yield a scalar — conservative, never wrong in
            // the facts the legacy owns.
            for (_, e) in entries {
                self.eval_expr(e, state, acc, oracle);
            }
            return ExprVal::scalar();
        };
        for (key, e) in entries {
            let val = self.eval_expr(e, state, acc, oracle);
            let lane = match key {
                CtorKey::Const { slot, .. } => SlotLane::ConstInt(*slot),
                CtorKey::Str(n) => SlotLane::ConstStr(Arc::from(n.as_str())),
                CtorKey::Expr(k) => match self.index_key_lanes.get(&k.id()) {
                    Some(crate::shape::facts::KeyLane::Str) => {
                        SlotLane::Dyn(crate::shape::facts::KeyLane::Str)
                    }
                    _ => SlotLane::Dyn(crate::shape::facts::KeyLane::Int),
                },
            };
            if let OwnState::Owned = val.own
                && let Some(src) = val.source_cell
            {
                self.move_source(src, state, acc);
            }
            if !val.allocs.is_empty() {
                let entry = state.slots.entry((alloc, lane)).or_default();
                entry.allocs.extend(val.allocs.iter().copied());
                // O4a: the ctor's own entry housing (the same
                // no-release class as the instance's own stores).
                self.housed_own
                    .borrow_mut()
                    .extend(val.allocs.iter().map(|x| x.site_index()));
            }
        }
        let mut allocs = BTreeSet::new();
        allocs.insert(alloc);
        ExprVal {
            own: OwnState::Owned,
            allocs,
            source_cell: None,
            closure_faces: BTreeMap::new(),
        }
    }

    /// A slot read through `base`: borrows whatever the may-aliasing
    /// slots hold, plus the borrow sources naming them.
    fn eval_slot_read(&self, base: ExprVal, lane: SlotLane, state: &EnvState) -> ExprVal {
        let mut allocs = BTreeSet::new();
        let mut sources = BTreeSet::new();
        for a in &base.allocs {
            sources.insert(BorrowSource::Slot {
                alloc: *a,
                lane: lane.clone(),
            });
            for ((alloc, l), slot) in &state.slots {
                if *alloc == *a && l.may_alias(&lane) {
                    allocs.extend(slot.allocs.iter().copied());
                }
            }
        }
        // O4a: the released-housing read face — a read whose loaded
        // rows a scalar write already released (the lowerer's
        // detached-free class), recorded as owner binding → housing
        // binding.
        {
            let released = self.released.borrow();
            let mut hits = Vec::new();
            for a in &allocs {
                if let Some(owner) = released.get(&a.site_index()) {
                    let base = base
                        .source_cell
                        .and_then(|c| match self.arena.cell_key(c) {
                            CellKey::Binding(k) => Some(k.clone()),
                            _ => None,
                        })
                        .unwrap_or_else(|| owner.clone());
                    hits.push((owner.clone(), base));
                }
            }
            drop(released);
            if !hits.is_empty()
                && let Some(stmt) = *self.cur_stmt.borrow()
            {
                self.released_reads
                    .borrow_mut()
                    .entry(stmt)
                    .or_default()
                    .extend(hits);
            }
        }
        ExprVal {
            own: OwnState::Borrowed(sources),
            allocs,
            source_cell: None,
            closure_faces: BTreeMap::new(),
        }
    }

    fn eval_key_lane(
        &self,
        key: &Expr,
        state: &mut EnvState,
        acc: &mut Acc,
        oracle: &dyn CalleeOracle,
    ) -> SlotLane {
        self.eval_expr(key, state, acc, oracle);
        if let Expr::String { value, .. } = key {
            return SlotLane::ConstStr(Arc::from(value.as_str()));
        }
        if let Some(v) = const_key_value(key, self.index_base) {
            return SlotLane::ConstInt(v);
        }
        match self.index_key_lanes.get(&key.id()) {
            Some(crate::shape::facts::KeyLane::Str) => {
                SlotLane::Dyn(crate::shape::facts::KeyLane::Str)
            }
            _ => SlotLane::Dyn(crate::shape::facts::KeyLane::Int),
        }
    }

    fn eval_store_lane(
        &self,
        key: &Expr,
        state: &mut EnvState,
        acc: &mut Acc,
        oracle: &dyn CalleeOracle,
    ) -> SlotLane {
        self.eval_key_lane(key, state, acc, oracle)
    }

    /// The ctor's allocation — the shared Origin Separation Law-legal
    /// lookup (`own::ctor_alloc_of`). Bare `usize` site indexes never
    /// leave this boundary.
    fn ctor_alloc(&self, id: NodeId) -> Option<AllocId> {
        super::own::ctor_alloc_of(self.sites, self.origins, id)
    }

    /// Applies a call's joined effects to the caller's state.
    fn apply_call_effects(
        &self,
        effects: &CallEffects,
        arg_vals: &[ExprVal],
        state: &mut EnvState,
        acc: &mut Acc,
    ) {
        // O6 (the alias-call un-blinding): the callee's exit slot
        // contents for the Fresh rows it returned inherit the
        // caller's slot map — the housing gap's heal. The rows are
        // fresh (no caller-side prior contents), so the callee's
        // exit map is the definitive one; the join is the monotone
        // vocabulary across re-solves.
        if matches!(effects.ret, RetEffect::Fresh(_)) {
            for ((alloc, lane), sv) in &effects.exit_slots {
                let slot = state.slots.entry((*alloc, lane.clone())).or_default();
                slot.join(sv);
            }
        }
        for (i, effect) in effects.param_effects.iter().enumerate() {
            // O2 (C-6): the callee's displaced slots displace the
            // CALLER's borrowers' housing — record them (the caller's
            // own solve sees no store; the displacement rode the call).
            for site in &effect.displaced {
                if let Some(arg) = arg_vals.get(i) {
                    for a in &arg.allocs {
                        acc.displaced_slots.insert(((*a), site.lane.clone()));
                    }
                }
            }
            // A moved parameter: the caller's argument cell dies and
            // the row lands in the receiving slot.
            for moved in &effect.moved {
                if let Some(arg) = arg_vals.get(i)
                    && let Some(src) = arg.source_cell
                {
                    self.move_source(src, state, acc);
                }
                if let Some(into_param) = moved.into_param
                    && let Some(receiver) = arg_vals.get(into_param)
                {
                    for a in &receiver.allocs {
                        match &moved.into_lane {
                            Some(lane) => {
                                let slot = state.slots.entry((*a, lane.clone())).or_default();
                                slot.allocs.extend(arg_vals[i].allocs.iter().copied());
                            }
                            None => {
                                let keys: Vec<(AllocId, SlotLane)> = state
                                    .slots
                                    .keys()
                                    .filter(|(alloc, _)| receiver.allocs.contains(alloc))
                                    .cloned()
                                    .collect();
                                for k in keys {
                                    let slot = state.slots.entry(k).or_default();
                                    slot.allocs.extend(arg_vals[i].allocs.iter().copied());
                                }
                            }
                        }
                    }
                }
            }
            // A displaced parameter: O3's keep derivation reads the
            // sites from the summary; the caller's own slot state
            // already reflects its own stores.
        }
        // The upvalue displacements whose keys this instance owns
        // apply right here; the rest ride back to the driver.
        for (key, sites) in &effects.upval_displaced {
            if self.owned_keys.contains(key) {
                for site in sites {
                    // The slot's new content replaces (strong) or
                    // joins (weak) at this instance's own slots.
                    let stored = site.stored_allocs.clone();
                    let lane = site.lane.clone();
                    // The displaced slots belong to the allocations
                    // the captured cell points to — read them from
                    // the cell the key names.
                    if let Some(cell) = self.arena.cell_id(&CellKey::Binding(key.clone()))
                        && let Some(val) = state.cells.get(&cell)
                    {
                        for a in val.allocs.clone() {
                            // O2 (C-6): the applied displacement
                            // records its slot — the caller's own
                            // solve sees no store, but its borrower's
                            // row just left this slot.
                            acc.displaced_slots.insert((a, lane.clone()));
                            if site.strong {
                                state.slots.insert(
                                    (a, lane.clone()),
                                    SlotVal {
                                        allocs: stored.clone(),
                                        displaced_by: BTreeSet::new(),
                                    },
                                );
                            } else {
                                let slot = state.slots.entry((a, lane.clone())).or_default();
                                slot.allocs.extend(stored.iter().copied());
                            }
                        }
                    }
                }
            } else {
                acc.foreign_upval_displaced
                    .entry(key.clone())
                    .or_default()
                    .extend(sites.iter().cloned());
            }
        }
    }

    /// The return statement's effect, from the value's expression
    /// result.
    fn derive_ret(&self, val: &ExprVal, state: &EnvState) -> RetEffect {
        if val.allocs.is_empty() {
            return RetEffect::NonTable;
        }
        if let Some(src) = val.source_cell
            && let Some(param) = self.param_cells.get(&src)
        {
            return RetEffect::AliasOfParam(*param);
        }
        if let OwnState::Borrowed(sources) = &val.own {
            for source in sources {
                match source {
                    BorrowSource::Upval { key, .. } => return RetEffect::AliasOfUpval(key.clone()),
                    BorrowSource::Slot { alloc, lane } => {
                        if let Some(param) = self.param_of_alloc(alloc, state) {
                            return RetEffect::BorrowOfParamSlot {
                                param,
                                lane: lane.clone(),
                            };
                        }
                    }
                    BorrowSource::Param(_) => {}
                }
            }
        }
        // An alias of a parameter without the cell: the value's
        // allocations are exactly one parameter's.
        for (cell, param) in &self.param_cells {
            if let Some(cval) = state.cells.get(cell)
                && !cval.allocs.is_empty()
                && cval.allocs == val.allocs
            {
                return RetEffect::AliasOfParam(*param);
            }
        }
        if val.allocs.iter().all(|a| self.local_allocs.contains(a)) {
            let fresh: BTreeSet<AllocId> = val.allocs.clone();
            return RetEffect::Fresh(fresh);
        }
        RetEffect::Unknown
    }

    /// Which parameter's entry allocations name this allocation, if
    /// any — read off the current state's parameter cells.
    fn param_of_alloc(&self, alloc: &AllocId, state: &EnvState) -> Option<usize> {
        self.param_cells.iter().find_map(|(cell, param)| {
            let cval = state.cells.get(cell)?;
            cval.allocs.contains(alloc).then_some(*param)
        })
    }

    /// Assembles the outcome: the exit state's per-binding views and
    /// the summary the accumulator joins into. Records the bindings' joined state at a reachable point (O2's
    /// suppression evidence). Joins monotonically: a re-derivation of
    /// the same point may carry a larger state, and the converged
    /// view is what the builder reads.
    fn record_point_state(&self, point: PointId, state: &PointState, acc: &mut Acc) {
        let PointState::Reachable(env) = state else {
            return;
        };
        let entry = acc.point_states.entry(point).or_default();
        for (cell, val) in &env.cells {
            if let CellKey::Binding(key) = self.arena.cell_key(*cell) {
                let slot = entry.entry(key.clone()).or_default();
                slot.join(val);
            }
        }
        // O5 scratch: the slot map at the diverting edges (the
        // tree-closure evidence), joined monotonically across
        // re-solves.
        if let PointKey::Before(s) = self.arena.point_key(point)
            && matches!(
                self.stmts.get(s),
                Some(Stmt::Return { .. } | Stmt::Break { .. })
            )
        {
            let slots = acc.edge_slots.entry(*s).or_default();
            for (k, sv) in &env.slots {
                let slot = slots.entry(k.clone()).or_default();
                slot.join(sv);
            }
        }
    }

    fn assemble(&self, exit: PointId, out_state: &[PointState], acc: Acc) -> SolveOutput {
        let exit_state = match &out_state[exit.raw() as usize] {
            PointState::Reachable(state) => Some(state.clone()),
            PointState::Bottom => None,
        };
        let mut output = SolveOutput::default();
        if let Some(state) = &exit_state {
            for id in self.arena.cell_ids() {
                if let CellKey::Binding(key) = self.arena.cell_key(id)
                    && let Some(val) = state.cells.get(&id)
                {
                    output.exit_states.insert(key.clone(), val.own.clone());
                    output.exit_allocs.insert(key.clone(), val.allocs.clone());
                }
            }
        }
        let mut param_vec = vec![ParamEffect::default(); self.param_keys.len()];
        for (i, effect) in acc.param_effects {
            if let Some(slot) = param_vec.get_mut(i) {
                *slot = effect;
            }
        }
        // O4a: the read-policy faces, mapped to lines (the exact
        // binding keys ride — the builder's refusal derivation asserts
        // against the solve's own arena with them).
        let mut moved = Vec::new();
        for (stmt, keys) in self.moved_reads.borrow().iter() {
            let line = self.stmts.get(stmt).map(|s| s.loc().line).unwrap_or(0);
            for key in keys {
                moved.push((line, key.clone()));
            }
        }
        moved.sort();
        moved.dedup();
        let mut released = Vec::new();
        for (stmt, hits) in self.released_reads.borrow().iter() {
            let line = self.stmts.get(stmt).map(|s| s.loc().line).unwrap_or(0);
            for (owner, base) in hits {
                released.push((line, owner.clone(), base.clone()));
            }
        }
        released.sort();
        released.dedup();
        output.moved_reads = moved;
        output.released_reads = released;
        output.exit_state = exit_state;
        output.summary = InstanceSummary {
            param_effects: param_vec,
            upval_effects: acc.upval_displaced,
            ret: acc.ret,
            ret_closure_faces: acc.ret_closure_faces,
        };
        output.foreign_upval_displaced = acc.foreign_upval_displaced;
        output.snapshots = acc.snapshots;
        output.point_states = acc.point_states;
        output.writes = acc.writes;
        output.rebind_suppressions = acc.rebind_suppressions;
        output.mixed_rebinds = acc.mixed_rebinds;
        output.displaced_slots = acc.displaced_slots;
        output.fresh_allocs = acc.fresh_allocs;
        output.capture_displaced = acc.capture_displaced;
        output.store_events = acc.store_events;
        output.call_slots = acc.call_slots;
        output.return_allocs = acc.return_allocs;
        output.edge_slots = acc.edge_slots;
        output
    }
}
