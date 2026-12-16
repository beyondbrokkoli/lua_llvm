// the ownership pass's typed substrate (Card N3): the pass's own
// address space, typed from birth. Every id here is pass-local —
// minted during the walk and interned in a per-InstanceId arena, never
// stored in `ShapeFacts` (the facts.rs header law: no new bare-usize
// fact family may be added there). The ids follow `NodeId`'s own
// discipline: the field is private (construction is the arena's
// alone), `raw()` reads for census and debug, counters fail loud on
// overflow. Nothing here consumes analyzer state yet — the pass cards
// (N4+) light it up; the public exposure is what keeps the dead-code
// lint silent without a single `#[allow]`.

use super::BindingKey;
use crate::ast::{Expr, NodeId, Stmt};
use crate::shape::facts::{InstanceId, InstanceInfo, KeyLane};
use crate::visit::{Visitor, walk_stmts};
use std::collections::BTreeMap;
use std::convert::Infallible;
use std::marker::PhantomData;
use std::sync::Arc;

/// An allocation's identity — the pass-local typed wrapper over the
/// `usize` ctor site index (the `sites` bridge's coordinate space),
/// so a site index and a node id can never compile against each
/// other's maps again.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AllocId(u32);

impl AllocId {
    /// Wraps a ctor site index. Fails loud past `u32` — a compilation
    /// that large is not a corpus, it is a machine problem.
    pub fn from_site(site: usize) -> AllocId {
        AllocId(u32::try_from(site).expect("AllocId overflow"))
    }

    /// The allocation's raw number — for census and debug messages.
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Back to the site index the wrapper was minted from.
    pub fn site_index(self) -> usize {
        self.0 as usize
    }
}

/// A storage cell inside one instance's arena — interned from a
/// `CellKey`, so equality of ids IS equality of keys.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CellId(u32);

impl CellId {
    /// The cell's raw number — for census and debug messages.
    pub const fn raw(self) -> u32 {
        self.0
    }
}

/// A program point inside one instance's arena — interned from a
/// `PointKey`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PointId(u32);

impl PointId {
    /// The point's raw number — for census and debug messages.
    pub const fn raw(self) -> u32 {
        self.0
    }
}

/// A borrow relationship, minted by the derivation machinery — two
/// keeps are two loans, never one number reused.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LoanId(u32);

impl LoanId {
    /// The loan's raw number — for census and debug messages.
    pub const fn raw(self) -> u32 {
        self.0
    }
}

/// The lane a slot's key lives in: a constant int, a constant string,
/// or whatever dynamic lane the store's key resolved to (`KeyLane`'s
/// typed form rides unchanged).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SlotLane {
    ConstInt(i64),
    ConstStr(Arc<str>),
    Dyn(KeyLane),
}

impl SlotLane {
    /// May a read through `self` observe a store through `other`?
    /// A constant aliases only its own value (and the dynamic lane
    /// that covers it); a dynamic key aliases anything in its lane.
    pub fn may_alias(&self, other: &Self) -> bool {
        match (self, other) {
            (SlotLane::ConstInt(a), SlotLane::ConstInt(b)) => a == b,
            (SlotLane::ConstStr(a), SlotLane::ConstStr(b)) => a == b,
            (SlotLane::Dyn(k), lhs) | (lhs, SlotLane::Dyn(k)) => match k {
                KeyLane::Int => matches!(lhs, SlotLane::ConstInt(_) | SlotLane::Dyn(KeyLane::Int)),
                KeyLane::Str => matches!(lhs, SlotLane::ConstStr(_) | SlotLane::Dyn(KeyLane::Str)),
            },
            _ => false,
        }
    }
}

/// The identity of a place the pass tracks — the three forms the
/// residuals name: a binding (depth + name + generation), a desugar
/// temp (its node), or a slot in an allocation at a lane. The Slot
/// form is keyed on the ALLOCATION, not the base expression, so
/// aliased bases (`t[0]`/`u[0]`) unify onto one `CellId`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CellKey {
    Binding(BindingKey),
    Temp(NodeId),
    Slot { alloc: AllocId, lane: SlotLane },
}

/// The typed form of the facts' `(NodeId, u8)` arm index — zero raw
/// `u8` from here on. N1's Ruling A recorded the live tag meanings:
/// 0 = while-body/then/do, 1 = else, 2 = fn, 2 + idx = the multi-fn
/// `LocalDecl` bodies; `FnBody` carries that open-ended tail. Nothing
/// converts the u8 tags in N3 — N4's CFG builder produces these at
/// construction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ArmTag {
    Then,
    Else,
    LoopBody,
    DoBlock,
    FnBody(usize),
}

impl ArmTag {
    /// The legacy `u8` tag the existing `(NodeId, u8)` fact families
    /// key on — N1 Ruling A's recorded meanings (0 = while-body/then/
    /// do, 1 = else, 2 = fn, 2 + idx = the multi-fn `LocalDecl`
    /// bodies). The families stay u8-keyed until the card that touches
    /// them; the walk's scope-exit producers name the typed tag and go
    /// through THIS converter at the family boundary, so this is the
    /// only place the u8 encoding exists. The `2 + idx` add keeps the
    /// pre-converter spelling's exact arithmetic (`2 + idx as u8`).
    pub fn to_u8(self) -> u8 {
        match self {
            ArmTag::Then | ArmTag::LoopBody | ArmTag::DoBlock => 0,
            ArmTag::Else => 1,
            ArmTag::FnBody(idx) => 2 + idx as u8,
        }
    }
}

/// A program point — the ONE typed point space the pass keys its
/// facts on (the successor of the facts' five ad-hoc encodings; the
/// existing `(NodeId, u8)` families stay until a card touches them).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PointKey {
    RootEntry,
    RootExit,
    FnEntry(NodeId),
    FnExit(NodeId),
    Before(NodeId),
    After(NodeId),
    CondExit(NodeId),
    ArmExit { node: NodeId, arm: ArmTag },
}

/// One instance's slice of the pass's address space: the interned
/// cells and points, and the loan counter.
///
/// Fixpoint hygiene: `PointId`s and CFG edges are immutable per
/// instance once built; the pass's fixpoint stores mutable lattice
/// states in `Vec`s indexed by `PointId`, overwriting to monotone
/// convergence — the arena never renumbers.
pub struct OwnArena {
    instance: InstanceId,
    cells: BTreeMap<CellKey, CellId>,
    cell_keys: Vec<CellKey>,
    points: BTreeMap<PointKey, PointId>,
    point_keys: Vec<PointKey>,
    next_loan: u32,
}

impl OwnArena {
    pub fn for_instance(instance: InstanceId) -> Self {
        OwnArena {
            instance,
            cells: BTreeMap::new(),
            cell_keys: Vec::new(),
            points: BTreeMap::new(),
            point_keys: Vec::new(),
            next_loan: 0,
        }
    }

    pub fn instance(&self) -> InstanceId {
        self.instance
    }

    /// Interns a cell: the same key answers the same `CellId` for the
    /// arena's life (idempotent) — this is what unifies aliased
    /// bases onto one cell.
    pub fn intern_cell(&mut self, key: CellKey) -> CellId {
        if let Some(&id) = self.cells.get(&key) {
            return id;
        }
        let id = CellId(u32::try_from(self.cell_keys.len()).expect("CellId overflow"));
        self.cell_keys.push(key.clone());
        self.cells.insert(key, id);
        id
    }

    /// Interns a point: the same key answers the same `PointId`
    /// (idempotent).
    pub fn intern_point(&mut self, key: PointKey) -> PointId {
        if let Some(&id) = self.points.get(&key) {
            return id;
        }
        let id = PointId(u32::try_from(self.point_keys.len()).expect("PointId overflow"));
        self.point_keys.push(key);
        self.points.insert(key, id);
        id
    }

    /// Mints a fresh loan id — fails loud on overflow.
    pub fn mint_loan(&mut self) -> LoanId {
        let id = self.next_loan;
        self.next_loan = self.next_loan.checked_add(1).expect("LoanId overflow");
        LoanId(id)
    }

    /// The key a cell was interned from (out-of-range is a loud index
    /// panic — ids are only minted by this arena).
    pub fn cell_key(&self, id: CellId) -> &CellKey {
        &self.cell_keys[id.raw() as usize]
    }

    /// The key a point was interned from (out-of-range is a loud
    /// index panic — ids are only minted by this arena).
    pub fn point_key(&self, id: PointId) -> &PointKey {
        &self.point_keys[id.raw() as usize]
    }

    /// The `PointId` a key was interned under, if it was — the
    /// solver's read-only lookup (the CFG builder interns first; the
    /// solve never interns).
    pub fn point_id(&self, key: &PointKey) -> Option<PointId> {
        self.points.get(key).copied()
    }

    /// The `CellId` a key was interned under, if it was — the
    /// solver's read-only lookup (the driver pre-interns the body's
    /// bindings; the solve never interns).
    pub fn cell_id(&self, key: &CellKey) -> Option<CellId> {
        self.cells.get(key).copied()
    }

    pub fn cell_count(&self) -> usize {
        self.cell_keys.len()
    }

    pub fn point_count(&self) -> usize {
        self.point_keys.len()
    }

    /// Every cell id the arena has interned, in mint order — the
    /// solver's enumeration (the ids are the arena's own; this is
    /// the arena handing them out, not a caller forging them).
    pub fn cell_ids(&self) -> impl Iterator<Item = CellId> + '_ {
        (0..self.cell_keys.len()).map(|raw| CellId(raw as u32))
    }
}

/// The pass's arenas, one per instance — ROOT included. Ids are
/// disjoint across arenas by construction: each arena numbers from 0.
pub struct OwnUniverse {
    arenas: BTreeMap<InstanceId, OwnArena>,
}

impl OwnUniverse {
    pub fn for_instances(instances: &BTreeMap<InstanceId, InstanceInfo>) -> Self {
        OwnUniverse {
            arenas: instances
                .keys()
                .copied()
                .map(|id| (id, OwnArena::for_instance(id)))
                .collect(),
        }
    }

    pub fn arena(&self, id: InstanceId) -> Option<&OwnArena> {
        self.arenas.get(&id)
    }

    pub fn arena_mut(&mut self, id: InstanceId) -> Option<&mut OwnArena> {
        self.arenas.get_mut(&id)
    }

    pub fn len(&self) -> usize {
        self.arenas.len()
    }

    pub fn is_empty(&self) -> bool {
        self.arenas.is_empty()
    }
}

/// One argument's binding into the callee: which parameter slot, the
/// argument's node, and the `BindingKey` the parameter answers inside
/// the callee's body (generation 0 — the callee's parameter decls are
/// fresh per expansion, exactly `expand_call.rs`'s rule).
#[derive(Debug, Clone)]
pub struct CallArgBinding {
    pub param_index: usize,
    pub arg_node: NodeId,
    pub param_key: BindingKey,
}

/// Collects every call's argument nodes, keyed by the call node — the
/// pass-local census R6 needs (an unread parameter has no `ref_keys`
/// entry; the CALL carries the args, the instance only names them).
pub fn collect_call_args(ast: &[Stmt]) -> BTreeMap<NodeId, Vec<NodeId>> {
    struct CallCollector {
        calls: BTreeMap<NodeId, Vec<NodeId>>,
    }

    impl Visitor for CallCollector {
        type Break = Infallible;

        fn enter_expr(&mut self, expr: &Expr) -> Result<(), Infallible> {
            if let Expr::Call { id, args, .. } = expr {
                self.calls
                    .insert(*id, args.iter().map(|a| a.id()).collect());
            }
            Ok(())
        }
    }

    let mut v = CallCollector {
        calls: BTreeMap::new(),
    };
    let _ = walk_stmts(&mut v, ast);
    v.calls
}

/// Maps a call's argument nodes onto the callee's parameter bindings.
/// Empty for ROOT (`call: None` — the root's params are not entered
/// through a call boundary); otherwise the call's args zip the
/// params in order, and each lands on the `BindingKey`
/// `expand_call.rs` itself declares: the fn body's depth, generation
/// 0. A parameter the call does not supply (or a body that shadows
/// its own parameter) maps exactly the same — the key comes from the
/// callee's params, never from what the body does with them.
pub fn map_call_args(
    instance: &InstanceInfo,
    fn_body_depths: &BTreeMap<NodeId, usize>,
    call_args: &BTreeMap<NodeId, Vec<NodeId>>,
) -> Vec<CallArgBinding> {
    let (Some(call), Some(fn_node)) = (instance.call, instance.fn_node) else {
        return Vec::new();
    };
    let Some(args) = call_args.get(&call) else {
        return Vec::new();
    };
    let depth = fn_body_depths.get(&fn_node).copied().unwrap_or(0);
    args.iter()
        .zip(instance.params.iter())
        .enumerate()
        .map(|(param_index, (arg_node, param))| CallArgBinding {
            param_index,
            arg_node: *arg_node,
            param_key: BindingKey {
                depth,
                name: param.as_str().into(),
                generation: 0,
            },
        })
        .collect()
}

/// The call boundary's summary: the instance, its argument bindings,
/// and the cells the parameter bindings answer (interned in the
/// CALLEE's arena — the params live in the callee).
#[derive(Debug, Clone)]
pub struct CallSummary {
    pub instance: InstanceId,
    pub arg_bindings: Vec<CallArgBinding>,
    pub param_cells: Vec<CellId>,
}

impl CallSummary {
    pub fn from_instance(
        arena: &mut OwnArena,
        instance_id: InstanceId,
        instance: &InstanceInfo,
        fn_body_depths: &BTreeMap<NodeId, usize>,
        call_args: &BTreeMap<NodeId, Vec<NodeId>>,
    ) -> Self {
        let arg_bindings = map_call_args(instance, fn_body_depths, call_args);
        let param_cells = arg_bindings
            .iter()
            .map(|b| arena.intern_cell(CellKey::Binding(b.param_key.clone())))
            .collect();
        CallSummary {
            instance: instance_id,
            arg_bindings,
            param_cells,
        }
    }
}

/// Why a claim dies — the typed kill vocabulary (Card 46's
/// discipline: kills are named at the kill site, never inferred back).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OwnKill {
    Rebound,
    EscapedToClosure,
    DynamicAlias,
    ConditionalMerge,
    Moved,
    OutlivesScope,
}

/// Claim states: `Open` accumulates kills; `Sealed` is a live claim;
/// `Killed` carries the exact kill set. The markers carry `Debug` so
/// the phased claims themselves stay `Debug`/expect-able without
/// bounding the generic impls.
#[derive(Debug)]
pub struct Open;
#[derive(Debug)]
pub struct Sealed;
#[derive(Debug)]
pub struct Killed;

/// A claim on a cell, phased in the type: `Open` seals into `Sealed`
/// only when unkilled — a killed claim is `Killed`, and the type
/// system refuses to mistake one for the other. The states are the
/// MACHINERY's (who may call what when); the lattice's data states
/// stay plain values (the typestate split the pack ruled).
#[derive(Debug, Clone)]
pub struct OwnClaim<S> {
    cell: CellId,
    origin_point: PointId,
    kills: Vec<OwnKill>,
    _state: PhantomData<S>,
}

impl OwnClaim<Open> {
    pub fn new(cell: CellId, origin_point: PointId) -> Self {
        OwnClaim {
            cell,
            origin_point,
            kills: Vec::new(),
            _state: PhantomData,
        }
    }

    pub fn record_kill(&mut self, reason: OwnKill) {
        self.kills.push(reason);
    }

    /// Seals the claim: `Ok` only when nothing killed it — a killed
    /// claim cannot become a live fact, and the kills ride the
    /// `Err` half instead of being dropped.
    pub fn seal(self) -> Result<OwnClaim<Sealed>, OwnClaim<Killed>> {
        let OwnClaim {
            cell,
            origin_point,
            kills,
            ..
        } = self;
        if kills.is_empty() {
            Ok(OwnClaim {
                cell,
                origin_point,
                kills: Vec::new(),
                _state: PhantomData,
            })
        } else {
            Err(OwnClaim {
                cell,
                origin_point,
                kills,
                _state: PhantomData,
            })
        }
    }
}

impl OwnClaim<Sealed> {
    pub fn cell(&self) -> CellId {
        self.cell
    }

    pub fn origin_point(&self) -> PointId {
        self.origin_point
    }
}

impl OwnClaim<Killed> {
    pub fn cell(&self) -> CellId {
        self.cell
    }

    pub fn origin_point(&self) -> PointId {
        self.origin_point
    }

    pub fn kills(&self) -> &[OwnKill] {
        &self.kills
    }
}

/// Displacement states: `PendingDisplace` is claimed-but-unconfirmed;
/// `Displaced` is confirmed against an allocation.
#[derive(Debug)]
pub struct PendingDisplace;
#[derive(Debug)]
pub struct Displaced;

/// A displacement of a slot's content, phased in the type: only a
/// confirmed displacement mints a keep — impossible to keep what was
/// never displaced.
#[derive(Debug, Clone)]
pub struct Displacement<S> {
    slot: CellId,
    at: PointId,
    alloc: Option<AllocId>,
    _state: PhantomData<S>,
}

impl Displacement<PendingDisplace> {
    pub fn at(slot: CellId, at: PointId) -> Self {
        Displacement {
            slot,
            at,
            alloc: None,
            _state: PhantomData,
        }
    }

    /// Confirms the displacement against the allocation the slot's
    /// content came from — the transition `PendingDisplace →
    /// Displaced` is the only road to a keep.
    pub fn confirm_displaced(self, alloc: AllocId) -> Displacement<Displaced> {
        Displacement {
            slot: self.slot,
            at: self.at,
            alloc: Some(alloc),
            _state: PhantomData,
        }
    }
}

impl Displacement<Displaced> {
    /// Mints the keep the displacement owes — a fresh `LoanId` from
    /// the arena, so every keep is a distinct borrow relationship.
    pub fn mint_keep(&self, arena: &mut OwnArena) -> OwnKeep {
        OwnKeep {
            loan: arena.mint_loan(),
            slot: self.slot,
            alloc: self
                .alloc
                .expect("a confirmed displacement carries its alloc"),
            at: self.at,
        }
    }
}

/// A keep the pass records for a displaced slot: which loan, which
/// cell, which allocation, at which point.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OwnKeep {
    pub loan: LoanId,
    pub slot: CellId,
    pub alloc: AllocId,
    pub at: PointId,
}
