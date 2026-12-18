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
use crate::ast::NodeId;
use crate::shape::facts::{InstanceId, InstanceInfo, KeyLane};
use std::collections::BTreeMap;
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
}

impl OwnArena {
    pub fn for_instance(instance: InstanceId) -> Self {
        OwnArena {
            instance,
            cells: BTreeMap::new(),
            cell_keys: Vec::new(),
            points: BTreeMap::new(),
            point_keys: Vec::new(),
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

/// The ctor node's allocation — the Origin Separation Law-legal
/// lookup the solver and the builder share: the site index of the
/// ctor node itself, or of the node it origins from. `origins` is
/// strictly an allocation-producing-node lookup (PF-O1.5-2: the only
/// callers are the solver's `TableCtor` eval and the builder's ctor
/// census, both on `Expr::TableCtor` nodes).
pub fn ctor_alloc_of(
    sites: &BTreeMap<NodeId, usize>,
    origins: &BTreeMap<NodeId, NodeId>,
    id: NodeId,
) -> Option<AllocId> {
    let site = sites.get(&id).copied().or_else(|| {
        let origin = origins.get(&id).copied()?;
        sites.get(&origin).copied()
    })?;
    Some(AllocId::from_site(site))
}
