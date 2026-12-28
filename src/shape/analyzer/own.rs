// lint silent without a single `#[allow]`.

use super::BindingKey;
use crate::ast::NodeId;
use crate::shape::facts::{InstanceId, InstanceInfo, KeyLane};
use std::collections::BTreeMap;
use std::sync::Arc;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AllocId(u32);

impl AllocId {
    pub fn from_site(site: usize) -> AllocId {
        AllocId(u32::try_from(site).expect("AllocId overflow"))
    }

    pub const fn raw(self) -> u32 {
        self.0
    }

    pub fn site_index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CellId(u32);

impl CellId {
    pub const fn raw(self) -> u32 {
        self.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PointId(u32);

impl PointId {
    pub const fn raw(self) -> u32 {
        self.0
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SlotLane {
    ConstInt(i64),
    ConstStr(Arc<str>),
    Dyn(KeyLane),
}

impl SlotLane {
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

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CellKey {
    Binding(BindingKey),
    Temp(NodeId),
    Slot { alloc: AllocId, lane: SlotLane },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ArmTag {
    Then,
    Else,
    LoopBody,
    DoBlock,
    FnBody(usize),
}

impl ArmTag {
    pub fn to_u8(self) -> u8 {
        match self {
            ArmTag::Then | ArmTag::LoopBody | ArmTag::DoBlock => 0,
            ArmTag::Else => 1,
            ArmTag::FnBody(idx) => 2 + idx as u8,
        }
    }
}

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

    pub fn intern_cell(&mut self, key: CellKey) -> CellId {
        if let Some(&id) = self.cells.get(&key) {
            return id;
        }
        let id = CellId(u32::try_from(self.cell_keys.len()).expect("CellId overflow"));
        self.cell_keys.push(key.clone());
        self.cells.insert(key, id);
        id
    }

    pub fn intern_point(&mut self, key: PointKey) -> PointId {
        if let Some(&id) = self.points.get(&key) {
            return id;
        }
        let id = PointId(u32::try_from(self.point_keys.len()).expect("PointId overflow"));
        self.point_keys.push(key);
        self.points.insert(key, id);
        id
    }

    pub fn cell_key(&self, id: CellId) -> &CellKey {
        &self.cell_keys[id.raw() as usize]
    }

    pub fn point_key(&self, id: PointId) -> &PointKey {
        &self.point_keys[id.raw() as usize]
    }

    pub fn point_id(&self, key: &PointKey) -> Option<PointId> {
        self.points.get(key).copied()
    }

    pub fn cell_id(&self, key: &CellKey) -> Option<CellId> {
        self.cells.get(key).copied()
    }

    pub fn cell_count(&self) -> usize {
        self.cell_keys.len()
    }

    pub fn point_count(&self) -> usize {
        self.point_keys.len()
    }

    pub fn cell_ids(&self) -> impl Iterator<Item = CellId> + '_ {
        (0..self.cell_keys.len()).map(|raw| CellId(raw as u32))
    }
}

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
