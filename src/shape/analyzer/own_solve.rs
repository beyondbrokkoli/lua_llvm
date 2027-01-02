use super::BindingKey;
use super::own::{AllocId, CellId, CellKey, OwnArena, PointId, PointKey, SlotLane};
use super::own_cfg::OwnCfg;
use crate::ast::{BinOp, CtorKey, Expr, NodeId, Stmt, UnOp};
use crate::shape::facts::InstanceId;
use crate::shape::helpers::const_key_value;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PointState {
    Bottom,
    Reachable(EnvState),
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct EnvState {
    pub cells: BTreeMap<CellId, CellVal>,
    pub slots: BTreeMap<(AllocId, SlotLane), SlotVal>,
    pub externally_borrowed: BTreeSet<AllocId>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CellVal {
    pub own: OwnState,
    pub allocs: BTreeSet<AllocId>,
    pub closure_faces: BTreeMap<BindingKey, CellVal>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SlotVal {
    pub allocs: BTreeSet<AllocId>,
    pub displaced_by: BTreeSet<PointId>,
}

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
    pub fn uninit() -> OwnState {
        OwnState::Uninit
    }

    pub fn join(a: &OwnState, b: &OwnState) -> OwnState {
        match (a, b) {
            (OwnState::Uninit, x) => x.clone(),
            (x, OwnState::Uninit) => x.clone(),
            (OwnState::MaybeMoved, _) | (_, OwnState::MaybeMoved) => OwnState::MaybeMoved,
            (OwnState::Moved, OwnState::Moved) => OwnState::Moved,
            (OwnState::Moved, _) | (_, OwnState::Moved) => OwnState::MaybeMoved,
            (OwnState::Owned, OwnState::Owned) => OwnState::Owned,
            (OwnState::Borrowed(s1), OwnState::Borrowed(s2)) => {
                let mut joined = s1.clone();
                joined.extend(s2.iter().cloned());
                OwnState::Borrowed(joined)
            }
            (OwnState::Owned, OwnState::Borrowed(_)) | (OwnState::Borrowed(_), OwnState::Owned) => {
                OwnState::MaybeMoved
            }
        }
    }

    pub fn is_use_after_move(&self) -> bool {
        matches!(self, OwnState::Moved | OwnState::MaybeMoved)
    }
}

/// Card 3f: the longest param-relative slot path a borrow source carries.
/// Past it the read keeps only its 1-hop facts (the pre-card answer).
pub(crate) const MAX_SLOT_PATH_HOPS: usize = 8;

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
    /// Card 3f: an n-hop (n >= 2) slot read rooted at `alloc` — the
    /// caller-relative path a nested borrow needs to survive a call
    /// boundary (`t[0][0]` is `SlotPath { alloc: t, lanes: [0, 0] }`).
    /// Composed only from a base that already carries a `Slot`/`SlotPath`
    /// source; the per-hop `Slot` facts stay alongside it unchanged.
    SlotPath {
        alloc: AllocId,
        lanes: Vec<SlotLane>,
    },
}

/// the Stage 2b-2b inline forwarding remap's outcome: the whole-table
/// alias re-anchors through the forwarded param cell; the slot borrow
/// re-anchors through a `Slot` source carrying the forwarded lane
enum ForwardedRet {
    Alias(CellId),
    Slot(AllocId, SlotLane),
    SlotPath(AllocId, Vec<SlotLane>),
}

/// Card 3f: does this call's ret effect borrow a slot(path) of a param whose
/// argument is itself a `Slot`/`SlotPath` read? Then the result's borrow
/// source is the argument's root with the callee's lanes appended (the
/// call-side twin of `eval_slot_read`'s composition — `h(t[0])` against
/// `h(u) return u[0]` roots the result at `t` with `[0, 0]`). An argument
/// that is a whole param/local composes nothing: `forwarded_ret_remap`
/// owns that face.
fn compose_call_borrow(ret: &RetEffect, args: &[ExprVal]) -> Option<BTreeSet<BorrowSource>> {
    let (param, callee_lanes): (usize, &[SlotLane]) = match ret {
        RetEffect::BorrowOfParamSlot { param, lane } => (*param, std::slice::from_ref(lane)),
        RetEffect::BorrowOfParamPath { param, lanes } => (*param, lanes.as_slice()),
        _ => return None,
    };
    let arg = args.get(param)?;
    let OwnState::Borrowed(srcs) = &arg.own else {
        return None;
    };
    let mut composed = BTreeSet::new();
    for src in srcs {
        let (root, mut lanes) = match src {
            BorrowSource::Slot { alloc, lane } => (*alloc, vec![lane.clone()]),
            BorrowSource::SlotPath { alloc, lanes } => (*alloc, lanes.clone()),
            BorrowSource::Upval { .. } | BorrowSource::Param(_) => continue,
        };
        if lanes.len() + callee_lanes.len() > MAX_SLOT_PATH_HOPS {
            continue;
        }
        lanes.extend(callee_lanes.iter().cloned());
        composed.insert(BorrowSource::SlotPath { alloc: root, lanes });
    }
    (!composed.is_empty()).then_some(composed)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExprVal {
    pub own: OwnState,
    pub allocs: BTreeSet<AllocId>,
    pub source_cell: Option<CellId>,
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

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct UpvalSeed {
    pub val: CellVal,
    pub slots: BTreeMap<(AllocId, SlotLane), SlotVal>,
    pub borrowed: BTreeSet<AllocId>,
}

impl UpvalSeed {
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

impl CellVal {
    pub(super) fn join(&mut self, other: &CellVal) {
        self.own = OwnState::join(&self.own, &other.own);
        self.allocs.extend(other.allocs.iter().copied());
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

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ParamEffect {
    pub moved: BTreeSet<MovedEffect>,
    pub displaced: BTreeSet<DisplaceSite>,
}

impl ParamEffect {
    pub fn join(&mut self, other: &ParamEffect) {
        self.moved.extend(other.moved.iter().cloned());
        self.displaced.extend(other.displaced.iter().cloned());
    }

    pub fn is_read_only(&self) -> bool {
        self.moved.is_empty() && self.displaced.is_empty()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct MovedEffect {
    pub into_param: Option<usize>,
    pub into_lane: Option<SlotLane>,
}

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
    /// Card 3f: the multi-hop face of `BorrowOfParamSlot` — the returned
    /// row sits `lanes` below the argument's own allocs. Never minted for a
    /// 1-hop read (that stays `BorrowOfParamSlot`).
    BorrowOfParamPath {
        param: usize,
        lanes: Vec<SlotLane>,
    },
    Unknown,
}

impl RetEffect {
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
            (
                BorrowOfParamPath { param: p, lanes: l },
                BorrowOfParamPath { param: q, lanes: m },
            ) if p == q && l == m => BorrowOfParamPath {
                param: *p,
                lanes: l.clone(),
            },
            _ => Unknown,
        }
    }

    pub fn own_state(&self) -> OwnState {
        match self {
            RetEffect::Fresh(_) => OwnState::Owned,
            RetEffect::NonTable => OwnState::Uninit,
            RetEffect::Unknown => OwnState::MaybeMoved,
            RetEffect::AliasOfParam(_)
            | RetEffect::AliasOfUpval(_)
            | RetEffect::BorrowOfParamSlot { .. }
            | RetEffect::BorrowOfParamPath { .. } => OwnState::Borrowed(BTreeSet::new()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct InstanceSummary {
    pub param_effects: Vec<ParamEffect>,
    pub upval_effects: BTreeMap<BindingKey, BTreeSet<DisplaceSite>>,
    pub ret: RetEffect,
    pub ret_closure_faces: BTreeMap<BindingKey, CellVal>,
}

impl InstanceSummary {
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
        for (key, face) in &other.ret_closure_faces {
            let slot = self.ret_closure_faces.entry(key.clone()).or_default();
            slot.join(face);
        }
    }
}

#[derive(Debug, Clone)]
pub struct CallEffects {
    pub param_effects: Vec<ParamEffect>,
    pub ret: RetEffect,
    pub ret_allocs: BTreeSet<AllocId>,
    pub exit_slots: BTreeMap<(AllocId, SlotLane), SlotVal>,
    pub upval_displaced: BTreeMap<BindingKey, BTreeSet<DisplaceSite>>,
    pub ret_closure_faces: BTreeMap<BindingKey, CellVal>,
}

pub trait CalleeOracle {
    fn effects_for(&self, call_id: NodeId, args: &[ExprVal], state: &EnvState) -> CallEffects;
}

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
    pub self_rebinds: &'a BTreeMap<NodeId, BTreeSet<String>>,
    pub sites: &'a BTreeMap<NodeId, usize>,
    pub origins: &'a BTreeMap<NodeId, NodeId>,
    pub ctor_lines: &'a [usize],
    pub index_key_lanes: &'a BTreeMap<NodeId, crate::shape::facts::KeyLane>,
    pub index_base: i64,
    pub cur_stmt: std::cell::RefCell<Option<NodeId>>,
    pub moved_reads: std::cell::RefCell<BTreeMap<NodeId, BTreeSet<BindingKey>>>,
    pub released_reads: std::cell::RefCell<BTreeMap<NodeId, BTreeSet<(BindingKey, BindingKey)>>>,
    pub housed_own: std::cell::RefCell<BTreeSet<usize>>,
    pub released: std::cell::RefCell<BTreeMap<usize, BindingKey>>,
}

#[derive(Debug)]
struct Acc {
    ret: RetEffect,
    param_effects: BTreeMap<usize, ParamEffect>,
    upval_displaced: BTreeMap<BindingKey, BTreeSet<DisplaceSite>>,
    foreign_upval_displaced: BTreeMap<BindingKey, BTreeSet<DisplaceSite>>,
    snapshots: BTreeMap<NodeId, BTreeMap<BindingKey, UpvalSeed>>,
    writes: BTreeMap<BindingKey, CellVal>,
    point_states: BTreeMap<PointId, BTreeMap<BindingKey, CellVal>>,
    rebind_suppressions: BTreeMap<NodeId, BTreeSet<BindingKey>>,
    mixed_rebinds: BTreeMap<NodeId, BTreeSet<BindingKey>>,
    displaced_slots: BTreeSet<(AllocId, SlotLane)>,
    fresh_allocs: BTreeSet<AllocId>,
    capture_displaced: BTreeMap<BindingKey, BTreeSet<AllocId>>,
    store_events: BTreeMap<NodeId, StoreEvent>,
    call_slots: BTreeMap<NodeId, BTreeMap<(AllocId, SlotLane), SlotVal>>,
    return_allocs: BTreeMap<NodeId, BTreeSet<AllocId>>,
    edge_slots: BTreeMap<NodeId, BTreeMap<(AllocId, SlotLane), SlotVal>>,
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

struct StoreInput<'v> {
    stmt: NodeId,
    point: PointId,
    obj_val: &'v ExprVal,
    lane: SlotLane,
    val: &'v ExprVal,
}

#[derive(Debug, Clone)]
pub struct StoreEvent {
    pub pre_point: PointId,
    pub displaced_allocs: BTreeSet<AllocId>,
    pub doomed: BTreeSet<AllocId>,
    pub blind_slots: BTreeSet<(AllocId, SlotLane)>,
    pub obj_source: Option<BindingKey>,
    pub dyn_lane: bool,
    pub param_routed: bool,
    pub rhs_source: Option<BindingKey>,
}

impl StoreEvent {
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

#[derive(Debug, Default)]
pub struct SolveOutput {
    pub exit_state: Option<EnvState>,
    pub summary: InstanceSummary,
    pub foreign_upval_displaced: BTreeMap<BindingKey, BTreeSet<DisplaceSite>>,
    pub snapshots: BTreeMap<NodeId, BTreeMap<BindingKey, UpvalSeed>>,
    pub exit_states: BTreeMap<BindingKey, OwnState>,
    pub exit_allocs: BTreeMap<BindingKey, BTreeSet<AllocId>>,
    pub point_states: BTreeMap<PointId, BTreeMap<BindingKey, CellVal>>,
    pub writes: BTreeMap<BindingKey, CellVal>,
    pub rebind_suppressions: BTreeMap<NodeId, BTreeSet<BindingKey>>,
    pub mixed_rebinds: BTreeMap<NodeId, BTreeSet<BindingKey>>,
    pub displaced_slots: BTreeSet<(AllocId, SlotLane)>,
    pub fresh_allocs: BTreeSet<AllocId>,
    pub capture_displaced: BTreeMap<BindingKey, BTreeSet<AllocId>>,
    pub store_events: BTreeMap<NodeId, StoreEvent>,
    pub call_slots: BTreeMap<NodeId, BTreeMap<(AllocId, SlotLane), SlotVal>>,
    pub moved_reads: Vec<(u32, BindingKey)>,
    pub released_reads: Vec<(u32, BindingKey, BindingKey)>,
    pub return_allocs: BTreeMap<NodeId, BTreeSet<AllocId>>,
    pub edge_slots: BTreeMap<NodeId, BTreeMap<(AllocId, SlotLane), SlotVal>>,
}

impl<'a> Solver<'a> {
    pub fn solve(&self, entry: &EnvState, oracle: &dyn CalleeOracle) -> SolveOutput {
        let rpo: Vec<PointId> = self.cfg.rpo().to_vec();
        let reachable: BTreeSet<usize> = rpo.iter().map(|p| p.raw() as usize).collect();
        let entry_point = self.cfg.entry();
        let exit_point = self.cfg.exit();

        let mut out_state: Vec<PointState> = vec![PointState::Bottom; self.arena.point_count()];
        out_state[entry_point.raw() as usize] = PointState::Reachable(entry.clone());

        let mut acc = Acc::default();
        let mut queued: BTreeSet<PointId> = rpo.iter().copied().collect();
        while let Some(&point) = queued.iter().next() {
            queued.remove(&point);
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

        self.assemble(exit_point, &out_state, acc)
    }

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
                Stmt::While { condition, .. } | Stmt::If { condition, .. } => {
                    self.eval_expr(condition, &mut state, acc, oracle);
                }
                other => self.apply_stmt(other, point, &mut state, acc, oracle),
            }
            *self.cur_stmt.borrow_mut() = None;
        }
        PointState::Reachable(state)
    }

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
                            closure_faces: val.closure_faces.clone(),
                        },
                    );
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
                acc.return_allocs
                    .entry(*id)
                    .or_default()
                    .extend(val.allocs.iter().copied());
                let effect = self.derive_ret(&val, state);
                acc.ret = RetEffect::join(&acc.ret, &effect);
                for (key, face) in &val.closure_faces {
                    let slot = acc.ret_closure_faces.entry(key.clone()).or_default();
                    slot.join(face);
                }
            }
            Stmt::Do { .. } | Stmt::While { .. } | Stmt::If { .. } | Stmt::Break { .. } => {}
        }
    }

    fn apply_store(&self, input: StoreInput<'_>, state: &mut EnvState, acc: &mut Acc) {
        let StoreInput {
            stmt,
            point,
            obj_val,
            lane,
            val,
        } = input;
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
        let borrowed: BTreeSet<AllocId> = state
            .cells
            .values()
            .flat_map(|c| c.allocs.iter().copied())
            .chain(state.externally_borrowed.iter().copied())
            .collect();
        let includes_fresh_unborrowed = displaced.iter().any(|x| !borrowed.contains(x));

        if !obj_val.allocs.is_empty() {
            let mut blind_slots: BTreeSet<(AllocId, SlotLane)> = BTreeSet::new();
            if !val.allocs.is_empty() && !matches!(lane, SlotLane::Dyn(_)) {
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
            self.housed_own
                .borrow_mut()
                .extend(val.allocs.iter().map(|x| x.site_index()));
        } else {
            for a in &obj_val.allocs {
                let entry = state.slots.entry((*a, lane.clone())).or_default();
                entry.allocs.extend(val.allocs.iter().copied());
                entry.displaced_by.insert(point);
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

        if let OwnState::Owned = val.own
            && let Some(src) = val.source_cell
        {
            let param_index = self.param_cells.get(&src).copied();
            self.move_source(src, state, acc);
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

    fn move_source(&self, src: CellId, state: &mut EnvState, _acc: &mut Acc) {
        if let Some(cell) = state.cells.get_mut(&src)
            && let OwnState::Owned = cell.own
        {
            cell.own = OwnState::Moved;
        }
    }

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
                let entry = acc.call_slots.entry(*id).or_default();
                for (k, v) in &state.slots {
                    let slot = entry.entry(k.clone()).or_default();
                    slot.join(v);
                }
                let effects = oracle.effects_for(*id, &arg_vals, state);
                self.apply_call_effects(&effects, &arg_vals, state, acc);
                if matches!(effects.ret, RetEffect::Fresh(_)) {
                    acc.fresh_allocs.extend(effects.ret_allocs.iter().copied());
                }
                // Stage 2b-2b: the inline forwarding remap (the shape
                // lane's Forwarding/ArgMap twin). A forwarded param-row
                // summary re-anchors on THIS instance's param when the
                // forwarded argument is the instance's own param cell —
                // without it the forwarded borrow degrades to `Unknown`,
                // the chained summary dies, and the mid(t) -> g(t) keep
                // never plans.
                let mut own = effects.ret.own_state();
                // Card 3f: a callee that borrows a slot of its param, called
                // on an argument that is itself a nested read, composes — the
                // result keeps the argument's root with the callee's lanes
                // appended. The param-cell forwarding below still wins when
                // it applies (a slot read never has a `source_cell`).
                if let Some(composed) = compose_call_borrow(&effects.ret, &arg_vals) {
                    own = OwnState::Borrowed(composed);
                }
                let mut source_cell = None;
                match self.forwarded_ret_remap(&effects.ret, &arg_vals) {
                    Some(ForwardedRet::Alias(src)) => source_cell = Some(src),
                    Some(ForwardedRet::Slot(alloc, lane)) => {
                        let mut sources = std::collections::BTreeSet::new();
                        sources.insert(BorrowSource::Slot { alloc, lane });
                        own = OwnState::Borrowed(sources);
                    }
                    Some(ForwardedRet::SlotPath(alloc, lanes)) => {
                        let mut sources = std::collections::BTreeSet::new();
                        sources.insert(BorrowSource::SlotPath { alloc, lanes });
                        own = OwnState::Borrowed(sources);
                    }
                    None => {}
                }
                ExprVal {
                    own,
                    allocs: effects.ret_allocs.clone(),
                    source_cell,
                    closure_faces: effects.ret_closure_faces.clone(),
                }
            }
        }
    }

    fn eval_identifier(&self, id: NodeId, state: &EnvState) -> ExprVal {
        let Some(key) = self.ref_keys.get(&id) else {
            return ExprVal::scalar();
        };
        let Some(cell) = self.arena.cell_id(&CellKey::Binding(key.clone())) else {
            return ExprVal::scalar();
        };
        if !self.owned_keys.contains(key) {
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
                closure_faces: val.closure_faces.clone(),
            };
        }
        let val = state.cells.get(&cell).cloned().unwrap_or_default();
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

    fn eval_ctor(
        &self,
        entries: &[(CtorKey, Expr)],
        id: NodeId,
        state: &mut EnvState,
        acc: &mut Acc,
        oracle: &dyn CalleeOracle,
    ) -> ExprVal {
        let Some(alloc) = self.ctor_alloc(id) else {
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
        // Card 3f: compose the hop onto the base's own slot sources so a
        // nested read keeps its ROOT (`t[0][0]` → `SlotPath { alloc: t,
        // lanes: [0, 0] }`). The per-hop `Slot` facts above are untouched;
        // a path past the cap simply stops growing.
        if let OwnState::Borrowed(base_sources) = &base.own {
            for src in base_sources {
                let (root, mut lanes) = match src {
                    BorrowSource::Slot { alloc, lane } => (*alloc, vec![lane.clone()]),
                    BorrowSource::SlotPath { alloc, lanes } => (*alloc, lanes.clone()),
                    BorrowSource::Upval { .. } | BorrowSource::Param(_) => continue,
                };
                if lanes.len() >= MAX_SLOT_PATH_HOPS {
                    continue;
                }
                lanes.push(lane.clone());
                sources.insert(BorrowSource::SlotPath { alloc: root, lanes });
            }
        }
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

    fn ctor_alloc(&self, id: NodeId) -> Option<AllocId> {
        super::own::ctor_alloc_of(self.sites, self.origins, id)
    }

    fn apply_call_effects(
        &self,
        effects: &CallEffects,
        arg_vals: &[ExprVal],
        state: &mut EnvState,
        acc: &mut Acc,
    ) {
        if matches!(effects.ret, RetEffect::Fresh(_)) {
            for ((alloc, lane), sv) in &effects.exit_slots {
                let slot = state.slots.entry((*alloc, lane.clone())).or_default();
                slot.join(sv);
            }
        }
        for (i, effect) in effects.param_effects.iter().enumerate() {
            for site in &effect.displaced {
                if let Some(arg) = arg_vals.get(i) {
                    for a in &arg.allocs {
                        acc.displaced_slots.insert(((*a), site.lane.clone()));
                    }
                }
            }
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
        }
        for (key, sites) in &effects.upval_displaced {
            if self.owned_keys.contains(key) {
                for site in sites {
                    let stored = site.stored_allocs.clone();
                    let lane = site.lane.clone();
                    if let Some(cell) = self.arena.cell_id(&CellKey::Binding(key.clone()))
                        && let Some(val) = state.cells.get(&cell)
                    {
                        for a in val.allocs.clone() {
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
                    BorrowSource::SlotPath { alloc, lanes } => {
                        if let Some(param) = self.param_of_alloc(alloc, state) {
                            return RetEffect::BorrowOfParamPath {
                                param,
                                lanes: lanes.clone(),
                            };
                        }
                    }
                    BorrowSource::Param(_) => {}
                }
            }
        }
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

    fn param_of_alloc(&self, alloc: &AllocId, state: &EnvState) -> Option<usize> {
        self.param_cells.iter().find_map(|(cell, param)| {
            let cval = state.cells.get(cell)?;
            cval.allocs.contains(alloc).then_some(*param)
        })
    }

    /// the Stage 2b-2b inline forwarding remap: does this call's ret
    /// effect re-anchor on the CURRENT instance's own param? `AliasOfParam`
    /// re-anchors through the forwarded argument's param cell (the
    /// whole-table alias face); `BorrowOfParamSlot` re-anchors through a
    /// `Slot` borrow source carrying the forwarded lane. Both require the
    /// forwarded argument's `source_cell` to BE one of this instance's
    /// param cells — a local or an upval never remaps.
    fn forwarded_ret_remap(&self, ret: &RetEffect, args: &[ExprVal]) -> Option<ForwardedRet> {
        match ret {
            RetEffect::AliasOfParam(p) => {
                let arg = args.get(*p)?;
                let src = arg.source_cell?;
                self.param_cells.get(&src)?;
                Some(ForwardedRet::Alias(src))
            }
            RetEffect::BorrowOfParamSlot { param, lane } => {
                let arg = args.get(*param)?;
                let src = arg.source_cell?;
                self.param_cells.get(&src)?;
                let alloc = *arg.allocs.iter().next()?;
                Some(ForwardedRet::Slot(alloc, lane.clone()))
            }
            RetEffect::BorrowOfParamPath { param, lanes } => {
                let arg = args.get(*param)?;
                let src = arg.source_cell?;
                self.param_cells.get(&src)?;
                let alloc = *arg.allocs.iter().next()?;
                Some(ForwardedRet::SlotPath(alloc, lanes.clone()))
            }
            _ => None,
        }
    }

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
