use super::BindingKey;
use super::RetReadKey;
use super::own::{AllocId, CellId, CellKey, OwnArena, OwnUniverse, SlotLane};
use super::own_cfg::OwnCfg;
use super::own_cfg::build_cfgs;
use super::own_derive::{still_housed_under, sweep_roots};
use super::own_facts::{CellClass, OwnFacts};
pub use super::own_inputs::{OwnInputs, index_call_callees_root};
use super::own_inputs::{
    Prep, break_floors_of, build_creation_captures, build_prep, gated_of, index_call_stmts,
    instance_capture_keys, join_index_key_lanes, scope_map_of,
};
use super::own_solve::{
    CallEffects, CalleeOracle, CellVal, DisplaceSite, EnvState, ExprVal, InstanceSummary,
    ParamEffect, RetEffect, SlotVal, SolveOutput, Solver, UpvalSeed,
};
use crate::ast::{Expr, NodeId, Stmt};
use crate::diag::Diagnostic;
use crate::shape::facts::{InstanceId, InstanceInfo, KeyLane};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

#[derive(Default)]
pub(super) struct Pending {
    pub(super) entry: EnvState,
    pub(super) upvals: BTreeMap<BindingKey, UpvalSeed>,
    pub(super) solved_with: Option<(EnvState, BTreeMap<BindingKey, UpvalSeed>)>,
}

pub(super) struct Oracle<'a, 'u> {
    pub(super) inputs: &'a OwnInputs<'a>,
    pub(super) arenas: BTreeMap<InstanceId, &'u OwnArena>,
    pub(super) cfgs: BTreeMap<InstanceId, &'u OwnCfg>,
    pub(super) prep: BTreeMap<InstanceId, Prep<'a>>,
    pub(super) creation_captures: BTreeMap<NodeId, BTreeMap<String, BindingKey>>,
    pub(super) index_key_lanes: BTreeMap<NodeId, KeyLane>,
    pub(super) pending: RefCell<BTreeMap<InstanceId, Pending>>,
    pub(super) outcomes: RefCell<BTreeMap<InstanceId, SolveOutput>>,
    pub(super) summaries: RefCell<BTreeMap<InstanceId, InstanceSummary>>,
    pub(super) dirty: RefCell<BTreeSet<InstanceId>>,
    pub(super) solving: RefCell<Vec<InstanceId>>,
    pub(super) routed_displaced: RefCell<BTreeMap<InstanceId, BTreeSet<(AllocId, SlotLane)>>>,
    pub(super) caller_displaced: RefCell<BTreeMap<InstanceId, BTreeSet<(AllocId, SlotLane)>>>,
    pub(super) routed_capture_displaced: RefCell<BTreeMap<InstanceId, BTreeSet<AllocId>>>,
    pub(super) routed_capture_keys: RefCell<BTreeMap<InstanceId, BTreeSet<BindingKey>>>,
    pub(super) parent_of: BTreeMap<InstanceId, (InstanceId, NodeId)>,
    pub(super) direct_parent_of: BTreeMap<InstanceId, (InstanceId, NodeId)>,
    pub(super) call_stmt: BTreeMap<NodeId, NodeId>,
    pub(super) in_scope: BTreeMap<InstanceId, BTreeMap<NodeId, BTreeSet<BindingKey>>>,
    pub(super) break_floors: BTreeMap<InstanceId, BTreeMap<NodeId, usize>>,
    pub(super) gated: BTreeMap<InstanceId, BTreeSet<NodeId>>,
}

impl<'a, 'u> Oracle<'a, 'u> {
    fn solve_now(&self, id: InstanceId) {
        {
            let stack = self.solving.borrow();
            if stack.contains(&id) {
                return;
            }
        }
        let entry = self.build_entry(id);
        let solver = self.build_solver(id);
        self.solving.borrow_mut().push(id);
        let output = solver.solve(&entry, self);
        self.solving.borrow_mut().pop();

        let prev: Option<(InstanceSummary, BTreeSet<(AllocId, SlotLane)>)> = self
            .outcomes
            .borrow()
            .get(&id)
            .map(|o| (o.summary.clone(), o.displaced_slots.clone()));
        self.route(id, &output);
        let summary = output.summary.clone();
        let displaced = output.displaced_slots.clone();
        self.outcomes.borrow_mut().insert(id, output);
        self.summaries.borrow_mut().insert(id, summary.clone());
        if let Some((old_s, old_d)) = &prev
            && (*old_s != summary || *old_d != displaced)
        {
            let mut dirty = self.dirty.borrow_mut();
            if let Some(&(parent, _call)) = self.parent_of.get(&id) {
                dirty.insert(parent);
            }
            if let Some(&(dparent, _dcall)) = self.direct_parent_of.get(&id)
                && Some(dparent) != self.parent_of.get(&id).map(|&(p, _)| p)
            {
                dirty.insert(dparent);
            }
        }
        let solved_with = {
            let pending = self.pending.borrow();
            let p = pending
                .get(&id)
                .expect("every instance has a pending entry");
            (p.entry.clone(), p.upvals.clone())
        };
        self.pending
            .borrow_mut()
            .get_mut(&id)
            .expect("every instance has a pending entry")
            .solved_with = Some(solved_with);
    }

    fn stale(&self, id: InstanceId) -> bool {
        let pending = self.pending.borrow();
        let p = pending
            .get(&id)
            .expect("every instance has a pending entry");
        match &p.solved_with {
            None => true,
            Some((entry, upvals)) => *entry != p.entry || *upvals != p.upvals,
        }
    }

    fn ensure_solved(&self, id: InstanceId) -> InstanceSummary {
        if self.stale(id) {
            self.solve_now(id);
        }
        self.summaries
            .borrow()
            .get(&id)
            .cloned()
            .unwrap_or_default()
    }

    fn build_entry(&self, id: InstanceId) -> EnvState {
        let (mut entry, upvals) = {
            let pending = self.pending.borrow();
            let p = pending
                .get(&id)
                .expect("every instance has a pending entry");
            (p.entry.clone(), p.upvals.clone())
        };
        let arena = self.arenas[&id];
        let mut seeds = EnvState::default();
        for (key, seed) in &upvals {
            let Some(cell) = arena.cell_id(&CellKey::Binding(key.clone())) else {
                continue;
            };
            seeds.cells.insert(cell, seed.val.clone());
            for (k, v) in &seed.slots {
                seeds.slots.insert(k.clone(), v.clone());
            }
            seeds
                .externally_borrowed
                .extend(seed.borrowed.iter().copied());
        }
        entry.join(&seeds);
        entry
    }

    fn build_solver(&self, id: InstanceId) -> Solver<'_> {
        let prep = &self.prep[&id];
        let mut param_cells: BTreeMap<CellId, usize> = BTreeMap::new();
        for (index, cell) in &prep.param_cells {
            param_cells.insert(*cell, *index);
        }
        Solver {
            instance: id,
            cfg: self.cfgs[&id],
            arena: self.arenas[&id],
            stmts: prep.stmts.clone(),
            param_keys: prep.param_keys.clone(),
            param_cells,
            owned_keys: prep.owned_keys.clone(),
            creation_captures: &self.creation_captures,
            summary_allocs: prep.summary_allocs.clone(),
            local_allocs: prep.local_allocs.clone(),
            conditional: prep.conditional.clone(),
            ref_keys: self.inputs.ref_keys,
            bind_keys: self.inputs.bind_keys,
            self_rebinds: self.inputs.self_rebinds,
            sites: self.inputs.sites,
            origins: self.inputs.origins,
            ctor_lines: self.inputs.ctor_lines,
            index_key_lanes: &self.index_key_lanes,
            index_base: self.inputs.surface.index_base(),
            cur_stmt: std::cell::RefCell::new(None),
            moved_reads: std::cell::RefCell::new(BTreeMap::new()),
            released_reads: std::cell::RefCell::new(BTreeMap::new()),
            housed_own: std::cell::RefCell::new(BTreeSet::new()),
            released: std::cell::RefCell::new(BTreeMap::new()),
        }
    }

    fn seed_callee(&self, callee: InstanceId, args: &[ExprVal], caller_state: &EnvState) {
        let Some(info) = self.inputs.instances.get(&callee) else {
            return;
        };
        let param_count = info.params.len();
        let mut delta = EnvState::default();
        for (i, arg) in args.iter().enumerate() {
            if i >= param_count {
                break;
            }
            let Some(cell) = self.param_cell(callee, i) else {
                continue;
            };
            delta.cells.insert(
                cell,
                CellVal {
                    own: arg.own.clone(),
                    allocs: arg.allocs.clone(),
                    closure_faces: arg.closure_faces.clone(),
                },
            );
            for (k, v) in &caller_state.slots {
                if arg.allocs.contains(&k.0) {
                    let slot = delta.slots.entry(k.clone()).or_default();
                    slot.allocs.extend(v.allocs.iter().copied());
                    slot.displaced_by.extend(v.displaced_by.iter().copied());
                }
            }
            let mut other: BTreeSet<AllocId> = BTreeSet::new();
            for (cid, cval) in &caller_state.cells {
                if Some(*cid) != arg.source_cell {
                    other.extend(cval.allocs.iter().copied());
                }
            }
            for (k, v) in &caller_state.slots {
                if arg.allocs.contains(&k.0) {
                    for x in &v.allocs {
                        if other.contains(x) {
                            delta.externally_borrowed.insert(*x);
                        }
                    }
                }
            }
        }
        let mut seeds: BTreeSet<AllocId> = args
            .iter()
            .flat_map(|arg| arg.allocs.iter().copied())
            .collect();
        let caller = self
            .solving
            .borrow()
            .last()
            .copied()
            .unwrap_or(InstanceId::ROOT);
        if let Some(arena) = self.arenas.get(&caller) {
            for key in instance_capture_keys(self.inputs, info).values() {
                if let Some(cell) = arena.cell_id(&CellKey::Binding(key.clone()))
                    && let Some(val) = caller_state.cells.get(&cell)
                {
                    seeds.extend(val.allocs.iter().copied());
                }
            }
        }
        let mut seen: BTreeSet<AllocId> = seeds.clone();
        let mut closure: BTreeSet<(AllocId, SlotLane)> = BTreeSet::new();
        let mut queue: Vec<AllocId> = seeds.iter().copied().collect();
        while let Some(a) = queue.pop() {
            for ((alloc, lane), sv) in &caller_state.slots {
                if *alloc != a {
                    continue;
                }
                closure.insert((*alloc, lane.clone()));
                for b in &sv.allocs {
                    if seen.insert(*b) {
                        queue.push(*b);
                    }
                }
            }
        }
        for k in closure {
            if let Some(sv) = caller_state.slots.get(&k) {
                let slot = delta.slots.entry(k).or_default();
                slot.allocs.extend(sv.allocs.iter().copied());
                slot.displaced_by.extend(sv.displaced_by.iter().copied());
            }
        }
        let grew = {
            let mut pending = self.pending.borrow_mut();
            let p = pending.entry(callee).or_default();
            let before = p.entry.clone();
            p.entry.join(&delta);
            p.entry != before
        };
        if grew {
            self.dirty.borrow_mut().insert(callee);
        }
    }

    fn route(&self, id: InstanceId, output: &SolveOutput) {
        let mut to_dirty: Vec<InstanceId> = Vec::new();
        for (creation_expr, snaps) in &output.snapshots {
            let fn_ptr = *creation_expr;
            for (kid, kinfo) in self.inputs.instances {
                if kinfo.fn_node != Some(fn_ptr) {
                    continue;
                }
                let grew = {
                    let mut pending = self.pending.borrow_mut();
                    let p = pending.entry(*kid).or_default();
                    let mut grew = false;
                    for (key, seed) in snaps {
                        let slot = p.upvals.entry(key.clone()).or_default();
                        let before = slot.clone();
                        slot.join(seed);
                        if *slot != before {
                            grew = true;
                        }
                    }
                    grew
                };
                if grew {
                    to_dirty.push(*kid);
                }
            }
        }
        for (key, sites) in &output.foreign_upval_displaced {
            for (owner, prep) in &self.prep {
                if !prep.owned_keys.contains(key) {
                    continue;
                }
                let allocs: BTreeSet<AllocId> = self
                    .outcomes
                    .borrow()
                    .get(owner)
                    .and_then(|o| o.exit_allocs.get(key))
                    .cloned()
                    .unwrap_or_default();
                if allocs.is_empty() {
                    continue;
                }
                {
                    let mut pending = self.pending.borrow_mut();
                    let p = pending.entry(*owner).or_default();
                    for site in sites {
                        for a in &allocs {
                            let slot = p.entry.slots.entry((*a, site.lane.clone())).or_default();
                            slot.allocs.extend(site.stored_allocs.iter().copied());
                            self.routed_displaced
                                .borrow_mut()
                                .entry(*owner)
                                .or_default()
                                .insert((*a, site.lane.clone()));
                        }
                    }
                }
                to_dirty.push(*owner);
            }
        }
        for (key, allocs) in &output.capture_displaced {
            for (owner, prep) in &self.prep {
                if !prep.owned_keys.contains(key) {
                    continue;
                }
                self.routed_capture_displaced
                    .borrow_mut()
                    .entry(*owner)
                    .or_default()
                    .extend(allocs.iter().copied());
                self.routed_capture_keys
                    .borrow_mut()
                    .entry(*owner)
                    .or_default()
                    .insert(key.clone());
            }
        }
        let _ = id;
        if !to_dirty.is_empty() {
            let mut dirty = self.dirty.borrow_mut();
            for d in to_dirty {
                dirty.insert(d);
            }
        }
    }

    fn param_cell(&self, instance: InstanceId, index: usize) -> Option<CellId> {
        self.prep
            .get(&instance)
            .and_then(|p| p.param_cells.get(&index))
            .copied()
    }
}

impl CalleeOracle for Oracle<'_, '_> {
    fn effects_for(&self, call_id: NodeId, args: &[ExprVal], state: &EnvState) -> CallEffects {
        let caller = self
            .solving
            .borrow()
            .last()
            .copied()
            .unwrap_or(InstanceId::ROOT);
        let mut owner = caller;
        while let Some(&(parent, _)) = self.parent_of.get(&owner) {
            if parent == InstanceId::ROOT {
                break;
            }
            owner = parent;
        }
        let children: Vec<InstanceId> = self
            .inputs
            .instances
            .get(&owner)
            .and_then(|info| info.children.get(&call_id))
            .map(|set| set.iter().copied().collect())
            .unwrap_or_default();
        if children.is_empty() {
            // Stage 2b-2b: a COMPILED callee has no inline instance —
            // the summary rides `compiled_ret_effects` (the unified
            // `compiled_calls ∪ divergent_calls` predicate). The effect
            // mirrors the inline summary's exact vocabulary:
            // `AliasOfParam` seeds the result's allocs from the
            // argument's (a NON-OWNING `Borrowed` state, matching the
            // auto lane's inline instance), `BorrowOfParamSlot` borrows
            // the argument's matching slots.
            if let Some(compiled) = self.inputs.compiled_ret_effects.get(&call_id) {
                let effect = &compiled.effect;
                let mut ret_allocs: BTreeSet<AllocId> = BTreeSet::new();
                match effect {
                    RetEffect::AliasOfParam(p) => {
                        if let Some(arg) = args.get(*p) {
                            ret_allocs.extend(arg.allocs.iter().copied());
                        }
                    }
                    RetEffect::BorrowOfParamSlot { param, lane } => {
                        if let Some(arg) = args.get(*param) {
                            if compiled.all_lanes {
                                // the lane-agnostic over-approximation
                                // (Oversight fix 3): the read keys mix
                                // incompatible slot families — borrow
                                // EVERY slot of the argument's allocs
                                for (k, v) in &state.slots {
                                    if arg.allocs.contains(&k.0) {
                                        ret_allocs.extend(v.allocs.iter().copied());
                                    }
                                }
                            } else {
                                for (k, v) in &state.slots {
                                    if arg.allocs.contains(&k.0) && k.1.may_alias(lane) {
                                        ret_allocs.extend(v.allocs.iter().copied());
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
                return CallEffects {
                    param_effects: Vec::new(),
                    ret: effect.clone(),
                    ret_allocs,
                    exit_slots: BTreeMap::new(),
                    upval_displaced: BTreeMap::new(),
                    ret_closure_faces: BTreeMap::new(),
                };
            }
            return CallEffects {
                param_effects: Vec::new(),
                ret: RetEffect::NonTable,
                ret_allocs: BTreeSet::new(),
                exit_slots: BTreeMap::new(),
                upval_displaced: BTreeMap::new(),
                ret_closure_faces: BTreeMap::new(),
            };
        }
        let mut param_effects: Vec<ParamEffect> = Vec::new();
        let mut ret = RetEffect::NonTable;
        let mut ret_allocs: BTreeSet<AllocId> = BTreeSet::new();
        let mut ret_closure_faces: BTreeMap<BindingKey, CellVal> = BTreeMap::new();
        let mut upval_displaced: BTreeMap<BindingKey, BTreeSet<DisplaceSite>> = BTreeMap::new();
        let mut exit_slots: BTreeMap<(AllocId, SlotLane), SlotVal> = BTreeMap::new();
        for callee in children {
            self.seed_callee(callee, args, state);
            let summary = self.ensure_solved(callee);
            if let RetEffect::Fresh(set) = &summary.ret {
                let outcomes = self.outcomes.borrow();
                if let Some(out) = outcomes.get(&callee)
                    && let Some(exit) = &out.exit_state
                {
                    for ((alloc, lane), sv) in &exit.slots {
                        if set.contains(alloc) {
                            let slot = exit_slots.entry((*alloc, lane.clone())).or_default();
                            slot.join(sv);
                        }
                    }
                }
            }
            let callee_slots = self
                .outcomes
                .borrow()
                .get(&callee)
                .map(|o| o.displaced_slots.clone())
                .unwrap_or_default();
            let mut callee_all = callee_slots;
            if let Some(foreign) = self.caller_displaced.borrow().get(&callee) {
                callee_all.extend(foreign.iter().cloned());
            }
            let mut reachable: BTreeSet<AllocId> = args
                .iter()
                .flat_map(|arg| arg.allocs.iter().copied())
                .collect();
            let mut queue: Vec<AllocId> = reachable.iter().copied().collect();
            while let Some(a) = queue.pop() {
                for ((alloc, _), sv) in &state.slots {
                    if *alloc != a {
                        continue;
                    }
                    for b in &sv.allocs {
                        if reachable.insert(*b) {
                            queue.push(*b);
                        }
                    }
                }
            }
            for (alloc, lane) in &callee_all {
                if reachable.contains(alloc) {
                    self.caller_displaced
                        .borrow_mut()
                        .entry(caller)
                        .or_default()
                        .insert((*alloc, lane.clone()));
                }
            }
            if param_effects.len() < summary.param_effects.len() {
                param_effects.resize(summary.param_effects.len(), ParamEffect::default());
            }
            for (i, effect) in summary.param_effects.iter().enumerate() {
                param_effects[i].join(effect);
            }
            ret = RetEffect::join(&ret, &summary.ret);
            for (key, face) in &summary.ret_closure_faces {
                let slot = ret_closure_faces.entry(key.clone()).or_default();
                slot.join(face);
            }
            match &summary.ret {
                RetEffect::Fresh(set) => {
                    ret_allocs.extend(set.iter().copied());
                }
                RetEffect::AliasOfParam(p) => {
                    if let Some(arg) = args.get(*p) {
                        ret_allocs.extend(arg.allocs.iter().copied());
                    }
                }
                RetEffect::AliasOfUpval(key) => {
                    let seed_allocs = self
                        .pending
                        .borrow()
                        .get(&callee)
                        .and_then(|p| p.upvals.get(key).map(|seed| seed.val.allocs.clone()));
                    if let Some(allocs) = seed_allocs {
                        ret_allocs.extend(allocs.iter().copied());
                    }
                }
                RetEffect::BorrowOfParamSlot { param, lane } => {
                    if let Some(arg) = args.get(*param) {
                        for (k, v) in &state.slots {
                            if arg.allocs.contains(&k.0) && k.1.may_alias(lane) {
                                ret_allocs.extend(v.allocs.iter().copied());
                            }
                        }
                    }
                }
                RetEffect::BorrowOfParamPath { param, lanes } => {
                    // Card 3f: walk the caller's slot map lane by lane from
                    // the argument's own allocs — the n-hop twin of the
                    // `BorrowOfParamSlot` arm above.
                    if let Some(arg) = args.get(*param) {
                        let mut frontier: BTreeSet<AllocId> = arg.allocs.clone();
                        for lane in lanes {
                            let mut next: BTreeSet<AllocId> = BTreeSet::new();
                            for a in &frontier {
                                for (k, v) in &state.slots {
                                    if k.0 == *a && k.1.may_alias(lane) {
                                        next.extend(v.allocs.iter().copied());
                                    }
                                }
                            }
                            frontier = next;
                        }
                        ret_allocs.extend(frontier);
                    }
                }
                _ => {}
            }
            for (key, sites) in &summary.upval_effects {
                upval_displaced
                    .entry(key.clone())
                    .or_default()
                    .extend(sites.iter().cloned());
            }
        }
        CallEffects {
            param_effects,
            ret,
            ret_allocs,
            exit_slots,
            upval_displaced,
            ret_closure_faces,
        }
    }
}

/// Stage 2b-2b (Oversight fix 3): one compiled-callee ret effect plus
/// its borrow granularity — `all_lanes` marks a read-key set the
/// single `SlotLane` cannot represent (mixed int/string keys), and the
/// oracle then borrows every slot of the argument's allocs
/// (lane-agnostic — the only sound over-approximation, since a missing
/// `ConstStr` slot starved the keep and rc-134'd).
#[derive(Clone, Debug)]
pub struct CompiledRetEffect {
    pub effect: RetEffect,
    pub all_lanes: bool,
}

/// Stage 2b-2b: the compiled-callee ret effects. One entry per call
/// site in `compiled_calls ∪ divergent_calls` (Invariant #1's unified
/// predicate) whose every target's summary licenses it:
/// - a pure passthrough (`return p`) at the SAME arg position across
///   targets → `AliasOfParam(p)`;
/// - a pure `ParamRowAttached` param-row read at the SAME param
///   position → `BorrowOfParamSlot` with the exact `SlotLane` the
///   read keys carry (`ConstInt` / `ConstStr` / the `Dyn` family), or
///   the lane-agnostic over-approximation when the keys mix
///   incompatible lanes;
/// - any target that is neither (displaced, fresh, mixed, differing
///   param positions) → no entry (today's `NonTable` answer).
pub(super) fn build_compiled_ret_effects(
    compiled_calls: &BTreeSet<NodeId>,
    divergent_calls: &BTreeMap<NodeId, Vec<NodeId>>,
    call_fns: &BTreeMap<NodeId, BTreeSet<NodeId>>,
    pure_passthrough: &BTreeMap<NodeId, usize>,
    ret_param_reads: &BTreeMap<NodeId, BTreeMap<usize, BTreeSet<RetReadKey>>>,
) -> BTreeMap<NodeId, CompiledRetEffect> {
    let mut out: BTreeMap<NodeId, CompiledRetEffect> = BTreeMap::new();
    let mut sites: BTreeSet<NodeId> = compiled_calls.iter().copied().collect();
    sites.extend(divergent_calls.keys().copied());
    for call in sites {
        let targets: Vec<NodeId> = match divergent_calls.get(&call) {
            Some(ts) if !ts.is_empty() => ts.clone(),
            _ => match call_fns.get(&call) {
                Some(ts) if ts.len() == 1 => ts.iter().copied().collect(),
                _ => continue,
            },
        };
        if targets.is_empty() {
            continue;
        }
        let pass: Option<Vec<usize>> = targets
            .iter()
            .map(|t| pure_passthrough.get(t).copied())
            .collect();
        if let Some(idx) = pass
            && let Some(&first) = idx.first()
            && idx.iter().all(|&x| x == first)
        {
            out.insert(
                call,
                CompiledRetEffect {
                    effect: RetEffect::AliasOfParam(first),
                    all_lanes: false,
                },
            );
            continue;
        }
        let reads: Option<Vec<&BTreeMap<usize, BTreeSet<RetReadKey>>>> =
            targets.iter().map(|t| ret_param_reads.get(t)).collect();
        if let Some(rs) = reads
            && !rs.is_empty()
        {
            let param = rs[0].keys().next().copied();
            if let Some(p) = param
                && rs.iter().all(|m| m.len() == 1 && m.contains_key(&p))
            {
                let mut keys: BTreeSet<RetReadKey> = BTreeSet::new();
                for m in &rs {
                    keys.extend(m[&p].iter().cloned());
                }
                // the exact lane when the read keys agree; the
                // lane-agnostic over-approximation when they mix
                // incompatible families (no `Any` lane exists)
                let single = keys.iter().next().cloned();
                let (lane, all_lanes) = match single {
                    Some(k) if keys.len() == 1 => match k {
                        RetReadKey::Int(i) => (SlotLane::ConstInt(i), false),
                        RetReadKey::Str(s) => (SlotLane::ConstStr(Arc::from(s.as_str())), false),
                        // a Dyn key's runtime lane is unknowable
                        // walk-side — borrow every slot (all_lanes)
                        RetReadKey::Dyn => (SlotLane::Dyn(KeyLane::Int), true),
                    },
                    _ => {
                        // a Dyn key is not an Int key — any Dyn in the
                        // mix falls through to all_lanes (a dynamic
                        // string-key read `t[k]` must not ride the
                        // Dyn(Int) lane)
                        let all_int = keys.iter().all(|k| matches!(k, RetReadKey::Int(_)));
                        let all_str = keys.iter().all(|k| matches!(k, RetReadKey::Str(_)));
                        if all_int {
                            (SlotLane::Dyn(KeyLane::Int), false)
                        } else if all_str {
                            (SlotLane::Dyn(KeyLane::Str), false)
                        } else {
                            (SlotLane::Dyn(KeyLane::Int), true)
                        }
                    }
                };
                out.insert(
                    call,
                    CompiledRetEffect {
                        effect: RetEffect::BorrowOfParamSlot { param: p, lane },
                        all_lanes,
                    },
                );
            }
        }
    }
    out
}

pub fn run(inputs: &OwnInputs<'_>) -> OwnFacts {
    let mut universe = OwnUniverse::for_instances(inputs.instances);
    let cfgs_map = build_cfgs(&mut universe, inputs.instances, inputs.ast);

    let creation_captures = build_creation_captures(inputs);
    let index_key_lanes = join_index_key_lanes(inputs);

    let mut param_cells: BTreeMap<InstanceId, BTreeMap<usize, CellId>> = BTreeMap::new();
    for (id, info) in inputs.instances {
        let arena = universe
            .arena_mut(*id)
            .expect("the universe was seeded from this same map");
        param_cells.insert(*id, pre_intern(inputs, info, &creation_captures, arena));
    }

    let arenas: BTreeMap<InstanceId, &OwnArena> = inputs
        .instances
        .keys()
        .map(|id| (*id, universe.arena(*id).expect("seeded")))
        .collect();
    let cfgs: BTreeMap<InstanceId, &OwnCfg> = cfgs_map.iter().map(|(id, cfg)| (*id, cfg)).collect();
    let prep: BTreeMap<InstanceId, Prep<'_>> = inputs
        .instances
        .iter()
        .map(|(id, info)| (*id, build_prep(inputs, info, &param_cells[id])))
        .collect();

    let mut parent_of: BTreeMap<InstanceId, (InstanceId, NodeId)> = BTreeMap::new();
    for (parent, info) in inputs.instances {
        for (call, kids) in &info.children {
            for kid in kids {
                parent_of.insert(*kid, (*parent, *call));
            }
        }
    }
    let mut direct_parent_of: BTreeMap<InstanceId, (InstanceId, NodeId)> = BTreeMap::new();
    for (kid, info) in inputs.instances {
        if let Some(direct) = info.direct_parent {
            direct_parent_of.insert(*kid, direct);
        }
    }
    let mut call_stmt: BTreeMap<NodeId, NodeId> = BTreeMap::new();
    let mut in_scope: BTreeMap<InstanceId, BTreeMap<NodeId, BTreeSet<BindingKey>>> =
        BTreeMap::new();
    let mut break_floors: BTreeMap<InstanceId, BTreeMap<NodeId, usize>> = BTreeMap::new();
    let mut gated: BTreeMap<InstanceId, BTreeSet<NodeId>> = BTreeMap::new();
    for (id, info) in inputs.instances {
        let body: &[Stmt] = match info.fn_node {
            None => inputs.ast,
            Some(_) => &info.body,
        };
        index_call_stmts(body, &mut call_stmt);
        in_scope.insert(*id, scope_map_of(inputs, info, body));
        break_floors.insert(*id, break_floors_of(inputs, info, body));
        gated.insert(*id, gated_of(inputs, info, body));
    }

    let oracle = Oracle {
        inputs,
        arenas,
        cfgs,
        prep,
        creation_captures,
        index_key_lanes,
        pending: RefCell::new(
            inputs
                .instances
                .keys()
                .map(|id| (*id, Pending::default()))
                .collect(),
        ),
        outcomes: RefCell::new(BTreeMap::new()),
        summaries: RefCell::new(BTreeMap::new()),
        dirty: RefCell::new(BTreeSet::new()),
        solving: RefCell::new(Vec::new()),
        routed_displaced: RefCell::new(BTreeMap::new()),
        caller_displaced: RefCell::new(BTreeMap::new()),
        routed_capture_displaced: RefCell::new(BTreeMap::new()),
        routed_capture_keys: RefCell::new(BTreeMap::new()),
        parent_of,
        direct_parent_of,
        call_stmt,
        in_scope,
        break_floors,
        gated,
    };

    let mut round = 0usize;
    loop {
        round += 1;
        assert!(
            round <= 1000,
            "the ownership solver's round loop did not converge (round {round})"
        );
        let mut dirty = std::mem::take(&mut *oracle.dirty.borrow_mut());
        if round == 1 {
            dirty.extend(inputs.instances.keys().copied());
        }
        if dirty.is_empty() {
            break;
        }
        for id in inputs.instances.keys() {
            if dirty.remove(id) {
                oracle.solve_now(*id);
            }
        }
    }

    oracle.assemble()
}

fn pre_intern(
    inputs: &OwnInputs<'_>,
    info: &InstanceInfo,
    creation_captures: &BTreeMap<NodeId, BTreeMap<String, BindingKey>>,
    arena: &mut OwnArena,
) -> BTreeMap<usize, CellId> {
    let body: &[Stmt] = match info.fn_node {
        None => inputs.ast,
        Some(_) => &info.body,
    };
    for key in instance_capture_keys(inputs, info).into_values() {
        arena.intern_cell(CellKey::Binding(key));
    }
    let mut walker = InternWalker {
        inputs,
        arena,
        creation_captures,
    };
    walker.walk(body);
    let mut param_cells = BTreeMap::new();
    if let Some(fn_node) = info.fn_node {
        let depth = inputs.fn_body_depths.get(&fn_node).copied().unwrap_or(0);
        for (index, param) in info.params.iter().enumerate() {
            let cell = arena.intern_cell(CellKey::Binding(BindingKey {
                depth,
                name: param.as_str().into(),
                generation: 0,
            }));
            param_cells.insert(index, cell);
        }
    }
    param_cells
}

struct InternWalker<'r, 'a> {
    inputs: &'r OwnInputs<'a>,
    arena: &'r mut OwnArena,
    creation_captures: &'r BTreeMap<NodeId, BTreeMap<String, BindingKey>>,
}

impl InternWalker<'_, '_> {
    fn walk(&mut self, body: &[Stmt]) {
        for stmt in body {
            self.walk_stmt(stmt);
        }
    }

    fn walk_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::LocalDecl {
                names, exprs, id, ..
            } => {
                for name in names {
                    if let Some(key) = self.inputs.bind_keys.get(&(*id, name.clone())) {
                        self.arena.intern_cell(CellKey::Binding(key.clone()));
                    }
                }
                for e in exprs {
                    self.walk_expr(e);
                }
            }
            Stmt::Assignment { name, expr, id, .. } => {
                if let Some(key) = self.inputs.bind_keys.get(&(*id, name.clone())) {
                    self.arena.intern_cell(CellKey::Binding(key.clone()));
                }
                self.walk_expr(expr);
            }
            Stmt::IndexAssign {
                obj, key, value, ..
            } => {
                self.walk_expr(obj);
                self.walk_expr(key);
                self.walk_expr(value);
            }
            Stmt::While {
                condition, body, ..
            } => {
                self.walk_expr(condition);
                self.walk(body);
            }
            Stmt::Do { body, .. } => self.walk(body),
            Stmt::If {
                condition,
                then_body,
                else_body,
                ..
            } => {
                self.walk_expr(condition);
                self.walk(then_body);
                self.walk(else_body);
            }
            Stmt::Print { exprs, .. } => {
                for e in exprs {
                    self.walk_expr(e);
                }
            }
            Stmt::Expr { expr, .. } => self.walk_expr(expr),
            Stmt::Return { value, .. } => {
                if let Some(e) = value {
                    self.walk_expr(e);
                }
            }
            Stmt::Break { .. } => {}
        }
    }

    fn walk_expr(&mut self, expr: &Expr) {
        match expr {
            Expr::Identifier { id, .. } => {
                if let Some(key) = self.inputs.ref_keys.get(id) {
                    self.arena.intern_cell(CellKey::Binding(key.clone()));
                }
            }
            Expr::Function { id, .. } => {
                if let Some(captures) = self.creation_captures.get(id) {
                    for key in captures.values() {
                        self.arena.intern_cell(CellKey::Binding(key.clone()));
                    }
                }
            }
            Expr::TableCtor { entries, .. } => {
                for (_, e) in entries {
                    self.walk_expr(e);
                }
            }
            Expr::Field { obj, .. } => self.walk_expr(obj),
            Expr::Index { obj, key, .. } => {
                self.walk_expr(obj);
                self.walk_expr(key);
            }
            Expr::UnaryOp { expr, .. } => self.walk_expr(expr),
            Expr::BinaryOp { left, right, .. } => {
                self.walk_expr(left);
                self.walk_expr(right);
            }
            Expr::Call { callee, args, .. } => {
                self.walk_expr(callee);
                for a in args {
                    self.walk_expr(a);
                }
            }
            _ => {}
        }
    }
}

pub(super) fn param_seed_allocs(
    facts: &OwnFacts,
    inputs: &OwnInputs<'_>,
) -> BTreeMap<InstanceId, BTreeSet<AllocId>> {
    let mut out: BTreeMap<InstanceId, BTreeSet<AllocId>> = BTreeMap::new();
    for (id, info) in inputs.instances {
        let Some(fn_node) = info.fn_node else {
            continue;
        };
        let depth = inputs.fn_body_depths.get(&fn_node).copied().unwrap_or(0);
        let mut rows: BTreeSet<AllocId> = BTreeSet::new();
        for param in &info.params {
            let key = BindingKey {
                depth,
                name: param.as_str().into(),
                generation: 0,
            };
            if let Some(seed) = facts.exit_allocs.get(id).and_then(|m| m.get(&key)) {
                rows.extend(seed.iter().copied());
            }
        }
        if !rows.is_empty() {
            out.insert(*id, rows);
        }
    }
    out
}

pub(super) fn reconcile(
    facts: &OwnFacts,
    instances: &BTreeMap<InstanceId, InstanceInfo>,
    fn_capture_owners: &BTreeMap<NodeId, BTreeMap<String, Option<NodeId>>>,
    fn_capture_depths: &BTreeMap<NodeId, BTreeMap<String, usize>>,
    param_seeds: &BTreeMap<InstanceId, BTreeSet<AllocId>>,
    own: &mut super::OwnershipState,
    diagnostics: &mut Vec<Diagnostic>,
) {
    diagnostics.extend(facts.refusals.iter().cloned());
    let mut pruned: BTreeSet<(Option<NodeId>, usize, String)> = BTreeSet::new();
    for (owner_fn, depth, name) in &own.poisoned_cell_frees {
        let mut entries: Vec<(&InstanceId, &BindingKey)> = Vec::new();
        let mut all_borrowers = true;
        for (inst, map) in &facts.cell_classes {
            let inst_owner = instances.get(inst).and_then(|info| info.fn_node);
            let captures_binding = inst_owner.is_some_and(|f| {
                fn_capture_depths.get(&f).and_then(|m| m.get(name)).copied() == Some(*depth)
                    && fn_capture_owners.get(&f).and_then(|m| m.get(name)).copied()
                        == Some(*owner_fn)
            });
            if inst_owner != *owner_fn && !captures_binding {
                continue;
            }
            for (key, class) in map {
                if key.depth != *depth || key.name.as_ref() != name.as_str() {
                    continue;
                }
                if *class != CellClass::BoxedBorrower {
                    all_borrowers = false;
                }
                entries.push((inst, key));
            }
        }
        if entries.is_empty() || !all_borrowers {
            continue;
        }
        if entries.iter().any(|(inst, key)| {
            let mut roots = sweep_roots(facts, inst, true);
            if let Some(seeds) = param_seeds.get(*inst) {
                roots.extend(seeds.iter().copied());
            }
            !still_housed_under(facts, inst, key, &roots, true)
        }) {
            continue;
        }
        pruned.insert((*owner_fn, *depth, name.clone()));
    }
    for key in pruned {
        own.poisoned_cell_frees.remove(&key);
    }
}
