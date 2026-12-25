// Card O1: the builder's driver — the read-only `OwnInputs` seam
// (Q-1's Step 5.5 hook), the demand-driven acyclic `InstanceId` DAG
// solve with per-instance summaries and the creator-instance upvalue
// bridge (Q-4), and the round loop that lets a callee's entry grow
// monotonically until nothing does. `reconcile` is the no-op O2
// lights per residual class.
//
// Termination: every join is monotone over a finite-height lattice,
// the call graph over instances is acyclic (in-call recursion is
// refused at expansion), and a callee re-solves only when its entry
// strictly grew — so the rounds converge to the unique least
// fixpoint regardless of the instance visit order (the visit order is
// `BTreeMap` order for determinism, never a program-order claim).
//
// The oracle's mutable state lives in `RefCell`s so the whole driver
// shares one borrow: a solve holds shared borrows only, and a nested
// demand-solve inside a transfer is just another shared borrow.
// (O7c: a pure move split the file three ways, zero behavior change —
// the input seam lives in `own_inputs.rs`, the verdict derivations in
// `own_derive.rs`.)

use super::BindingKey;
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

/// A callee's pending entry: the argument seeds joined so far, the
/// upvalue seeds routed from the creator's snapshots, and the entry
/// the instance was last solved with (staleness = a difference).
#[derive(Default)]
pub(super) struct Pending {
    pub(super) entry: EnvState,
    pub(super) upvals: BTreeMap<BindingKey, UpvalSeed>,
    pub(super) solved_with: Option<(EnvState, BTreeMap<BindingKey, UpvalSeed>)>,
}

/// The driver: owns the pending entries, the outcomes, the summaries
/// and the solving stack (all `RefCell`d — the solve and its nested
/// demand-solves share one borrow), and borrows the frozen arenas and
/// CFGs plus the per-instance precomputes.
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
    /// O2 (C-6): the routed foreign displacements' slots, accumulated
    /// across the re-solve rounds (the owner's own solve never sees a
    /// store — the displacement arrives through its entry seed).
    pub(super) routed_displaced: RefCell<BTreeMap<InstanceId, BTreeSet<(AllocId, SlotLane)>>>,
    /// O2 (C-6): the callee's argument-rooted displacements, recorded
    /// at the call site for the caller's borrowers.
    pub(super) caller_displaced: RefCell<BTreeMap<InstanceId, BTreeSet<(AllocId, SlotLane)>>>,
    /// O2 (C-6): the captured cells' overwrite-displaced rows, routed
    /// home to the keys' owners.
    pub(super) routed_capture_displaced: RefCell<BTreeMap<InstanceId, BTreeSet<AllocId>>>,
    pub(super) routed_capture_keys: RefCell<BTreeMap<InstanceId, BTreeSet<BindingKey>>>,
    /// O3b: the instance → (parent instance, call node) index — the
    /// ancestor walk climbs it to reach each caller's live borrowers
    /// (the parent instance's `children` map is keyed by the call node
    /// the kid was minted at; every kid is minted once, so the parent
    /// pair is unique).
    pub(super) parent_of: BTreeMap<InstanceId, (InstanceId, NodeId)>,
    /// P3d: the DIRECT parent index — the caller frame on the expansion
    /// stack at the kid's minting call site (stamped beside `children`,
    /// which keeps its P2e outermost anchor). The ancestor climbs read
    /// each hop's pre-call states at ITS OWN call site, so they walk
    /// this chain; `effects_for` and the dump stay on `parent_of`.
    pub(super) direct_parent_of: BTreeMap<InstanceId, (InstanceId, NodeId)>,
    /// O3b: the call expression → its enclosing statement — the
    /// ancestor walk's live/point-state lookup point (`Before(stmt)`;
    /// the CFG's points are statement-grained).
    pub(super) call_stmt: BTreeMap<NodeId, NodeId>,
    /// O3b: per instance, per statement, the bindings IN SCOPE there —
    /// the solve's environment model is flat (a cell's state rides
    /// every later point even after its binding's scope died), so the
    /// keep derivation filters the stale states through this map. The
    /// parameters and the captures are in scope for the whole body.
    pub(super) in_scope: BTreeMap<InstanceId, BTreeMap<NodeId, BTreeSet<BindingKey>>>,
    /// O5: per instance, per break statement, the crossed scopes'
    /// floor (the innermost enclosing loop's body depth).
    pub(super) break_floors: BTreeMap<InstanceId, BTreeMap<NodeId, usize>>,
    /// O5 (PF-4): per instance, the statements inside a gated arm
    /// (the walk's `arm_depth` mirror — see `gated_of`).
    pub(super) gated: BTreeMap<InstanceId, BTreeSet<NodeId>>,
}

impl<'a, 'u> Oracle<'a, 'u> {
    /// Solves one instance now (staleness having been checked by the
    /// caller): builds the entry, runs the passes, routes the
    /// cross-instance effects, and records the outcome.
    fn solve_now(&self, id: InstanceId) {
        {
            let stack = self.solving.borrow();
            if stack.contains(&id) {
                return; // re-entrancy guard (the DAG is acyclic; defensive)
            }
        }
        let entry = self.build_entry(id);
        let solver = self.build_solver(id);
        self.solving.borrow_mut().push(id);
        let output = solver.solve(&entry, self);
        self.solving.borrow_mut().pop();

        // O6 scratch (the un-blinding measurement): the caller-visible
        // surface of the previous solve — what effects_for consumed.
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
        // O6: the callee's growth dirties its callers — the
        // convergence-completeness half of the alias-call
        // un-blinding. A caller's transfer consumed the callee's
        // then-current surface (`effects_for` reads summary +
        // `displaced_slots`); a grown surface without a re-solve
        // would freeze stale evidence into the caller's states. All
        // joins are monotone, so the round loop converges (the
        // measured corpus A/B is byte-identical with the edge in).
        if let Some((old_s, old_d)) = &prev
            && (*old_s != summary || *old_d != displaced)
        {
            let mut dirty = self.dirty.borrow_mut();
            // O6: the outermost-anchor edge (the P2e flow — the
            // caller's transfer consumed the callee's surface through
            // `effects_for`, which reads the outermost `children`).
            if let Some(&(parent, _call)) = self.parent_of.get(&id) {
                dirty.insert(parent);
            }
            // P3d: the direct edge — the intermediate frames' own
            // transfers consumed the callee's summary too (their
            // `effects_for` reads ride the same outermost anchor), and
            // the derivation's ancestor climbs read THEIR pre-call
            // states as keep evidence. Without this edge a grown
            // callee summary would leave a stale intermediate frame
            // frozen between the callee and the anchor. All joins are
            // monotone, so the round loop still converges.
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

    /// Is the instance's pending entry grown past its last solve?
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

    /// Solves the instance if stale; answers its current summary.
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

    /// The instance's entry: the argument seeds joined with the
    /// upvalue seeds translated into this arena's cells.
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
        // The solver reads parameter cells BY CELL (the summary's
        // param lookups); the prep holds them by index (the seeding).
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

    /// Seeds a callee's pending entry from the caller's argument
    /// values and state: the parameter cells, the slots the args'
    /// allocations carry, and the allocations the caller's OTHER
    /// cells already borrow (the callee must not mistake them for
    /// fresh rows).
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
                    // Card P3e: a closure ARGUMENT carries its escaped
                    // faces into the callee's entry (the callee's own
                    // stores derive the escape-direction keeps).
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
        // O3a (A6): the live upvalue call seeding — the callee's
        // captured cells ride the creation snapshot ONCE (routed
        // through `route()`), so a caller mutation of the captured
        // rows between calls is invisible to the next call's entry,
        // and a nested callee's descendant slot tree was invisible
        // entirely (the entry seeding above is one level deep: only
        // the slots whose KEY alloc is an argument's). Join the
        // caller's CURRENT slot states over the transitive closure of
        // the args' allocs and the callee's captured keys' allocs —
        // monotone and idempotent (the join is a set union over a
        // finite lattice; the dirty marking re-solves only on strict
        // growth). A6's invariant: call 2 of `f(); f()` sees call 1's
        // mutations to the captured rows, and nested callees see the
        // full descendant slot tree O3b's keep derivation needs.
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

    /// Routes a solve's cross-instance effects: the creation
    /// snapshots become the fn instances' upvalue seeds; the foreign
    /// upvalue displacements join the owning instances' pending
    /// entries (the seed-level join keeps the route monotone).
    fn route(&self, id: InstanceId, output: &SolveOutput) {
        let mut to_dirty: Vec<InstanceId> = Vec::new();
        for (creation_expr, snaps) in &output.snapshots {
            // A1 (O1.5): the snapshot key IS the fn def node — the
            // checker's `fn_defs` are keyed by the `Expr::Function`
            // node id (`bind_function` binds the name to
            // `Some(expr.id())`), and every minted expansion of that
            // body carries the same node as its `fn_node`. The old
            // lookup detoured through `creation_envs`, which is keyed
            // by the *identifier* node that names the closure, so
            // every lookup missed and no upvalue seed ever routed
            // (H-1: every closure instance solved with `Uninit`
            // upvalue cells — empty `exit allocs` in P1/P2/P6c). The
            // seed join is monotone and the dirty mark fires only on
            // growth, so a re-solve with a grown snapshot re-routes
            // idempotently (H-12). Routing to every `fn_node`-matching
            // instance is the conservative cross-instance join
            // PF-O1.5-1 ruled: no creator link exists on an instance
            // (O3's precision item).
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
                            // C-6: the routed displacement records its
                            // slot at the owner — the owner's solve
                            // sees no store (the displacement arrives
                            // through this very seed).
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
        // C-6: a captured cell's overwrite detached its old housing —
        // route the rows home to the key's owner (the owner's
        // still-housed predicate reads them). O5 scratch: the keys
        // route too (the edge-frees derivation's overwrite exclusion).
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
    /// The call's joined effects over its callee instances: seed each
    /// callee's entry, solve it demand-driven, join its summary.
    fn effects_for(&self, call_id: NodeId, args: &[ExprVal], state: &EnvState) -> CallEffects {
        // Card P2e: the children map records each expanded call under
        // the OUTERMOST expansion frame of its episode — the checker's
        // `instance_stack.first()` (expand_call's registration), which
        // the lowerer's record view (impl_expr's `instance_chain
        // .first()`) reads the same way. This solve's body's call sites
        // therefore live under this instance's TOPMOST expansion
        // ancestor (the chain walk stops at the ROOT boundary), not
        // under the solving instance itself: a nested solve's calls
        // belong to its outermost expansion ancestor, and reading the
        // direct parent here found no children for a doubly-nested
        // expansion's inner calls (`RetEffect::NonTable`, empty allocs —
        // the slot evidence never landed and the store's displace-keep
        // went unplanned; the pinned `own_p2e_nested_return_*` faces'
        // UAF). The walk (not the solving stack) is the reliable mirror:
        // the round loop re-solves each instance on a fresh stack.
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
            // O2's Conflicted guard: a call with no minted kids (a
            // builtin, an ffi verb, any non-closure callee) has a
            // STATIC ret — constant across re-solves, so mapping it
            // to `NonTable` is monotone. `Unknown` here would map to
            // `MaybeMoved` (the O1.5 top) and classify any captured
            // cell fed by the call as `Conflicted` — a false refusal
            // on every scalar call and on ffi mints, whose cells stay
            // on the legacy path exactly as today. `NonTable` is
            // exact for the scalars and conservative-silent for the
            // table-valued mints (their classification is not this
            // card's ruled scope).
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
        // Card P3e: the call's escaped closure faces, joined over the
        // callee instances — the transport the caller binds.
        let mut ret_closure_faces: BTreeMap<BindingKey, CellVal> = BTreeMap::new();
        let mut upval_displaced: BTreeMap<BindingKey, BTreeSet<DisplaceSite>> = BTreeMap::new();
        // O6 (the alias-call un-blinding): the Fresh callees' exit
        // slot contents — the housing gap's heal (see CallEffects).
        let mut exit_slots: BTreeMap<(AllocId, SlotLane), SlotVal> = BTreeMap::new();
        for callee in children {
            self.seed_callee(callee, args, state);
            let summary = self.ensure_solved(callee);
            if let RetEffect::Fresh(set) = &summary.ret {
                let outcomes = self.outcomes.borrow();
                if let Some(out) = outcomes.get(&callee)
                    && let Some(exit) = &out.exit_state
                {
                    // The callee's EXIT state — the return value's
                    // slots exist only there (a ctor return evaluates
                    // during the return's transfer; the Before point
                    // predates it).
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
            // O2 (C-6): the callee's displacement of an
            // argument-rooted slot displaces the caller's borrowers'
            // housing too — the caller's own solve sees no store (the
            // store rode the call, through whatever alias spelling the
            // callee's body used).
            //
            // O2.5 (A3): the record is TRANSITIVE. The callee's full
            // displacement set is its own durable record joined with
            // what its own callees displaced under its args (the
            // multi-hop chain's second hop dies at the intermediate's
            // top-level filter otherwise), and the filter is the
            // caller-reachable closure — the transitive closure of the
            // args' allocs through the caller's current slot map — so
            // a descendant displacement (`local inner = t[0];
            // inner[0] = ...` displacing (a[0], 0)) reaches the caller
            // whose borrowers hang under it.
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
            // Card P3e: the kid's ret faces join the call's transport —
            // a grown face map participates in the summary equality, so
            // the dirty edges re-solve the callers exactly as a grown
            // `ret` does.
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

/// Runs the builder over the seam: the arenas and CFGs are built and
/// frozen, the instances' cells pre-interned, and the round loop
/// solves every dirty instance until a round solves nothing.
pub fn run(inputs: &OwnInputs<'_>) -> OwnFacts {
    let mut universe = OwnUniverse::for_instances(inputs.instances);
    let cfgs_map = build_cfgs(&mut universe, inputs.instances, inputs.ast);

    let creation_captures = build_creation_captures(inputs);
    let index_key_lanes = join_index_key_lanes(inputs);

    // The one mutable phase over the arenas: pre-intern every binding
    // cell the solve will name (reads, bindings, params, captures on
    // both sides of the bridge). After this the solve never interns.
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

    // O3b: the ancestor-walk indexes — every kid's (parent, call node)
    // pair (each kid is minted once, so the pair is unique) and every
    // call expression's enclosing statement (the CFG's points are
    // statement-grained; the walk keys the live/state lookups on it).
    let mut parent_of: BTreeMap<InstanceId, (InstanceId, NodeId)> = BTreeMap::new();
    for (parent, info) in inputs.instances {
        for (call, kids) in &info.children {
            for kid in kids {
                parent_of.insert(*kid, (*parent, *call));
            }
        }
    }
    // P3d: the direct-parent index — read off the stamped edges (the
    // caller frame on the expansion stack at each kid's minting call
    // site), parallel to the outermost-anchor `parent_of` above.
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
        // A5 (O1.5): release-active — the gate runs the release
        // binary, where `debug_assert!` compiles out and a
        // non-converging loop would spin unbounded. The joins are
        // monotone over a finite-height lattice and the instance DAG
        // is acyclic, so reaching the cap is an internal error: fail
        // loud.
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

/// Pre-interns one instance's binding cells: every read (`ref_keys`),
/// every binding (`bind_keys` over the body's statements), every
/// parameter, and the capture keys on both sides of the bridge (the
/// creator-side cells at creation sites, the callee-side cells for
/// the instance's own captures). The walk mirrors `own_cfg`'s scope
/// discipline — a nested `Expr::Function` body is another instance's
/// territory. Answers the parameter cells (one per parameter binding,
/// in the CALLEE's arena — the `CallSummary` rule).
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
    // The instance's own captures: the callee side of the bridge.
    for key in instance_capture_keys(inputs, info).into_values() {
        arena.intern_cell(CellKey::Binding(key));
    }
    let mut walker = InternWalker {
        inputs,
        arena,
        creation_captures,
    };
    walker.walk(body);
    // The parameters: the callee's decl keys, generation 0, at the
    // body's depth — exactly `map_call_args`'s rule.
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
                // The creation site: the captured cells live in THIS
                // instance (the creator).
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

/// The O2.5 reconcile's param-seed ground: per instance, the exit
/// rows of its parameter keys (the seeds the entry planted — the rows
/// whose frees the caller owns). Re-derives exactly `build_prep`'s
/// param-key rule; the reconcile's O_all roots join these so a param
/// borrower's teardown free stays suppressed.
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

/// The Step 5.5 reconciliation (O2 lights it): the fail-loud
/// refusals join the compile's diagnostics (the pipeline halts at
/// `Stage::Analyze` — before any lowering), and the still-housed
/// `BoxedBorrower` keys leave `poisoned_cell_frees` (C-2: the
/// teardown's second free half of the borrower-cell spellings
/// disappears; a displaced borrower stays — its detached row's only
/// free is the teardown).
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
    // O2.5 (A2): the reconcile's roots are the O_all set — the swept
    // BoxedOwner trees joined with every `Owned` exit row set and the
    // param seeds (the rows whose frees the caller owns, so a param
    // borrower's teardown free must stay suppressed).
    let mut pruned: BTreeSet<(Option<NodeId>, usize, String)> = BTreeSet::new();
    for (owner_fn, depth, name) in &own.poisoned_cell_frees {
        let mut entries: Vec<(&InstanceId, &BindingKey)> = Vec::new();
        let mut all_borrowers = true;
        for (inst, map) in &facts.cell_classes {
            let inst_owner = instances.get(inst).and_then(|info| info.fn_node);
            // Card P3g: the instance participates when its OWN fn owns
            // the poisoned binding — or when its fn CAPTURES that
            // binding at the poisoned depth (fail-closed: a missing
            // census entry never matches).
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
