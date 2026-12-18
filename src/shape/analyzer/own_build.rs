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

use super::BindingKey;
use super::own::{AllocId, CellId, CellKey, OwnArena, OwnUniverse, PointKey, SlotLane};
use super::own_cfg::OwnCfg;
use super::own_cfg::build_cfgs;
use super::own_facts::{CellClass, KeepShape, KeepVerdict, OwnFacts};
use super::own_solve::{
    BorrowSource, CallEffects, CalleeOracle, CellVal, DisplaceSite, EnvState, ExprVal,
    InstanceSummary, OwnState, ParamEffect, RetEffect, SlotVal, SolveOutput, Solver, UpvalSeed,
};
use crate::analysis::AnalysisContext;
use crate::ast::{Expr, NodeId, Stmt};
use crate::diag::Diagnostic;
use crate::shape::facts::{InstanceId, InstanceInfo, KeyLane};
use crate::surface::Surface;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

/// The builder's read-only input seam — everything the solve may
/// see, borrowed at Step 5.5 while both the converged `Analyzer`
/// evidence and the complete checker exports are alive. The bare
/// `usize` site indexes cross into `AllocId`s at the `ctor_alloc`
/// boundary and never appear inside the solve.
pub struct OwnInputs<'a> {
    pub ast: &'a [Stmt],
    pub sites: &'a BTreeMap<NodeId, usize>,
    pub origins: &'a BTreeMap<NodeId, NodeId>,
    pub ctor_lines: &'a [usize],
    pub instances: &'a BTreeMap<InstanceId, InstanceInfo>,
    pub fn_body_depths: &'a BTreeMap<NodeId, usize>,
    pub fn_capture_depths: &'a BTreeMap<NodeId, BTreeMap<String, usize>>,
    pub fn_capture_gens: &'a BTreeMap<NodeId, BTreeMap<String, u64>>,
    pub env_faces: &'a BTreeMap<NodeId, BTreeMap<String, crate::shape::Ty>>,
    pub env_face_depths: &'a BTreeMap<NodeId, BTreeMap<String, usize>>,
    pub env_face_gens: &'a BTreeMap<NodeId, BTreeMap<String, u64>>,
    pub ref_keys: &'a BTreeMap<NodeId, BindingKey>,
    pub bind_keys: &'a BTreeMap<(NodeId, String), BindingKey>,
    pub surface: Surface,
}

impl<'a> OwnInputs<'a> {
    /// Gathers the seam at Step 5.5: the analysis context (ast,
    /// sites, origins, ctor lines), the analyzer's converged evidence
    /// (the binding keys, the capture census, the surface), and the
    /// checker's complete exports (the instances and the env faces).
    pub(super) fn gather(
        ctx: &'a AnalysisContext<'a>,
        a: &'a super::Analyzer,
        chk: &'a super::checker::CheckFacts,
    ) -> OwnInputs<'a> {
        OwnInputs {
            ast: ctx.ast,
            sites: &ctx.sites,
            origins: &ctx.origins,
            ctor_lines: &ctx.ctor_lines,
            instances: &chk.instances,
            fn_body_depths: &a.fn_body_depths,
            fn_capture_depths: &a.fn_capture_depths,
            fn_capture_gens: &a.fn_capture_gens,
            env_faces: &chk.env_faces,
            env_face_depths: &chk.env_face_depths,
            env_face_gens: &chk.env_face_gens,
            ref_keys: &a.holds.ref_keys,
            bind_keys: &a.holds.bind_keys,
            surface: a.surface,
        }
    }
}

/// One instance's precomputed solve context.
struct Prep<'a> {
    stmts: BTreeMap<NodeId, &'a Stmt>,
    param_keys: Vec<BindingKey>,
    param_cells: BTreeMap<usize, CellId>,
    owned_keys: BTreeSet<BindingKey>,
    summary_allocs: BTreeSet<AllocId>,
    local_allocs: BTreeSet<AllocId>,
    conditional: BTreeSet<NodeId>,
}

/// A callee's pending entry: the argument seeds joined so far, the
/// upvalue seeds routed from the creator's snapshots, and the entry
/// the instance was last solved with (staleness = a difference).
#[derive(Default)]
struct Pending {
    entry: EnvState,
    upvals: BTreeMap<BindingKey, UpvalSeed>,
    solved_with: Option<(EnvState, BTreeMap<BindingKey, UpvalSeed>)>,
}

/// The driver: owns the pending entries, the outcomes, the summaries
/// and the solving stack (all `RefCell`d — the solve and its nested
/// demand-solves share one borrow), and borrows the frozen arenas and
/// CFGs plus the per-instance precomputes.
struct Oracle<'a, 'u> {
    inputs: &'a OwnInputs<'a>,
    arenas: BTreeMap<InstanceId, &'u OwnArena>,
    cfgs: BTreeMap<InstanceId, &'u OwnCfg>,
    prep: BTreeMap<InstanceId, Prep<'a>>,
    creation_captures: BTreeMap<NodeId, BTreeMap<String, BindingKey>>,
    index_key_lanes: BTreeMap<NodeId, KeyLane>,
    pending: RefCell<BTreeMap<InstanceId, Pending>>,
    outcomes: RefCell<BTreeMap<InstanceId, SolveOutput>>,
    summaries: RefCell<BTreeMap<InstanceId, InstanceSummary>>,
    dirty: RefCell<BTreeSet<InstanceId>>,
    solving: RefCell<Vec<InstanceId>>,
    /// O2 (C-6): the routed foreign displacements' slots, accumulated
    /// across the re-solve rounds (the owner's own solve never sees a
    /// store — the displacement arrives through its entry seed).
    routed_displaced: RefCell<BTreeMap<InstanceId, BTreeSet<(AllocId, SlotLane)>>>,
    /// O2 (C-6): the callee's argument-rooted displacements, recorded
    /// at the call site for the caller's borrowers.
    caller_displaced: RefCell<BTreeMap<InstanceId, BTreeSet<(AllocId, SlotLane)>>>,
    /// O2 (C-6): the captured cells' overwrite-displaced rows, routed
    /// home to the keys' owners.
    routed_capture_displaced: RefCell<BTreeMap<InstanceId, BTreeSet<AllocId>>>,
    /// O3b: the instance → (parent instance, call node) index — the
    /// ancestor walk climbs it to reach each caller's live borrowers
    /// (the parent instance's `children` map is keyed by the call node
    /// the kid was minted at; every kid is minted once, so the parent
    /// pair is unique).
    parent_of: BTreeMap<InstanceId, (InstanceId, NodeId)>,
    /// O3b: the call expression → its enclosing statement — the
    /// ancestor walk's live/point-state lookup point (`Before(stmt)`;
    /// the CFG's points are statement-grained).
    call_stmt: BTreeMap<NodeId, NodeId>,
    /// O3b: per instance, per statement, the bindings IN SCOPE there —
    /// the solve's environment model is flat (a cell's state rides
    /// every later point even after its binding's scope died), so the
    /// keep derivation filters the stale states through this map. The
    /// parameters and the captures are in scope for the whole body.
    in_scope: BTreeMap<InstanceId, BTreeMap<NodeId, BTreeSet<BindingKey>>>,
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

        self.route(id, &output);
        let summary = output.summary.clone();
        self.outcomes.borrow_mut().insert(id, output);
        self.summaries.borrow_mut().insert(id, summary);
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
        // still-housed predicate reads them).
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

    /// O3b: the derived `displace_keeps` — per instance, per
    /// displacing store, the LIVE borrowers the store's runtime
    /// reclaim would free, each an exact `BindingKey` verdict the
    /// lowerer resolves across the active scope stack (a callee's
    /// shadowing local cannot grab the wrong register).
    ///
    /// Two match faces, per borrower cell:
    /// * the KNOWN doomed set — the cell's rows hang in the transitive
    ///   closure of the store's known displaced rows (the pre-store
    ///   slot tree, closed at the store's own point);
    /// * the BLIND slots — the cell's borrow SOURCE names a slot the
    ///   store replaces whose contents the model has never seen (the
    ///   call-through return's housing gap). The runtime's
    ///   `mark_detached` makes such a keep exact: a kept row that was
    ///   never the occupant detaches nothing.
    ///
    /// The store's own base binding is excluded (the overwritten root
    /// — the container is stored INTO, not freed) unless it also
    /// borrows a strict descendant of the doomed set (a row beyond the
    /// directly displaced ones — a cycle the store really does free).
    /// The walks climb the parent chain to ROOT, expanding the doomed
    /// set through each ancestor's exact pre-call slot map, so a
    /// caller's borrower of a row displaced deep inside a callee is
    /// kept at the callee's store.
    fn derive_displace_keeps(&self, facts: &mut OwnFacts) {
        let outcomes = self.outcomes.borrow();
        for (id, output) in outcomes.iter() {
            let Some(arena) = self.arenas.get(id) else {
                continue;
            };
            for (stmt, event) in &output.store_events {
                // Card 7's law: a dynamic-key store is keepable only
                // through the ghost-chain route (the upvalue and
                // local-alias bases whose captured-cell chain carries
                // the borrower's ghost). A param-routed dynamic store
                // never matched that chain — the standing may-displace
                // fatal stays there until a card can see through the
                // arm.
                if event.dyn_lane && event.param_routed {
                    continue;
                }
                let mut keeps: BTreeMap<BindingKey, KeepShape> = BTreeMap::new();
                let mut doomed = event.doomed.clone();
                let mut blind = event.blind_slots.clone();
                // --- the in-instance borrowers ---
                //
                // The match rides the PRE-STORE point states alone —
                // deliberately flow-INSENSITIVE. The legacy frees
                // (the rebind releases, the exit releases, the temp
                // frees) were planned against the legacy planner's
                // flow-insensitive borrower domain, and they assume
                // every borrower of a doomed row is kept: a borrower
                // the liveness would kill (`outer = nil` right after
                // the store) still owns the release that frees its
                // row — killing its keep freed the row under that
                // release (measured `row_descendant_outlive_panic`
                // rc 134: "a borrower's death reached a row its
                // housing freed first"). The rebind precision the
                // liveness was meant to buy rides the ALLOCS test
                // instead: a rebound borrower's pre-store rows are
                // the new value's, never the doomed ones.
                if let Some(before) = arena.point_id(&PointKey::Before(*stmt)) {
                    let scoped = self.in_scope.get(id).and_then(|m| m.get(stmt));
                    if let Some(states) = output.point_states.get(&before) {
                        for (key, val) in states {
                            if !scoped.is_some_and(|set| set.contains(key)) {
                                continue;
                            }
                            if !self.borrows_doomed(val, &doomed, &blind) {
                                continue;
                            }
                            if self.is_overwritten_root(event, key, val) {
                                continue;
                            }
                            // PF-O3-SELF: the RHS's own borrower is
                            // spared by the runtime's `old == new`
                            // guard when its rows are the occupants
                            // the store replaces; only a strict
                            // descendant of a displaced row keeps.
                            if event.rhs_source.as_ref() == Some(key)
                                && val.allocs.iter().all(|a| {
                                    !doomed.contains(a) || event.displaced_allocs.contains(a)
                                })
                            {
                                continue;
                            }
                            keeps.insert(key.clone(), self.keep_shape(*id, key));
                        }
                    }
                }
                // --- the ancestor (caller-chain) live borrowers ---
                let mut anc = *id;
                while let Some((parent, call)) = self.parent_of.get(&anc).copied() {
                    let Some(parent_out) = outcomes.get(&parent) else {
                        break;
                    };
                    if let Some(slots) = parent_out.call_slots.get(&call) {
                        doomed = closure_over_slots(&doomed, slots);
                        blind.retain(|k| !slots.contains_key(k));
                    }
                    let Some(parent_arena) = self.arenas.get(&parent) else {
                        break;
                    };
                    let Some(enclosing) = self.call_stmt.get(&call).copied() else {
                        anc = parent;
                        continue;
                    };
                    let Some(before) = parent_arena.point_id(&PointKey::Before(enclosing)) else {
                        anc = parent;
                        continue;
                    };
                    // The ancestor match rides the pre-call point
                    // states alone (the same flow-insensitive
                    // coordination as the in-instance match above),
                    // filtered to the bindings in scope at the call.
                    if let Some(states) = parent_out.point_states.get(&before) {
                        let scoped = self.in_scope.get(&parent).and_then(|m| m.get(&enclosing));
                        for (key, val) in states {
                            if !scoped.is_some_and(|set| set.contains(key)) {
                                continue;
                            }
                            if !self.borrows_doomed(val, &doomed, &blind) {
                                continue;
                            }
                            keeps.insert(key.clone(), self.keep_shape(parent, key));
                        }
                    }
                    anc = parent;
                }
                if !keeps.is_empty() {
                    let verdicts = keeps
                        .into_iter()
                        .map(|(key, shape)| KeepVerdict { key, shape })
                        .collect();
                    facts
                        .displace_keeps
                        .entry(*id)
                        .or_default()
                        .insert(*stmt, verdicts);
                }
            }
        }
    }

    /// O4a fix 1: the interproc move poisons — a callee's
    /// param-moving store poisons the caller's argument binding at
    /// the call's statement. The solve's converged `ParamEffect`s
    /// are the source of truth (the shape side's `fn_moved_params`
    /// is name-keyed — the exact-key law forbids building this
    /// family on it); the ancestor walk climbs `parent_of` exactly
    /// as `derive_displace_keeps` does, and the argument's exact
    /// `BindingKey` rides the walk's own `ref_keys` resolution.
    fn derive_interproc_move_poisons(&self, facts: &mut OwnFacts) {
        let outcomes = self.outcomes.borrow();
        let call_args = collect_call_args(self.inputs.ast);
        for (callee, output) in outcomes.iter() {
            let Some((parent, call)) = self.parent_of.get(callee).copied() else {
                continue;
            };
            let Some(stmt) = self.call_stmt.get(&call).copied() else {
                continue;
            };
            let Some(args) = call_args.get(&call) else {
                continue;
            };
            for (i, effect) in output.summary.param_effects.iter().enumerate() {
                if effect.moved.is_empty() {
                    continue;
                }
                let Some(arg) = args.get(i) else {
                    continue;
                };
                let Some(key) = self.inputs.ref_keys.get(arg) else {
                    continue;
                };
                facts
                    .interproc_move_poisons
                    .entry(parent)
                    .or_default()
                    .entry(stmt)
                    .or_default()
                    .insert(key.clone());
            }
        }
    }

    /// O4a fix 2: the read-time refusals — the solve's verdict
    /// rendered. Arm A: a read of a binding whose cell state is
    /// `Moved` at the read — the interproc twin of the local
    /// `check_uses` law, worded identically (the parity pin). Arm B:
    /// a slot read whose loaded rows a scalar write already released
    /// (the detached-free class — the `p5c_u_nil` face). The
    /// mechanical safety invariant holds by construction and is
    /// asserted: a refusal may only name a binding whose cell the
    /// solve's own arena interned — the refusal is the solve's
    /// verdict rendered, never the walk's guess.
    fn derive_refusals(&self, out: &mut BTreeSet<(String, usize)>) {
        let outcomes = self.outcomes.borrow();
        for (id, output) in outcomes.iter() {
            let Some(arena) = self.arenas.get(id) else {
                continue;
            };
            for (line, key) in &output.moved_reads {
                debug_assert!(
                    arena.cell_id(&CellKey::Binding(key.clone())).is_some(),
                    "a moved-read refusal named a binding the solve's \
                     arena never interned",
                );
                out.insert((
                    format!(
                        "'{}' may be moved here — reads through a \
                         possibly-moved name are rejected at compile time",
                        key.name.as_ref()
                    ),
                    *line as usize,
                ));
            }
            for (line, owner, _base) in &output.released_reads {
                debug_assert!(
                    arena.cell_id(&CellKey::Binding(owner.clone())).is_some(),
                    "a released-read refusal named a binding the \
                     solve's arena never interned",
                );
                out.insert((
                    format!(
                        "load through a released row — '{}' is released \
                         while this read still loads its row through the \
                         housing",
                        owner.name.as_ref()
                    ),
                    *line as usize,
                ));
            }
        }
    }

    /// Does the cell borrow a doomed row (its rows hang in the doomed
    /// subtree) or name a blind slot (its row may be the unseen
    /// occupant the store replaces)?
    fn borrows_doomed(
        &self,
        val: &CellVal,
        doomed: &BTreeSet<AllocId>,
        blind: &BTreeSet<(AllocId, SlotLane)>,
    ) -> bool {
        if val.allocs.iter().any(|a| doomed.contains(a)) {
            return true;
        }
        matches!(&val.own, OwnState::Borrowed(sources) if sources
            .iter()
            .any(|s| matches!(s, BorrowSource::Slot { alloc, lane } if blind.contains(&(*alloc, lane.clone())))))
    }

    /// The exact overwritten root binding: the store's own base
    /// binding, unless it also borrows a strict descendant of the
    /// doomed set (a doomed row beyond the directly displaced ones).
    fn is_overwritten_root(
        &self,
        event: &super::own_solve::StoreEvent,
        key: &BindingKey,
        val: &CellVal,
    ) -> bool {
        event.obj_source.as_ref() == Some(key)
            && !val
                .allocs
                .iter()
                .any(|a| event.doomed.contains(a) && !event.displaced_allocs.contains(a))
    }

    /// The keep's shape: a key captured by a closure created at the
    /// carrying instance's walk depth lowers as the boxed cell's
    /// slot-0 row; every other binding lowers as its own register.
    /// The capture record is keyed by the capturing fn node with the
    /// CREATOR's walk depth — ROOT (no fn node) carries depth 0, so
    /// the ROOT-level capture cells are found through the same map.
    fn keep_shape(&self, inst: InstanceId, key: &BindingKey) -> KeepShape {
        let depth = self
            .inputs
            .instances
            .get(&inst)
            .and_then(|info| info.fn_node)
            .map(|f| self.inputs.fn_body_depths.get(&f).copied().unwrap_or(0))
            .unwrap_or(0);
        let boxed = self.inputs.fn_capture_depths.iter().any(|(f, caps)| {
            caps.get(key.name.as_ref())
                .is_some_and(|&d| d == depth && d == key.depth)
                && self
                    .inputs
                    .fn_capture_gens
                    .get(f)
                    .and_then(|g| g.get(key.name.as_ref()))
                    .copied()
                    .unwrap_or(0)
                    == key.generation
        });
        if boxed {
            KeepShape::Slot
        } else {
            KeepShape::Name(key.name.to_string())
        }
    }
    /// Assembles the transport facts from the converged outcomes.
    fn assemble(&self) -> OwnFacts {
        let mut facts = OwnFacts::empty();
        let lines = super::own_facts::line_index(self.inputs.ast);
        let captured: BTreeSet<BindingKey> = self
            .creation_captures
            .values()
            .flat_map(|m| m.values().cloned())
            .collect();
        let outcomes = self.outcomes.borrow();
        let mut mixed: BTreeMap<InstanceId, BTreeMap<BindingKey, u32>> = BTreeMap::new();
        // The snapshot-only face joins (A4's refusal scope): a
        // CONFLICTED lifetime join that the snapshots alone produce is
        // a simultaneous-capture conflict — refuse loud. A conflict
        // the WRITES introduce is a rebind epoch (the cell's face
        // changed over its lifetime) — the legacy rebind machinery
        // owns those faces until O4, and the lowerer's `!rebound`
        // guard keeps the boxed cell on the legacy path.
        let mut snapshot_class: BTreeMap<(InstanceId, BindingKey), CellClass> = BTreeMap::new();
        for (id, output) in outcomes.iter() {
            facts.summaries.insert(*id, output.summary.clone());
            facts.exit_states.insert(*id, output.exit_states.clone());
            facts.exit_allocs.insert(*id, output.exit_allocs.clone());
            // O3a (A8): the liveness observation window — the
            // def-killed live_in per reachable point, re-keyed from
            // the PointIds onto their PointKeys.
            let arena = self.arenas[id];
            let mut live_map: BTreeMap<PointKey, BTreeSet<CellId>> = BTreeMap::new();
            for (point, cells) in &output.live {
                live_map.insert(*arena.point_key(*point), cells.clone());
            }
            facts.live_in.insert(*id, live_map);
            if let Some(state) = &output.exit_state {
                facts.exit_slots.insert(*id, state.slots.clone());
            }
            let mut slots = output.displaced_slots.clone();
            if let Some(routed) = self.routed_displaced.borrow().get(id) {
                slots.extend(routed.iter().cloned());
            }
            if let Some(caller_side) = self.caller_displaced.borrow().get(id) {
                slots.extend(caller_side.iter().cloned());
            }
            facts.displaced_slots.insert(*id, slots);
            if let Some(routed) = self.routed_capture_displaced.borrow().get(id) {
                facts.capture_displaced_allocs.insert(*id, routed.clone());
            }
        }
        // O3b: the derived keeps — the per-store displacement records
        // and the converged liveness are in; every store's live
        // borrowers become exact `BindingKey` verdicts.
        self.derive_displace_keeps(&mut facts);
        // O4a fix 1: the interproc move poisons — the solve's
        // converged param effects name the call sites whose argument
        // bindings the callee's stores move.
        self.derive_interproc_move_poisons(&mut facts);
        // O4a fix 2: the read-time refusals — the solve's moved-read
        // and released-housing faces, rendered into the fail-loud
        // set below (the pipeline halts at `Stage::Analyze` — the
        // refusing programs never reach the lowerer).
        let mut refusals: BTreeSet<(String, usize)> = BTreeSet::new();
        self.derive_refusals(&mut refusals);
        for (id, output) in outcomes.iter() {
            // The owner-cell classification (O2-Q2): the FULL
            // lifetime join (A4/H-2) — the declaration and rebind
            // writes first, then the creation snapshots. Only
            // captured keys classify (the lowerer consults boxed
            // cells; non-captured locals stay off the dump).
            //
            // The provenance rule (measured P6c): a cell owns only
            // the rows its own instance minted — the local ctor
            // allocations — or received as `Fresh` returns. A row
            // minted elsewhere and passed in (a param seed, an
            // upvalue seed) stays the minting instance's: the
            // `BoxedOwner` flip on such a cell makes the box's
            // runtime sweep free a row the minting instance's own
            // root free frees too (the P6c factory double free).
            //
            // O2.5 (B2): the split is MONOTONE — a join that grows
            // `allocs` from ownable to ownable+foreign rises to
            // `Conflicted` (the write-driven conflict rides the
            // legacy rebind machinery via the lowerer's `!rebound`
            // guard), never sideways to `BoxedBorrower`.
            let ownable: BTreeSet<AllocId> = self
                .prep
                .get(id)
                .map(|p| p.local_allocs.clone())
                .unwrap_or_default();
            let class_of = |state: &OwnState, allocs: &BTreeSet<AllocId>| -> CellClass {
                if matches!(state, OwnState::Owned) && !allocs.is_empty() {
                    let any_ownable = allocs
                        .iter()
                        .any(|a| ownable.contains(a) || output.fresh_allocs.contains(a));
                    let any_foreign = allocs
                        .iter()
                        .any(|a| !ownable.contains(a) && !output.fresh_allocs.contains(a));
                    match (any_ownable, any_foreign) {
                        (true, true) => CellClass::Conflicted,
                        (false, true) => CellClass::BoxedBorrower,
                        _ => CellClass::BoxedOwner,
                    }
                } else {
                    CellClass::of_own_state(state)
                }
            };
            for (key, val) in &output.writes {
                if !captured.contains(key) {
                    continue;
                }
                let class = class_of(&val.own, &val.allocs);
                let entry = facts.cell_classes.entry(*id).or_default();
                let slot = entry.entry(key.clone()).or_insert(CellClass::Unclassified);
                *slot = CellClass::join(*slot, class);
            }
            for snaps in output.snapshots.values() {
                for (key, seed) in snaps {
                    let class = class_of(&seed.val.own, &seed.val.allocs);
                    let entry = facts.cell_classes.entry(*id).or_default();
                    let slot = entry.entry(key.clone()).or_insert(CellClass::Unclassified);
                    *slot = CellClass::join(*slot, class);
                    let snap = snapshot_class
                        .entry((*id, key.clone()))
                        .or_insert(CellClass::Unclassified);
                    *snap = CellClass::join(*snap, class);
                }
            }
            // The exit-free suppressions (O2-Q3): per instance, per
            // scope/diverting exit point, every binding whose state
            // borrows an upvalue. A `MaybeMoved` state whose rows
            // intersect the instance's upvalue seeds refuses loud.
            let arena = self.arenas[id];
            let cfg = self.cfgs[id];
            let upval_allocs: BTreeSet<AllocId> = self
                .pending
                .borrow()
                .get(id)
                .map(|p| {
                    p.upvals
                        .values()
                        .flat_map(|s| s.val.allocs.iter().copied())
                        .collect()
                })
                .unwrap_or_default();
            // O2.5 (A1/A2): the RootExit discharge's roots — the rows
            // the ENV teardown's sweep frees at this instance's exit
            // (the captured `BoxedOwner` cells' exit rows, minus the
            // capture-detached). The reachability test below walks
            // the undisplaced live slot edges out of these roots.
            let box_roots = sweep_roots(&facts, id, false);
            for point in cfg.rpo() {
                let Some(states) = output.point_states.get(point) else {
                    continue;
                };
                let pt = arena.point_key(*point);
                let candidate = match pt {
                    PointKey::FnExit(_) | PointKey::ArmExit { .. } => true,
                    PointKey::RootExit => true,
                    PointKey::Before(stmt) => matches!(
                        self.prep[id].stmts.get(stmt),
                        Some(Stmt::Return { .. } | Stmt::Break { .. })
                    ),
                    _ => false,
                };
                if !candidate {
                    continue;
                }
                for (key, val) in states {
                    match &val.own {
                        OwnState::Borrowed(sources) => {
                            // The alias-of-upvalue class (O2-Q3): any
                            // exit whose carrier borrows an upvalue
                            // discharges the free. At the ROOT exit
                            // the still-housed SLOT borrowers join
                            // (C-6, measured): the env teardown's
                            // sweep frees the owner's tree without
                            // the root plan's borrower keeps, so a
                            // still-housed borrower's death free
                            // double-frees the row it borrows
                            // (c5run/p5live at the cut SHAs — the
                            // detached borrowers stay: their row's
                            // only free is their own death free, the
                            // subset test fails and they are not
                            // suppressed).
                            //
                            // O2.5 (A1/A2): the discharge is
                            // ALL-SOURCES, and the slot coverage is
                            // the G_live reachability — every source
                            // must be an upvalue (whose box teardown
                            // frees the row) or a live undisplaced
                            // slot edge whose housing hangs in a
                            // swept tree reachable from the
                            // BoxedOwner roots. The per-source test
                            // replaces the 1-hop `covered_by_owner_box`
                            // (a depth-2 descendant's housing hung two
                            // hops deep in the owner's tree and the
                            // 1-hop test missed it — S1d's measured
                            // DOUBLE FREE) and closes the mixed-branch
                            // leak (`.any` discharged a free whose
                            // OTHER branch's row nothing sweeps).
                            let suppress = if matches!(pt, PointKey::RootExit) {
                                !sources.is_empty()
                                    && sources.iter().all(|s| match s {
                                        BorrowSource::Upval { .. } => true,
                                        BorrowSource::Slot { alloc, lane } => {
                                            let Some(sv) = live_exit_slot(&facts, id, *alloc, lane)
                                            else {
                                                return false;
                                            };
                                            if let Some(rows) =
                                                facts.exit_allocs.get(id).and_then(|m| m.get(key))
                                                && !rows.iter().all(|a| sv.allocs.contains(a))
                                            {
                                                return false;
                                            }
                                            reachable_from(&facts, id, &box_roots, *alloc)
                                        }
                                        _ => false,
                                    })
                            } else {
                                !sources.is_empty()
                                    && sources
                                        .iter()
                                        .all(|s| matches!(s, BorrowSource::Upval { .. }))
                            };
                            if suppress {
                                facts
                                    .suppressed_exit_frees
                                    .entry(*id)
                                    .or_default()
                                    .entry(*pt)
                                    .or_default()
                                    .insert(key.clone());
                            }
                        }
                        OwnState::MaybeMoved
                            if val.allocs.iter().any(|a| upval_allocs.contains(a)) =>
                        {
                            let line = match pt {
                                PointKey::FnExit(f) | PointKey::Before(f) => {
                                    lines.get(f).copied().unwrap_or(0)
                                }
                                PointKey::ArmExit { node, .. } => {
                                    lines.get(node).copied().unwrap_or(0)
                                }
                                _ => 0,
                            };
                            mixed
                                .entry(*id)
                                .or_default()
                                .entry(key.clone())
                                .or_insert(line);
                        }
                        _ => {}
                    }
                }
            }
            // The C-1 rebind suppressions ride the outcomes directly.
            if !output.rebind_suppressions.is_empty() {
                facts
                    .suppressed_rebind_releases
                    .insert(*id, output.rebind_suppressions.clone());
            }
            // The MaybeMoved pre-rebind states refuse through the
            // same upvalue-intersection test.
            for (stmt, keys) in &output.mixed_rebinds {
                for key in keys {
                    let intersects = output
                        .point_states
                        .iter()
                        .filter(|(p, _)| {
                            matches!(arena.point_key(**p), PointKey::Before(s) if s == stmt)
                        })
                        .any(|(_, states)| {
                            states
                                .get(key)
                                .is_some_and(|v| v.allocs.iter().any(|a| upval_allocs.contains(a)))
                        });
                    if intersects {
                        let line = lines.get(stmt).copied().unwrap_or(0);
                        mixed
                            .entry(*id)
                            .or_default()
                            .entry(key.clone())
                            .or_insert(line);
                    }
                }
            }
        }
        // The fail-loud refusals: a captured cell whose lifetime join
        // is `Conflicted` (owned on one path, borrowed on another),
        // the O4a read-policy faces above, and the mixed
        // exits/rebinds. Deterministic order, one diagnostic per
        // (text, line) — a body shared across instances refuses once.
        for (_, keys) in mixed {
            // O2.5 (B3): each key's diagnostic carries the line ITS
            // exit recorded — the first key's line named every mixed
            // key in the instance.
            for (key, line) in keys {
                refusals.insert((
                    format!(
                        "cannot statically decide ownership of '{}' at scope \
                         exit — the alias of the captured cell owns a fresh \
                         row on one path and borrows the cell on another",
                        key.name.as_ref()
                    ),
                    line as usize,
                ));
            }
        }
        for (id, map) in &facts.cell_classes {
            for (key, class) in map {
                if *class != CellClass::Conflicted {
                    continue;
                }
                // A4's refusal scope: only the snapshots' SIMULTANEOUS
                // conflict refuses — a write-driven (rebind-epoch)
                // conflict rides the legacy rebind machinery until O4
                // (the lowerer's `!rebound` guard keeps the boxed cell
                // on the legacy path).
                if snapshot_class.get(&(*id, key.clone())) != Some(&CellClass::Conflicted) {
                    continue;
                }
                let line = self
                    .creation_captures
                    .iter()
                    .find(|(_, caps)| caps.values().any(|k| k == key))
                    .and_then(|(fn_node, _)| lines.get(fn_node).copied())
                    .unwrap_or(0);
                refusals.insert((
                    format!(
                        "'{}' is captured with conflicting ownership faces \
                         — the cell owns its row on one path and borrows \
                         it on another",
                        key.name.as_ref()
                    ),
                    line as usize,
                ));
            }
        }
        for (text, line) in refusals {
            facts
                .refusals
                .push(Diagnostic::lifetime(text).with_site(Some(line)));
        }
        facts
    }
}

/// The transitive closure of `seeds` over `slots`' housing edges: a
/// row housed in a seeded row's slots is doomed with it.
fn closure_over_slots(
    seeds: &BTreeSet<AllocId>,
    slots: &BTreeMap<(AllocId, SlotLane), SlotVal>,
) -> BTreeSet<AllocId> {
    let mut out = seeds.clone();
    let mut queue: Vec<AllocId> = seeds.iter().copied().collect();
    while let Some(a) = queue.pop() {
        for ((alloc, _), sv) in slots {
            if *alloc != a {
                continue;
            }
            for b in &sv.allocs {
                if out.insert(*b) {
                    queue.push(*b);
                }
            }
        }
    }
    out
}

/// Indexes a body: every call expression → its enclosing statement
/// (nested fn bodies are other instances' territory — their calls map
/// in their own instance's walk).
fn index_call_stmts(body: &[Stmt], call_stmt: &mut BTreeMap<NodeId, NodeId>) {
    for stmt in body {
        index_call_stmt(stmt, stmt.id(), call_stmt);
    }
}

/// The call expression → its argument expression ids (one AST walk;
/// nested functions are other instances' territory — not descended;
/// the O4a poison derivation resolves the arguments' exact
/// `BindingKey`s through the walk's `ref_keys`).
struct CallArgCollector {
    out: BTreeMap<NodeId, Vec<NodeId>>,
}

impl crate::visit::Visitor for CallArgCollector {
    type Break = std::convert::Infallible;

    fn visit_call(
        &mut self,
        _callee: &Expr,
        args: &[Expr],
        id: NodeId,
    ) -> Result<(), std::convert::Infallible> {
        self.out.insert(id, args.iter().map(|a| a.id()).collect());
        for a in args {
            crate::visit::walk_expr(self, a)?;
        }
        Ok(())
    }

    fn visit_function(
        &mut self,
        _params: &[String],
        _body: &[Stmt],
        _id: NodeId,
    ) -> Result<(), std::convert::Infallible> {
        Ok(())
    }
}

fn collect_call_args(ast: &[Stmt]) -> BTreeMap<NodeId, Vec<NodeId>> {
    let mut v = CallArgCollector {
        out: BTreeMap::new(),
    };
    let _ = crate::visit::walk_stmts(&mut v, ast);
    v.out
}

fn index_call_stmt(stmt: &Stmt, enclosing: NodeId, call_stmt: &mut BTreeMap<NodeId, NodeId>) {
    match stmt {
        Stmt::LocalDecl { exprs, .. } => {
            for e in exprs {
                index_call_expr(e, enclosing, call_stmt);
            }
        }
        Stmt::Assignment { expr, .. } => index_call_expr(expr, enclosing, call_stmt),
        Stmt::IndexAssign {
            obj, key, value, ..
        } => {
            index_call_expr(obj, enclosing, call_stmt);
            index_call_expr(key, enclosing, call_stmt);
            index_call_expr(value, enclosing, call_stmt);
        }
        Stmt::While {
            condition, body, ..
        } => {
            index_call_expr(condition, enclosing, call_stmt);
            index_call_stmts(body, call_stmt);
        }
        Stmt::Do { body, .. } => index_call_stmts(body, call_stmt),
        Stmt::If {
            condition,
            then_body,
            else_body,
            ..
        } => {
            index_call_expr(condition, enclosing, call_stmt);
            index_call_stmts(then_body, call_stmt);
            index_call_stmts(else_body, call_stmt);
        }
        Stmt::Print { exprs, .. } => {
            for e in exprs {
                index_call_expr(e, enclosing, call_stmt);
            }
        }
        Stmt::Expr { expr, .. } => index_call_expr(expr, enclosing, call_stmt),
        Stmt::Return { value, .. } => {
            if let Some(e) = value {
                index_call_expr(e, enclosing, call_stmt);
            }
        }
        Stmt::Break { .. } => {}
    }
}

fn index_call_expr(expr: &Expr, enclosing: NodeId, call_stmt: &mut BTreeMap<NodeId, NodeId>) {
    match expr {
        Expr::Call {
            id, callee, args, ..
        } => {
            call_stmt.insert(*id, enclosing);
            index_call_expr(callee, enclosing, call_stmt);
            for a in args {
                index_call_expr(a, enclosing, call_stmt);
            }
        }
        Expr::TableCtor { entries, .. } => {
            for (_, e) in entries {
                index_call_expr(e, enclosing, call_stmt);
            }
        }
        Expr::Field { obj, .. } => index_call_expr(obj, enclosing, call_stmt),
        Expr::Index { obj, key, .. } => {
            index_call_expr(obj, enclosing, call_stmt);
            index_call_expr(key, enclosing, call_stmt);
        }
        Expr::UnaryOp { expr, .. } => index_call_expr(expr, enclosing, call_stmt),
        Expr::BinaryOp { left, right, .. } => {
            index_call_expr(left, enclosing, call_stmt);
            index_call_expr(right, enclosing, call_stmt);
        }
        // A nested fn body is another instance's territory.
        Expr::Function { .. } => {}
        _ => {}
    }
}

/// Per instance, per statement: the bindings in scope there. The
/// parameters and the captures ride the whole body; a declared binding
/// joins its block's scope from its declaration onward; the block
/// bodies (do/while/if arms) each scope their own declarations. The
/// nested fn bodies are other instances' territory (their statements
/// never appear in this body).
fn scope_map_of(
    inputs: &OwnInputs<'_>,
    info: &InstanceInfo,
    body: &[Stmt],
) -> BTreeMap<NodeId, BTreeSet<BindingKey>> {
    let mut base: BTreeSet<BindingKey> =
        instance_capture_keys(inputs, info).into_values().collect();
    if let Some(f) = info.fn_node {
        let depth = inputs.fn_body_depths.get(&f).copied().unwrap_or(0);
        for p in &info.params {
            base.insert(BindingKey {
                depth,
                name: p.as_str().into(),
                generation: 0,
            });
        }
    }
    let mut out = BTreeMap::new();
    let mut stack: Vec<BTreeSet<BindingKey>> = vec![base];
    walk_scope_stmts(inputs, body, &mut stack, &mut out);
    out
}

fn walk_scope_stmts(
    inputs: &OwnInputs<'_>,
    body: &[Stmt],
    stack: &mut Vec<BTreeSet<BindingKey>>,
    out: &mut BTreeMap<NodeId, BTreeSet<BindingKey>>,
) {
    for stmt in body {
        let mut set: BTreeSet<BindingKey> = BTreeSet::new();
        for scope in stack.iter() {
            set.extend(scope.iter().cloned());
        }
        out.insert(stmt.id(), set);
        match stmt {
            Stmt::LocalDecl { names, id, .. } => {
                for name in names {
                    if let Some(key) = inputs.bind_keys.get(&(*id, name.clone())) {
                        stack
                            .last_mut()
                            .expect("the body's scope is always stacked")
                            .insert(key.clone());
                    }
                }
            }
            Stmt::Assignment { name, id, .. } => {
                if let Some(key) = inputs.bind_keys.get(&(*id, name.clone())) {
                    stack
                        .last_mut()
                        .expect("the body's scope is always stacked")
                        .insert(key.clone());
                }
            }
            _ => {}
        }
        match stmt {
            Stmt::While { body: inner, .. } => {
                stack.push(BTreeSet::new());
                walk_scope_stmts(inputs, inner, stack, out);
                stack.pop();
            }
            Stmt::Do { body: inner, .. } => {
                stack.push(BTreeSet::new());
                walk_scope_stmts(inputs, inner, stack, out);
                stack.pop();
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                stack.push(BTreeSet::new());
                walk_scope_stmts(inputs, then_body, stack, out);
                stack.pop();
                stack.push(BTreeSet::new());
                walk_scope_stmts(inputs, else_body, stack, out);
                stack.pop();
            }
            _ => {}
        }
    }
}

impl CalleeOracle for Oracle<'_, '_> {
    /// The call's joined effects over its callee instances: seed each
    /// callee's entry, solve it demand-driven, join its summary.
    fn effects_for(&self, call_id: NodeId, args: &[ExprVal], state: &EnvState) -> CallEffects {
        let caller = self
            .solving
            .borrow()
            .last()
            .copied()
            .unwrap_or(InstanceId::ROOT);
        let children: Vec<InstanceId> = self
            .inputs
            .instances
            .get(&caller)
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
                upval_displaced: BTreeMap::new(),
            };
        }
        let mut param_effects: Vec<ParamEffect> = Vec::new();
        let mut ret = RetEffect::NonTable;
        let mut ret_allocs: BTreeSet<AllocId> = BTreeSet::new();
        let mut upval_displaced: BTreeMap<BindingKey, BTreeSet<DisplaceSite>> = BTreeMap::new();
        for callee in children {
            self.seed_callee(callee, args, state);
            let summary = self.ensure_solved(callee);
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
            upval_displaced,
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
    let mut call_stmt: BTreeMap<NodeId, NodeId> = BTreeMap::new();
    let mut in_scope: BTreeMap<InstanceId, BTreeMap<NodeId, BTreeSet<BindingKey>>> =
        BTreeMap::new();
    for (id, info) in inputs.instances {
        let body: &[Stmt] = match info.fn_node {
            None => inputs.ast,
            Some(_) => &info.body,
        };
        index_call_stmts(body, &mut call_stmt);
        in_scope.insert(*id, scope_map_of(inputs, info, body));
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
        parent_of,
        call_stmt,
        in_scope,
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

/// The capture census the solver reads at creation sites: per fn
/// expression node, the creator-chain `BindingKey` per captured name.
fn build_creation_captures(
    inputs: &OwnInputs<'_>,
) -> BTreeMap<NodeId, BTreeMap<String, BindingKey>> {
    let mut out = BTreeMap::new();
    for (fn_node, depths) in inputs.fn_capture_depths {
        let gens = inputs.fn_capture_gens.get(fn_node);
        let mut map = BTreeMap::new();
        for (name, depth) in depths {
            let generation = gens.and_then(|g| g.get(name).copied()).unwrap_or(0);
            map.insert(
                name.clone(),
                BindingKey {
                    depth: *depth,
                    name: name.as_str().into(),
                    generation,
                },
            );
        }
        out.insert(*fn_node, map);
    }
    out
}

/// The per-instance `index_key_lanes` joined into one view — the
/// lane of an index key is a property of the key expression's type,
/// and the monomorphism law keeps every instance of a body in
/// agreement, so the join cannot conflict.
fn join_index_key_lanes(inputs: &OwnInputs<'_>) -> BTreeMap<NodeId, KeyLane> {
    let mut out = BTreeMap::new();
    for info in inputs.instances.values() {
        for (node, lane) in &info.index_key_lanes {
            out.insert(*node, *lane);
        }
    }
    out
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

fn instance_capture_keys(
    inputs: &OwnInputs<'_>,
    info: &InstanceInfo,
) -> BTreeMap<String, BindingKey> {
    let Some(fn_node) = info.fn_node else {
        return BTreeMap::new();
    };
    let Some(depths) = inputs.fn_capture_depths.get(&fn_node) else {
        return BTreeMap::new();
    };
    let gens = inputs.fn_capture_gens.get(&fn_node);
    depths
        .iter()
        .map(|(name, depth)| {
            (
                name.clone(),
                BindingKey {
                    depth: *depth,
                    name: name.as_str().into(),
                    generation: gens.and_then(|g| g.get(name).copied()).unwrap_or(0),
                },
            )
        })
        .collect()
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

/// Builds one instance's precomputes: the statement index, the
/// conditional-statement set, the loop-nested (summary) and local
/// allocations, the parameter keys, and the owned-key set.
fn build_prep<'a>(
    inputs: &OwnInputs<'a>,
    info: &'a InstanceInfo,
    param_cells: &BTreeMap<usize, CellId>,
) -> Prep<'a> {
    let body: &'a [Stmt] = match info.fn_node {
        None => inputs.ast,
        Some(_) => &info.body,
    };
    let mut stmts = BTreeMap::new();
    let mut conditional = BTreeSet::new();
    let mut summary_allocs = BTreeSet::new();
    let mut local_allocs = BTreeSet::new();
    index_body(
        inputs,
        body,
        false,
        &mut stmts,
        &mut conditional,
        &mut summary_allocs,
        &mut local_allocs,
    );
    let param_keys: Vec<BindingKey> = match info.fn_node {
        None => Vec::new(),
        Some(f) => {
            let depth = inputs.fn_body_depths.get(&f).copied().unwrap_or(0);
            info.params
                .iter()
                .map(|p| BindingKey {
                    depth,
                    name: p.as_str().into(),
                    generation: 0,
                })
                .collect()
        }
    };
    let owned_keys = owned_keys_of(inputs, &stmts, &param_keys);
    Prep {
        stmts,
        param_keys,
        param_cells: param_cells.clone(),
        owned_keys,
        summary_allocs,
        local_allocs,
        conditional,
    }
}

/// Indexes the body: every statement (skipping nested fn bodies —
/// another instance's territory), whether it sits in a loop's
/// extent, and every ctor allocation's summary-ness.
#[allow(clippy::too_many_arguments)]
fn index_body<'a>(
    inputs: &OwnInputs<'_>,
    body: &'a [Stmt],
    in_loop: bool,
    stmts: &mut BTreeMap<NodeId, &'a Stmt>,
    conditional: &mut BTreeSet<NodeId>,
    summary_allocs: &mut BTreeSet<AllocId>,
    local_allocs: &mut BTreeSet<AllocId>,
) {
    for stmt in body {
        let id = stmt.id();
        stmts.insert(id, stmt);
        if in_loop {
            conditional.insert(id);
        }
        collect_ctor_allocs(inputs, stmt, summary_allocs, local_allocs, in_loop);
        match stmt {
            Stmt::While { body, .. } => {
                index_body(
                    inputs,
                    body,
                    true,
                    stmts,
                    conditional,
                    summary_allocs,
                    local_allocs,
                );
            }
            Stmt::Do { body, .. } => {
                index_body(
                    inputs,
                    body,
                    in_loop,
                    stmts,
                    conditional,
                    summary_allocs,
                    local_allocs,
                );
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                index_body(
                    inputs,
                    then_body,
                    in_loop,
                    stmts,
                    conditional,
                    summary_allocs,
                    local_allocs,
                );
                index_body(
                    inputs,
                    else_body,
                    in_loop,
                    stmts,
                    conditional,
                    summary_allocs,
                    local_allocs,
                );
            }
            _ => {}
        }
    }
}

/// The ctor allocations an expression names (its own and its
/// nested entries' — a nested ctor is an entry of the outer one and
/// is its own allocation).
fn collect_ctor_allocs(
    inputs: &OwnInputs<'_>,
    stmt: &Stmt,
    summary_allocs: &mut BTreeSet<AllocId>,
    local_allocs: &mut BTreeSet<AllocId>,
    in_loop: bool,
) {
    match stmt {
        Stmt::LocalDecl { exprs, .. } => {
            for e in exprs {
                collect_ctor_allocs_expr(inputs, e, summary_allocs, local_allocs, in_loop);
            }
        }
        Stmt::Assignment { expr, .. } => {
            collect_ctor_allocs_expr(inputs, expr, summary_allocs, local_allocs, in_loop);
        }
        Stmt::IndexAssign {
            obj, key, value, ..
        } => {
            collect_ctor_allocs_expr(inputs, obj, summary_allocs, local_allocs, in_loop);
            collect_ctor_allocs_expr(inputs, key, summary_allocs, local_allocs, in_loop);
            collect_ctor_allocs_expr(inputs, value, summary_allocs, local_allocs, in_loop);
        }
        Stmt::While {
            condition, body, ..
        } => {
            collect_ctor_allocs_expr(inputs, condition, summary_allocs, local_allocs, true);
            for s in body {
                collect_ctor_allocs(inputs, s, summary_allocs, local_allocs, true);
            }
        }
        Stmt::Do { body, .. } => {
            for s in body {
                collect_ctor_allocs(inputs, s, summary_allocs, local_allocs, in_loop);
            }
        }
        Stmt::If {
            condition,
            then_body,
            else_body,
            ..
        } => {
            collect_ctor_allocs_expr(inputs, condition, summary_allocs, local_allocs, in_loop);
            for s in then_body {
                collect_ctor_allocs(inputs, s, summary_allocs, local_allocs, in_loop);
            }
            for s in else_body {
                collect_ctor_allocs(inputs, s, summary_allocs, local_allocs, in_loop);
            }
        }
        Stmt::Print { exprs, .. } => {
            for e in exprs {
                collect_ctor_allocs_expr(inputs, e, summary_allocs, local_allocs, in_loop);
            }
        }
        Stmt::Expr { expr, .. } => {
            collect_ctor_allocs_expr(inputs, expr, summary_allocs, local_allocs, in_loop);
        }
        Stmt::Return { value, .. } => {
            if let Some(e) = value {
                collect_ctor_allocs_expr(inputs, e, summary_allocs, local_allocs, in_loop);
            }
        }
        Stmt::Break { .. } => {}
    }
}

fn collect_ctor_allocs_expr(
    inputs: &OwnInputs<'_>,
    expr: &Expr,
    summary_allocs: &mut BTreeSet<AllocId>,
    local_allocs: &mut BTreeSet<AllocId>,
    in_loop: bool,
) {
    match expr {
        Expr::TableCtor { id, entries, .. } => {
            if let Some(alloc) = ctor_alloc_of(inputs, *id) {
                if in_loop {
                    summary_allocs.insert(alloc);
                }
                local_allocs.insert(alloc);
            }
            for (_, e) in entries {
                collect_ctor_allocs_expr(inputs, e, summary_allocs, local_allocs, in_loop);
            }
        }
        Expr::Field { obj, .. } => {
            collect_ctor_allocs_expr(inputs, obj, summary_allocs, local_allocs, in_loop)
        }
        Expr::Index { obj, key, .. } => {
            collect_ctor_allocs_expr(inputs, obj, summary_allocs, local_allocs, in_loop);
            collect_ctor_allocs_expr(inputs, key, summary_allocs, local_allocs, in_loop);
        }
        Expr::UnaryOp { expr, .. } => {
            collect_ctor_allocs_expr(inputs, expr, summary_allocs, local_allocs, in_loop)
        }
        Expr::BinaryOp { left, right, .. } => {
            collect_ctor_allocs_expr(inputs, left, summary_allocs, local_allocs, in_loop);
            collect_ctor_allocs_expr(inputs, right, summary_allocs, local_allocs, in_loop);
        }
        Expr::Call { callee, args, .. } => {
            collect_ctor_allocs_expr(inputs, callee, summary_allocs, local_allocs, in_loop);
            for a in args {
                collect_ctor_allocs_expr(inputs, a, summary_allocs, local_allocs, in_loop);
            }
        }
        Expr::Identifier { .. }
        | Expr::Integer { .. }
        | Expr::Float { .. }
        | Expr::Boolean { .. }
        | Expr::String { .. }
        | Expr::Nil { .. }
        | Expr::SysAllocCount { .. }
        | Expr::SysExecCount { .. }
        | Expr::FfiModule { .. }
        | Expr::AsyncModule { .. }
        | Expr::Function { .. } => {}
    }
}

/// The ctor node's allocation — the shared Origin Separation Law-legal
/// lookup (`own::ctor_alloc_of`), read off the builder's inputs.
fn ctor_alloc_of(inputs: &OwnInputs<'_>, id: NodeId) -> Option<AllocId> {
    super::own::ctor_alloc_of(inputs.sites, inputs.origins, id)
}

/// The owned-key set: every binding this body declares (the
/// `bind_keys` entries keyed at its statements) plus its parameters.
fn owned_keys_of(
    inputs: &OwnInputs<'_>,
    stmts: &BTreeMap<NodeId, &Stmt>,
    param_keys: &[BindingKey],
) -> BTreeSet<BindingKey> {
    let mut out: BTreeSet<BindingKey> = param_keys.iter().cloned().collect();
    for stmt_id in stmts.keys() {
        for ((stmt, _name), key) in inputs.bind_keys.range((*stmt_id, String::new())..) {
            if *stmt != *stmt_id {
                break;
            }
            out.insert(key.clone());
        }
    }
    out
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
    param_seeds: &BTreeMap<InstanceId, BTreeSet<AllocId>>,
    own: &mut super::OwnershipState,
    diagnostics: &mut Vec<Diagnostic>,
) {
    diagnostics.extend(facts.refusals.iter().cloned());
    // O2.5 (A2): the reconcile's roots are the O_all set — the swept
    // BoxedOwner trees joined with every `Owned` exit row set and the
    // param seeds (the rows whose frees the caller owns, so a param
    // borrower's teardown free must stay suppressed).
    let mut pruned: BTreeSet<(usize, String)> = BTreeSet::new();
    for (depth, name) in &own.poisoned_cell_frees {
        let mut entries: Vec<(&InstanceId, &BindingKey)> = Vec::new();
        let mut all_borrowers = true;
        for (inst, map) in &facts.cell_classes {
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
        pruned.insert((*depth, name.clone()));
    }
    for key in pruned {
        own.poisoned_cell_frees.remove(&key);
    }
}

/// The O2.5 G_live edge test (A1/A2): the exit slot `(alloc, lane)`
/// is a live housing edge iff no captured-cell overwrite detached its
/// housing, the durable displacement record never named it, the exit
/// slot exists with an empty `displaced_by`, and it still holds rows.
fn live_exit_slot<'f>(
    facts: &'f OwnFacts,
    inst: &InstanceId,
    alloc: AllocId,
    lane: &SlotLane,
) -> Option<&'f SlotVal> {
    if facts
        .capture_displaced_allocs
        .get(inst)
        .is_some_and(|d| d.contains(&alloc))
    {
        return None;
    }
    if facts
        .displaced_slots
        .get(inst)
        .is_some_and(|d| d.contains(&(alloc, lane.clone())))
    {
        return None;
    }
    let sv = facts.exit_slots.get(inst)?.get(&(alloc, lane.clone()))?;
    if !sv.displaced_by.is_empty() || sv.allocs.is_empty() {
        return None;
    }
    Some(sv)
}

/// The O2.5 reachability predicate over `G_live` — the undisplaced
/// live slot edges of `inst`'s exit. An edge `a --(lane)--> b` exists
/// iff `(a, lane)` passes `live_exit_slot` and `b` is among the rows
/// it holds; `target` is reachable iff it hangs in the trees rooted
/// at `roots` through such edges (>= 0 hops; terminates on the
/// finite visited set).
fn reachable_from(
    facts: &OwnFacts,
    inst: &InstanceId,
    roots: &BTreeSet<AllocId>,
    target: AllocId,
) -> bool {
    let Some(slots) = facts.exit_slots.get(inst) else {
        return roots.contains(&target);
    };
    let capture_dead = facts.capture_displaced_allocs.get(inst);
    let displaced = facts.displaced_slots.get(inst);
    let mut seen: BTreeSet<AllocId> = roots.clone();
    let mut queue: Vec<AllocId> = roots.iter().copied().collect();
    while let Some(a) = queue.pop() {
        if a == target {
            return true;
        }
        for ((alloc, lane), sv) in slots {
            if *alloc != a
                || !sv.displaced_by.is_empty()
                || sv.allocs.is_empty()
                || capture_dead.is_some_and(|d| d.contains(alloc))
                || displaced.is_some_and(|d| d.contains(&(*alloc, lane.clone())))
            {
                continue;
            }
            for b in &sv.allocs {
                if seen.insert(*b) {
                    queue.push(*b);
                }
            }
        }
    }
    false
}

/// The O2.5 root sets: the rows the ENV teardown's sweep frees at
/// `inst`'s exit. `O_box` (the RootExit discharge's roots) is the
/// captured `BoxedOwner` cells' exit rows; `O_all` (the reconcile's
/// roots) joins every `Owned` exit row set — the caller-owned rows a
/// param borrower rides — on top. The capture-detached rows root
/// nothing (their trees left this instance's sweep).
fn sweep_roots(facts: &OwnFacts, inst: &InstanceId, all: bool) -> BTreeSet<AllocId> {
    let capture_dead = facts.capture_displaced_allocs.get(inst);
    let live = |a: &AllocId| !capture_dead.is_some_and(|d| d.contains(a));
    let mut roots: BTreeSet<AllocId> = BTreeSet::new();
    if let Some(classes) = facts.cell_classes.get(inst) {
        for (key, class) in classes {
            if *class != CellClass::BoxedOwner {
                continue;
            }
            if let Some(rows) = facts.exit_allocs.get(inst).and_then(|m| m.get(key)) {
                roots.extend(rows.iter().filter(|a| live(a)).copied());
            }
        }
    }
    if all && let Some(states) = facts.exit_states.get(inst) {
        for (key, state) in states {
            if !matches!(state, OwnState::Owned) {
                continue;
            }
            if let Some(rows) = facts.exit_allocs.get(inst).and_then(|m| m.get(key)) {
                roots.extend(rows.iter().filter(|a| live(a)).copied());
            }
        }
    }
    roots
}

/// The O2.5 still-housed predicate (A1/A2's exact form): the
/// borrower's exit state borrows through live undisplaced slots and
/// parameters only — every named slot is a live edge holding the
/// binding's rows, whose housing hangs in a swept tree reachable
/// from `roots`; `Param` sources pass only for the reconcile's
/// O_all roots (the row is the caller's — the teardown must stay
/// suppressed), never for the BoxedOwner-only discharge roots; an
/// upvalue source never prunes here (the upvalue clause discharges
/// directly).
fn still_housed_under(
    facts: &OwnFacts,
    inst: &InstanceId,
    key: &BindingKey,
    roots: &BTreeSet<AllocId>,
    allow_param: bool,
) -> bool {
    let Some(state) = facts.exit_states.get(inst).and_then(|m| m.get(key)) else {
        return false;
    };
    let OwnState::Borrowed(sources) = state else {
        return false;
    };
    if sources.is_empty() {
        return false;
    }
    let allocs = facts.exit_allocs.get(inst).and_then(|m| m.get(key));
    for source in sources {
        match source {
            BorrowSource::Slot { alloc, lane } => {
                let Some(sv) = live_exit_slot(facts, inst, *alloc, lane) else {
                    return false;
                };
                if let Some(rows) = allocs
                    && !rows.iter().all(|a| sv.allocs.contains(a))
                {
                    return false;
                }
                if !reachable_from(facts, inst, roots, *alloc) {
                    return false;
                }
            }
            BorrowSource::Param(_) if allow_param => {}
            BorrowSource::Param(_) => return false,
            BorrowSource::Upval { .. } => return false,
        }
    }
    true
}
