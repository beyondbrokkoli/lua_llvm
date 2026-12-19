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
use crate::shape::analyzer::CtorKey;
use crate::shape::facts::{DoExitFree, InstanceId, InstanceInfo, Keep, KeyLane};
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
    /// O5: the walk's edge rows — the arbitration's fallback side.
    /// Where the derivation reproduces a statement's rows exactly
    /// (the measured-equivalence rules), the derived verdicts render;
    /// where it has no cover (the four measured classes: the
    /// loop-fixpoint self-displacement, the interproc-alias blind
    /// events, the captured-rebind overwrites, the ffi-mint rows),
    /// these rows transport verbatim.
    pub legacy_ret_frees: &'a BTreeMap<NodeId, Vec<crate::shape::DoExitFree>>,
    pub legacy_break_frees: &'a BTreeMap<NodeId, Vec<crate::shape::DoExitFree>>,
    pub legacy_ret_keep_frees: &'a BTreeMap<NodeId, Vec<crate::shape::DoExitFree>>,
    pub site_names: &'a BTreeMap<usize, String>,
    /// O5 (PF-4): the call expression → its callee's name.
    pub call_callee: &'a BTreeMap<NodeId, String>,
    /// O7: the Step-4 deferrals (the walk's recorded would-be
    /// refusals — the adjudication's inputs).
    pub step4_deferrals: &'a [super::own_facts::Step4Deferral],
    /// O7: the ghost→site bridge (the owner row's site evidence).
    pub ghost_site: &'a BTreeMap<usize, usize>,
}

impl<'a> OwnInputs<'a> {
    /// The callee name at a call expression, if it was an identifier
    /// call (the displacement refusals' wordings name it).
    pub fn call_callee_name(&self, call: &NodeId) -> Option<&'a String> {
        self.call_callee.get(call)
    }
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
        call_callee: &'a BTreeMap<NodeId, String>,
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
            legacy_ret_frees: &a.own.ret_path_frees,
            legacy_break_frees: &a.own.break_path_frees,
            legacy_ret_keep_frees: &a.own.ret_path_keep_frees,
            site_names: &chk.site_names,
            call_callee,
            step4_deferrals: &a.step4_deferrals,
            ghost_site: &a.lattice.ghost_site,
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
    routed_capture_keys: RefCell<BTreeMap<InstanceId, BTreeSet<BindingKey>>>,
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
    /// O5: per instance, per break statement, the crossed scopes'
    /// floor (the innermost enclosing loop's body depth).
    break_floors: BTreeMap<InstanceId, BTreeMap<NodeId, usize>>,
    /// O5 (PF-4): per instance, the statements inside a gated arm
    /// (the walk's `arm_depth` mirror — see `gated_of`).
    gated: BTreeMap<InstanceId, BTreeSet<NodeId>>,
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
            && let Some(&(parent, _call)) = self.parent_of.get(&id)
        {
            self.dirty.borrow_mut().insert(parent);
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
    /// O5: the exit-edge frees — the solve's verdicts rendered. At
    /// every Return/Break statement the crossed scopes' dying rows
    /// free exactly as the walk's edge planners planned, derived from
    /// the solve's own states (the mechanical safety invariant: the
    /// entries are the converged point states rendered, never the
    /// walk's guess). The arbitration per statement: where the derived
    /// rows match the walk's rows under the measured-equivalence
    /// rules (the ghost-site mapping the lowerer's register identity
    /// absorbs; the detached lane flag — both lanes render
    /// `table_free_detached`), the derived rows render; where the
    /// derivation has no cover, the walk's rows transport verbatim.
    fn derive_exit_edge_frees(&self, facts: &mut OwnFacts) {
        let outcomes = self.outcomes.borrow();
        // The derived rows per statement, unioned over the instances
        // that lower the statement (each inlined copy consults the
        // same rows; the walk's planner was single-pass the same way).
        let mut derived: BTreeMap<NodeId, Vec<DoExitFree>> = BTreeMap::new();
        // O6: the derived-only edge lane's eligibility — per statement,
        // the (site, carrier) rows the two-gate escape-detach evidence
        // admits (read at the arbitration where the walk planned no
        // rows; see the gates at the entry build).
        let mut derived_only_eligible: BTreeMap<NodeId, BTreeSet<(usize, String)>> =
            BTreeMap::new();
        for (id, output) in outcomes.iter() {
            let Some(arena) = self.arenas.get(id) else {
                continue;
            };
            let mut edges: BTreeMap<NodeId, bool> = BTreeMap::new();
            for stmt in output.return_allocs.keys() {
                edges.insert(*stmt, true);
            }
            for point in output.point_states.keys() {
                if let PointKey::Before(s) = arena.point_key(*point)
                    && matches!(
                        self.prep.get(id).and_then(|p| p.stmts.get(s)),
                        Some(Stmt::Break { .. })
                    )
                {
                    edges.insert(*s, false);
                }
            }
            let body_depth = self
                .inputs
                .instances
                .get(id)
                .and_then(|i| i.fn_node)
                .map(|f| self.inputs.fn_body_depths.get(&f).copied().unwrap_or(0))
                .unwrap_or(0);
            let boundary = *id == InstanceId::ROOT;
            let ownable: BTreeSet<AllocId> = self
                .prep
                .get(id)
                .map(|p| p.local_allocs.clone())
                .unwrap_or_default();
            // The displaced CONTENTS (the store events' rows plus the
            // capture-routed ones) — the detached lane's evidence. The
            // overwritten cells' own keys never detached-fire (the box
            // teardown / the rebind grant owns their rows).
            let mut detached_rows: BTreeSet<AllocId> = BTreeSet::new();
            for event in output.store_events.values() {
                detached_rows.extend(event.displaced_allocs.iter().copied());
                detached_rows.extend(event.doomed.iter().copied());
            }
            let mut overwrite_keys: BTreeSet<BindingKey> =
                output.capture_displaced.keys().cloned().collect();
            if let Some(routed) = self.routed_capture_keys.borrow().get(id) {
                overwrite_keys.extend(routed.iter().cloned());
            }
            for (stmt, is_ret) in &edges {
                let Some(before) = arena.point_id(&PointKey::Before(*stmt)) else {
                    continue;
                };
                let Some(states) = output.point_states.get(&before) else {
                    continue;
                };
                let Some(scoped) = self.in_scope.get(id).and_then(|m| m.get(stmt)) else {
                    continue;
                };
                let Some(slots) = output.edge_slots.get(stmt) else {
                    continue;
                };
                let floor = if *is_ret {
                    body_depth
                } else {
                    self.break_floors
                        .get(id)
                        .and_then(|m| m.get(stmt))
                        .copied()
                        .unwrap_or(body_depth)
                };
                let reach = if *is_ret {
                    output.return_allocs.get(stmt).cloned().unwrap_or_default()
                } else {
                    BTreeSet::new()
                };
                let mut dying: Vec<(&BindingKey, &CellVal)> = Vec::new();
                for (key, val) in states {
                    if key.depth < floor || !scoped.contains(key) || val.allocs.is_empty() {
                        continue;
                    }
                    dying.push((key, val));
                }
                let mut trees: BTreeMap<BindingKey, BTreeSet<AllocId>> = BTreeMap::new();
                for (key, val) in &dying {
                    trees.insert((*key).clone(), closure_over_slots(&val.allocs, slots));
                }
                let mut entries: Vec<DoExitFree> = Vec::new();
                for (key, val) in &dying {
                    if facts
                        .suppressed_exit_frees
                        .get(id)
                        .and_then(|m| m.get(&PointKey::Before(*stmt)))
                        .is_some_and(|keys| keys.contains(*key))
                    {
                        continue;
                    }
                    // The escape-housing suppression: a dying binding
                    // whose tree's slots displaced one of the return's
                    // rows loses its edge frees — the cross-scope
                    // borrowed-row escape family's conservative leak,
                    // reproduced (the row's death is the pending-death
                    // seam's there). O6: the escaped row must still
                    // RIDE the housing at this edge (its alloc in the
                    // key's slot tree) — a row the binding's own store
                    // displaced-with-keep no longer does, and the
                    // housing free cannot touch it (the pd trio's
                    // heal; the two-gate lane renders those).
                    let escape_housed = output.store_events.values().any(|event| {
                        event.obj_source.as_ref() == Some(*key)
                            && event
                                .doomed
                                .iter()
                                .chain(event.displaced_allocs.iter())
                                .any(|a| {
                                    reach.contains(a)
                                        && trees.get(*key).is_some_and(|t| t.contains(a))
                                })
                    });
                    if escape_housed {
                        continue;
                    }
                    let all_displaced = !val.allocs.is_empty()
                        && val
                            .allocs
                            .iter()
                            .all(|a| detached_rows.contains(a) && !reach.contains(a));
                    if all_displaced && !overwrite_keys.contains(*key) {
                        // The detached release: the row was displaced
                        // from its housing — its single free is the
                        // detached lane (the housing reclaim skipped
                        // it).
                        for a in &val.allocs {
                            if !detached_rows.contains(a) || reach.contains(a) {
                                continue;
                            }
                            entries.push(DoExitFree {
                                site: a.site_index(),
                                carrier: key.name.to_string(),
                                keeps: Vec::new(),
                                detached: true,
                                keep_lane: false,
                                key: Some((*key).clone()),
                                by_site: false,
                            });
                        }
                        continue;
                    }
                    // The cell-alias exemption: a captured-cell copy
                    // (its lifetime write borrows an upvalue) rides the
                    // cell lane — its content free fires even though
                    // the row is foreign to this instance.
                    let cell_alias = matches!(
                        output.writes.get(*key).map(|v| &v.own),
                        Some(OwnState::Borrowed(sources))
                            if sources.iter().any(|s| matches!(s, BorrowSource::Upval { .. }))
                    );
                    let foreign = val
                        .allocs
                        .iter()
                        .all(|a| !ownable.contains(a) && !output.fresh_allocs.contains(a));
                    if foreign && !cell_alias {
                        continue;
                    }
                    let covered = trees.iter().any(|(k2, tree)| {
                        k2 != *key && val.allocs.iter().all(|a| tree.contains(a))
                    });
                    if covered {
                        continue;
                    }
                    // O6: the derived-only edge lane's two gates
                    // (measured on the pd trio). The lane renders at
                    // the arbitration only where the walk planned no
                    // rows AND the escape-detach evidence holds:
                    // gate 1 — the return's row does not ride the
                    // housing's swept set (the free cannot touch the
                    // escaped row); gate 2 — an ungated recorded
                    // store displaced contents on a slot housed by
                    // this binding (the walk's absence is the escape
                    // design: the contents the sweep reaches are
                    // post-displacement, and the escaped content was
                    // detached-with-keep at the store).
                    let gated_set = self.gated.get(id);
                    let escape_detach = trees
                        .get(*key)
                        .is_some_and(|t| t.iter().all(|a| !reach.contains(a)))
                        && output
                            .displaced_slots
                            .iter()
                            .any(|(a, _)| val.allocs.contains(a))
                        && output.store_events.iter().any(|(ev_stmt, ev)| {
                            !gated_set.is_some_and(|g| g.contains(ev_stmt))
                                && (!ev.displaced_allocs.is_empty() || !ev.doomed.is_empty())
                        });
                    for a in &val.allocs {
                        if detached_rows.contains(a) {
                            continue;
                        }
                        let tree = closure_over_slots(&BTreeSet::from([*a]), slots);
                        let keep_lane = tree.iter().any(|t| reach.contains(t));
                        // The surviving borrowers: this instance's
                        // non-dying bindings, then the ancestor chain —
                        // each holding a row STRICTLY BELOW the freed
                        // alloc (an alias of the freed row itself rides
                        // the same free, not a keep).
                        let below: BTreeSet<AllocId> =
                            tree.difference(&BTreeSet::from([*a])).copied().collect();
                        let mut keeps: BTreeSet<String> = BTreeSet::new();
                        for (k2, v2) in states {
                            if k2 == *key
                                || dying.iter().any(|(dk, _)| *dk == k2)
                                || !scoped.contains(k2)
                            {
                                continue;
                            }
                            if v2.allocs.iter().any(|x| below.contains(x)) {
                                keeps.insert(k2.name.to_string());
                            }
                        }
                        let mut anc = *id;
                        let mut anc_tree = tree.clone();
                        while let Some((parent, call)) = self.parent_of.get(&anc).copied() {
                            let Some(parent_out) = outcomes.get(&parent) else {
                                break;
                            };
                            if let Some(pslots) = parent_out.call_slots.get(&call) {
                                anc_tree = closure_over_slots(&anc_tree, pslots);
                            }
                            let Some(parent_arena) = self.arenas.get(&parent) else {
                                break;
                            };
                            let Some(enclosing) = self.call_stmt.get(&call).copied() else {
                                anc = parent;
                                continue;
                            };
                            let Some(pbefore) = parent_arena.point_id(&PointKey::Before(enclosing))
                            else {
                                anc = parent;
                                continue;
                            };
                            let anc_below: BTreeSet<AllocId> = anc_tree
                                .difference(&BTreeSet::from([*a]))
                                .copied()
                                .collect();
                            if let Some(pstates) = parent_out.point_states.get(&pbefore) {
                                let pscoped =
                                    self.in_scope.get(&parent).and_then(|m| m.get(&enclosing));
                                for (k2, v2) in pstates {
                                    if !pscoped.is_some_and(|set| set.contains(k2)) {
                                        continue;
                                    }
                                    if v2.allocs.iter().any(|x| anc_below.contains(x)) {
                                        keeps.insert(k2.name.to_string());
                                    }
                                }
                            }
                            anc = parent;
                        }
                        entries.push(DoExitFree {
                            site: a.site_index(),
                            carrier: key.name.to_string(),
                            keeps: if boundary {
                                // the host-boundary return clears its
                                // keeps (the walk's rule, verbatim)
                                Vec::new()
                            } else {
                                keeps.into_iter().map(Keep::Name).collect()
                            },
                            detached: false,
                            keep_lane,
                            key: Some((*key).clone()),
                            by_site: false,
                        });
                        if escape_detach {
                            derived_only_eligible
                                .entry(*stmt)
                                .or_default()
                                .insert((a.site_index(), key.name.to_string()));
                        }
                    }
                }
                // O7: the derived keep-temps lane — the returned
                // rows' orphan ctor bases (the E5 class, rpkt's
                // successor). The returned row's ancestor chain in the
                // EXIT state's slot trees names the base: an alloc the
                // frame minted (local or Fresh), that no in-scope
                // binding names at the edge (a binding-owned base dies
                // at the binding's own edge row), and that is not a
                // returned row itself. The base frees with the
                // returned row as the keep — free_except, the
                // skeleton rpkt rendered. The slot trees read the
                // EXIT state (the point-semantics law: a ctor return
                // evaluates during the transfer — the Before point
                // predates it, the measured O6 dead end).
                if *is_ret
                    && !reach.is_empty()
                    && let Some(exit_state) = &output.exit_state
                {
                    let bound: BTreeSet<AllocId> = states
                        .iter()
                        .filter(|(k2, _)| scoped.contains(*k2))
                        .flat_map(|(_, v2)| v2.allocs.iter().copied())
                        .collect();
                    let mut bases: BTreeSet<AllocId> = BTreeSet::new();
                    for (b, _) in exit_state.slots.keys() {
                        if !ownable.contains(b) && !output.fresh_allocs.contains(b) {
                            continue;
                        }
                        if reach.contains(b) || bound.contains(b) {
                            continue;
                        }
                        let below = closure_over_slots(&BTreeSet::from([*b]), &exit_state.slots);
                        if below.iter().any(|x| reach.contains(x)) {
                            bases.insert(*b);
                        }
                    }
                    // The maximal bases only: the outermost ancestor's
                    // free covers its subtree (the deepfree rule rpkt
                    // pruned by).
                    let maximal: BTreeSet<AllocId> = bases
                        .iter()
                        .filter(|b| {
                            !bases.iter().any(|o| {
                                o != *b
                                    && closure_over_slots(&BTreeSet::from([*o]), &exit_state.slots)
                                        .contains(b)
                            })
                        })
                        .copied()
                        .collect();
                    bases = maximal;
                    for b in bases {
                        // The surviving borrowers strictly below the
                        // base: a live in-scope binding's row inside
                        // the subtree survives the deep free — the
                        // base's free_except spares it and the
                        // binding's own edge row (or the root drain)
                        // gives the row its one free. This is the
                        // binding-keyed lane's keeps rule mirrored:
                        // the keeps = the surviving borrowers strictly
                        // below the freed alloc. The keep lane renders
                        // BEFORE the plain lane, so the spare precedes
                        // a dying binding's own edge free (a spared
                        // row freed exactly once by the binding's own
                        // row), and the returned row rides the escape
                        // keep. Without this the maximal-base deep
                        // free swept a live borrower's row inside the
                        // orphan ctor — the measured E1 face (the
                        // presence-test fatal on a legal program).
                        let below = closure_over_slots(&BTreeSet::from([b]), &exit_state.slots);
                        let mut keeps: BTreeSet<String> = BTreeSet::new();
                        for (k2, v2) in states {
                            if !scoped.contains(k2) {
                                continue;
                            }
                            if v2
                                .allocs
                                .iter()
                                .any(|x| below.contains(x) && !reach.contains(x))
                            {
                                keeps.insert(k2.name.to_string());
                            }
                        }
                        // The ancestor chain: the upvalue bindings the
                        // local states may not name — the creator's
                        // cell holds the row through the pre-call slot
                        // maps (the binding-keyed lane's ancestor
                        // walk, expanded through each ancestor's
                        // pre-call slots).
                        let mut anc = *id;
                        let mut anc_tree = below.clone();
                        while let Some((parent, call)) = self.parent_of.get(&anc).copied() {
                            let Some(parent_out) = outcomes.get(&parent) else {
                                break;
                            };
                            if let Some(pslots) = parent_out.call_slots.get(&call) {
                                anc_tree = closure_over_slots(&anc_tree, pslots);
                            }
                            let Some(parent_arena) = self.arenas.get(&parent) else {
                                break;
                            };
                            let Some(enclosing) = self.call_stmt.get(&call).copied() else {
                                anc = parent;
                                continue;
                            };
                            let Some(pbefore) = parent_arena.point_id(&PointKey::Before(enclosing))
                            else {
                                anc = parent;
                                continue;
                            };
                            let anc_below: BTreeSet<AllocId> =
                                anc_tree.difference(&BTreeSet::from([b])).copied().collect();
                            if let Some(pstates) = parent_out.point_states.get(&pbefore) {
                                let pscoped =
                                    self.in_scope.get(&parent).and_then(|m| m.get(&enclosing));
                                for (k2, v2) in pstates {
                                    if !pscoped.is_some_and(|set| set.contains(k2)) {
                                        continue;
                                    }
                                    if v2
                                        .allocs
                                        .iter()
                                        .any(|x| anc_below.contains(x) && !reach.contains(x))
                                    {
                                        keeps.insert(k2.name.to_string());
                                    }
                                }
                            }
                            anc = parent;
                        }
                        entries.push(DoExitFree {
                            site: b.site_index(),
                            carrier: String::new(),
                            keeps: keeps.into_iter().map(Keep::Name).collect(),
                            detached: false,
                            keep_lane: true,
                            key: None,
                            by_site: true,
                        });
                    }
                }
                entries.sort_by_key(|f| (f.site, f.carrier.clone()));
                let slot = derived.entry(*stmt).or_default();
                for e in entries {
                    if !slot
                        .iter()
                        .any(|x| x.carrier == e.carrier && x.site == e.site)
                    {
                        slot.push(e);
                    }
                }
            }
        }
        // The arbitration: per statement, the walk's rows against the
        // derived rows under the measured-equivalence rules.
        let mut merged: BTreeMap<NodeId, Vec<DoExitFree>> = BTreeMap::new();
        let mut stmts: BTreeSet<NodeId> = derived.keys().copied().collect();
        stmts.extend(self.inputs.legacy_ret_frees.keys().copied());
        stmts.extend(self.inputs.legacy_break_frees.keys().copied());
        stmts.extend(self.inputs.legacy_ret_keep_frees.keys().copied());
        for stmt in stmts {
            let mut legacy: Vec<(bool, &DoExitFree)> = Vec::new();
            for f in self
                .inputs
                .legacy_ret_frees
                .get(&stmt)
                .into_iter()
                .flatten()
            {
                legacy.push((false, f));
            }
            for f in self
                .inputs
                .legacy_break_frees
                .get(&stmt)
                .into_iter()
                .flatten()
            {
                legacy.push((false, f));
            }
            for f in self
                .inputs
                .legacy_ret_keep_frees
                .get(&stmt)
                .into_iter()
                .flatten()
            {
                legacy.push((true, f));
            }
            // O7: the derived by_site extras (the keep-temps bases)
            // ride every path — the match grades the binding-keyed
            // rows only, so every O6 verdict is preserved verbatim.
            let dv_all = derived.get(&stmt).cloned().unwrap_or_default();
            let any_derived = !dv_all.is_empty();
            let extras: Vec<DoExitFree> = dv_all.iter().filter(|f| f.by_site).cloned().collect();
            let dv: Vec<DoExitFree> = dv_all.into_iter().filter(|f| !f.by_site).collect();
            if legacy.is_empty() && any_derived {
                // O6: the derived-only edge lane. Where the walk
                // planned no rows (the escape design: the row's
                // death rides the pending-death seam), the derived
                // rows render under the two-gate escape-detach
                // evidence — the housing free fires where the
                // escaped content was detached-with-keep (the sweep
                // reaches only post-displacement contents, and the
                // return's row does not ride the housing). Rows
                // without the evidence (the rebind overwrites'
                // mint-owned frees, the joined-path displacement)
                // stay unrendered — the mint or the conservative
                // suppression owns them. The by_site extras (the
                // O7 keep-temps bases) carry their own evidence —
                // the ancestor chain the derivation computed.
                let elig = derived_only_eligible
                    .get(&stmt)
                    .cloned()
                    .unwrap_or_default();
                let mut rows: Vec<DoExitFree> = dv
                    .into_iter()
                    .filter(|f| elig.contains(&(f.site, f.carrier.clone())))
                    .collect();
                rows.extend(extras);
                rows.sort_by_key(|f| (f.site, f.carrier.clone()));
                if !rows.is_empty() {
                    merged.insert(stmt, rows);
                }
            } else if self.edge_rows_match(&legacy, &dv) {
                let mut rows = dv;
                rows.extend(extras);
                rows.sort_by_key(|f| (f.site, f.carrier.clone()));
                merged.insert(stmt, rows);
            } else {
                // No cover: the walk's rows transport verbatim (their
                // lane from the map they were planned into).
                let mut rows: Vec<DoExitFree> = Vec::new();
                for (lane, f) in &legacy {
                    let mut r = (*f).clone();
                    r.keep_lane = *lane;
                    rows.push(r);
                }
                rows.extend(extras);

                rows.sort_by_key(|f| (f.site, f.carrier.clone()));
                if !rows.is_empty() {
                    merged.insert(stmt, rows);
                }
            }
        }
        facts.exit_edge_frees = merged;
    }

    /// The measured-equivalence rules between one statement's walk
    /// rows and the derived rows: the carrier, the detached flag and
    /// the keeps must match exactly (a `Ghost` keep never matches —
    /// the derivation mints name keeps only); the lane matches unless
    /// both rows are detached (the lane is IR-inert there); the site
    /// matches exactly, or the walk row's site is a ghost whose
    /// register the lowerer resolves from the carrier — the derived
    /// real site then only has to keep the coverage verdict
    /// (`site_names` names the carrier or nothing).
    fn edge_rows_match(&self, legacy: &[(bool, &DoExitFree)], derived: &[DoExitFree]) -> bool {
        if legacy.len() != derived.len() {
            return false;
        }
        let mut used = vec![false; derived.len()];
        'outer: for (lane, f) in legacy {
            for (i, d) in derived.iter().enumerate() {
                if used[i] || f.carrier != d.carrier || f.detached != d.detached {
                    continue;
                }
                if !f.detached && *lane != d.keep_lane {
                    continue;
                }
                let ghost = f.site >= 1usize << 63;
                if !ghost && f.site != d.site {
                    continue;
                }
                if ghost {
                    match self.inputs.site_names.get(&d.site) {
                        Some(owner) if owner != &d.carrier => continue,
                        _ => {}
                    }
                }
                let lname: BTreeSet<&String> = f
                    .keeps
                    .iter()
                    .filter_map(|k| match k {
                        Keep::Name(n) => Some(n),
                        Keep::Ghost(_) => None,
                    })
                    .collect();
                if lname.len() != f.keeps.len() {
                    continue; // a Ghost keep never matches
                }
                let dname: BTreeSet<&String> = d
                    .keeps
                    .iter()
                    .filter_map(|k| match k {
                        Keep::Name(n) => Some(n),
                        Keep::Ghost(_) => None,
                    })
                    .collect();
                if dname.len() != d.keeps.len() || lname != dname {
                    continue;
                }
                used[i] = true;
                continue 'outer;
            }
            return false;
        }
        true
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

    /// O5 (PF-4) arm C: the displacement refusals — a recorded
    /// (ungated) store whose doomed rows a caller-side borrower holds
    /// and whose keep does NOT spare that borrower refuses at the
    /// call, worded exactly as the walk-era lane worded it (the
    /// param route: "housed in the record passed to it"; the upvalue
    /// route: "housed there"). A gated store is a may-displace fact —
    /// the policy never refuses it. The keep-covered borrowers
    /// accept: the pure-proof acceptance.
    fn derive_displace_refusals(
        &self,
        facts: &OwnFacts,
        lines: &BTreeMap<NodeId, u32>,
        out: &mut BTreeSet<(String, usize)>,
    ) {
        let outcomes = self.outcomes.borrow();
        for (id, output) in outcomes.iter() {
            let body_depth = self
                .inputs
                .instances
                .get(id)
                .and_then(|i| i.fn_node)
                .map(|f| self.inputs.fn_body_depths.get(&f).copied().unwrap_or(0))
                .unwrap_or(0);
            for (stmt, event) in &output.store_events {
                if self.gated.get(id).is_some_and(|g| g.contains(stmt)) {
                    continue;
                }
                let Some(obj) = event.obj_source.as_ref() else {
                    continue;
                };
                let is_param = obj.depth == body_depth;
                let keeps = facts.displace_keeps.get(id).and_then(|m| m.get(stmt));
                let mut anc = *id;
                let mut doomed = event.doomed.clone();
                let blind = event.blind_slots.clone();
                while let Some((parent, call)) = self.parent_of.get(&anc).copied() {
                    let Some(parent_out) = outcomes.get(&parent) else {
                        break;
                    };
                    if let Some(pslots) = parent_out.call_slots.get(&call) {
                        doomed = closure_over_slots(&doomed, pslots);
                    }
                    let Some(parent_arena) = self.arenas.get(&parent) else {
                        break;
                    };
                    let Some(enclosing) = self.call_stmt.get(&call).copied() else {
                        anc = parent;
                        continue;
                    };
                    let Some(pbefore) = parent_arena.point_id(&PointKey::Before(enclosing)) else {
                        anc = parent;
                        continue;
                    };
                    if let Some(states) = parent_out.point_states.get(&pbefore) {
                        let scoped = self.in_scope.get(&parent).and_then(|m| m.get(&enclosing));
                        for (key, val) in states {
                            if !scoped.is_some_and(|set| set.contains(key)) {
                                continue;
                            }
                            if !self.borrows_doomed(val, &doomed, &blind) {
                                continue;
                            }
                            if keeps.is_some_and(|ks| ks.iter().any(|v| &v.key == key)) {
                                continue;
                            }
                            let Some(callee) = self.inputs.call_callee_name(&call) else {
                                continue;
                            };
                            let line = lines.get(&enclosing).copied().unwrap_or(0);
                            let text = if is_param {
                                format!(
                                    "'{callee}' displaces its parameter '{}' — \
                                     the row read into '{}' is housed in the \
                                     record passed to it and the callee cannot \
                                     spare it",
                                    obj.name.as_ref(),
                                    key.name.as_ref()
                                )
                            } else {
                                format!(
                                    "'{callee}' displaces cells of '{}' — \
                                     the row read into '{}' is housed there \
                                     and the callee cannot spare it",
                                    obj.name.as_ref(),
                                    key.name.as_ref()
                                )
                            };
                            out.insert((text, line as usize));
                        }
                    }
                    anc = parent;
                }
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
    /// The owns-flip's evidence (O7): true when no parent binding —
    /// allocs or slot trees, in scope at the call — names any of
    /// `allocs`. Such a row has no outer owner once the caller's temp
    /// lane steps aside (the capture filter): the captured cell is the
    /// row's only owner, so the env box's teardown frees it — the
    /// row lives exactly as long as the closure that reads it.
    fn parent_unowned(
        &self,
        outcomes: &BTreeMap<InstanceId, super::own_solve::SolveOutput>,
        id: &InstanceId,
        allocs: &BTreeSet<AllocId>,
    ) -> bool {
        let Some((parent, call)) = self.parent_of.get(id).copied() else {
            return false;
        };
        let Some(pout) = outcomes.get(&parent) else {
            return false;
        };
        let Some(stmt) = self.call_stmt.get(&call).copied() else {
            return false;
        };
        let Some(parent_arena) = self.arenas.get(&parent) else {
            return false;
        };
        let Some(pbefore) = parent_arena.point_id(&PointKey::Before(stmt)) else {
            return false;
        };
        let Some(states) = pout.point_states.get(&pbefore) else {
            return false;
        };
        let scoped = self.in_scope.get(&parent).and_then(|m| m.get(&stmt));
        let slots = pout.edge_slots.get(&stmt);
        for (key, val) in states {
            if !scoped.is_some_and(|set| set.contains(key)) {
                continue;
            }
            if val.allocs.iter().any(|a| allocs.contains(a)) {
                return false;
            }
            if let Some(slots) = slots {
                for t in closure_over_slots(&val.allocs, slots) {
                    if allocs.contains(&t) {
                        return false;
                    }
                }
            }
        }
        true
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
        // O5: the exit-edge frees — the derived verdicts, arbitrated
        // against the walk's rows.
        self.derive_exit_edge_frees(&mut facts);
        // O4a fix 2: the read-time refusals — the solve's moved-read
        // and released-housing faces, rendered into the fail-loud
        // set below (the pipeline halts at `Stage::Analyze` — the
        // refusing programs never reach the lowerer).
        let mut refusals: BTreeSet<(String, usize)> = BTreeSet::new();
        self.derive_refusals(&mut refusals);
        // O5 (PF-4): arm C — the displacement refusals, the solve's
        // verdict rendered. A recorded (ungated) displacement whose
        // doomed rows a caller-side borrower holds, where the store's
        // keep does NOT spare that borrower, refuses at the call —
        // the walk-era lane's exact wording, now the keep
        // derivation's complement (a keep-covered borrower accepts:
        // the pure-proof acceptance PF-4 ruled).
        self.derive_displace_refusals(&facts, &lines, &mut refusals);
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
                        (false, true) => {
                            // O7: the owns-flip — a foreign-only
                            // captured cell whose rows no parent
                            // binding names (allocs or slot trees at
                            // the call) is the row's only owner once
                            // the capture filter drops the caller's
                            // temp free: it renders BoxedOwner so the
                            // env box's teardown frees the row. A row
                            // some binding still names stays
                            // BoxedBorrower (the outer owner frees
                            // it — the O2 provenance rule verbatim).
                            if self.parent_unowned(&outcomes, id, allocs) {
                                CellClass::BoxedOwner
                            } else {
                                CellClass::BoxedBorrower
                            }
                        }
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
        // O7: the Step-4 deferred adjudication — the walk's recorded
        // would-be refusals render only where the solve's own
        // displacement evidence cannot retract them. The retract: the
        // owner's row maps through the ghost→site bridge AND a
        // recorded store displaced (or doomed) that row before the
        // re-read's line — the slot's occupant changed, so the
        // re-read names the store's fresh row and no single-owner
        // violation exists. The upheld faces render the walk-era
        // wording byte-identically (the guard face: no store, no
        // mapping — no evidence, the law stands).
        for d in self.inputs.step4_deferrals {
            let owner_site = self.inputs.ghost_site.get(&d.owner_ghost).copied();
            let retracted = owner_site.is_some_and(|o| {
                let owner_alloc = AllocId::from_site(o);
                outcomes.iter().any(|(_, output)| {
                    output.store_events.iter().any(|(ev_stmt, ev)| {
                        lines.get(ev_stmt).copied().unwrap_or(0) < d.line as u32
                            && (ev.displaced_allocs.contains(&owner_alloc)
                                || ev.doomed.contains(&owner_alloc))
                    })
                })
            });
            if !retracted {
                refusals.insert((
                    format!(
                        "the row read into '{n}' is already owned by '{o}' — one \
                         row has exactly one owning binding; read it through \
                         '{o}' instead",
                        n = d.name,
                        o = d.owner
                    ),
                    d.line,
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

/// O5 scratch: per instance, per break statement, the crossed scopes'
/// floor — the innermost enclosing loop's body scope depth (the
/// binding keys' declaring-depth space; the legacy `plan_break_exits`
/// iterates `loop_scope_entries.last()..`). Mirrors the walk's scope
/// pushes: a Do block, a While body and each If arm push one scope.
/// Nested fn literals are other instances' territory — skipped.
fn break_floors_of(
    inputs: &OwnInputs<'_>,
    info: &InstanceInfo,
    body: &[Stmt],
) -> BTreeMap<NodeId, usize> {
    let _ = inputs;
    let start = info
        .fn_node
        .and_then(|f| inputs.fn_body_depths.get(&f).copied())
        .unwrap_or(0);
    let mut out = BTreeMap::new();
    walk_break_floors(body, start, &mut Vec::new(), &mut out);
    out
}

fn walk_break_floors(
    body: &[Stmt],
    depth: usize,
    loops: &mut Vec<usize>,
    out: &mut BTreeMap<NodeId, usize>,
) {
    for stmt in body {
        match stmt {
            Stmt::While { body, .. } => {
                loops.push(depth + 1);
                walk_break_floors(body, depth + 1, loops, out);
                loops.pop();
            }
            Stmt::Do { body, .. } => walk_break_floors(body, depth + 1, loops, out),
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                walk_break_floors(then_body, depth + 1, loops, out);
                walk_break_floors(else_body, depth + 1, loops, out);
            }
            Stmt::Break { id, .. } => {
                if let Some(&floor) = loops.last() {
                    out.insert(*id, floor);
                }
            }
            _ => {}
        }
    }
}

/// O5 (PF-4): the walk's `arm_depth` mirror — the statements inside a
/// While body or an If arm (Do blocks do not bump `arm_depth`; nested
/// fn literals are other instances' territory). A store on a gated
/// statement is a `may-displace` fact — the walk's policy never
/// refuses it, so the heal never touches its call sites.
fn gated_of(inputs: &OwnInputs<'_>, info: &InstanceInfo, body: &[Stmt]) -> BTreeSet<NodeId> {
    let _ = (inputs, info);
    let mut out = BTreeSet::new();
    walk_gated(body, false, &mut out);
    out
}

fn walk_gated(body: &[Stmt], gated: bool, out: &mut BTreeSet<NodeId>) {
    for stmt in body {
        if gated {
            out.insert(stmt.id());
        }
        match stmt {
            Stmt::While { body, .. } => walk_gated(body, true, out),
            Stmt::Do { body, .. } => walk_gated(body, gated, out),
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                walk_gated(then_body, true, out);
                walk_gated(else_body, true, out);
            }
            _ => {}
        }
    }
}

/// Indexes a body: every call expression → its enclosing statement
/// (nested fn bodies are other instances' territory — their calls map
/// in their own instance's walk).
fn index_call_stmts(body: &[Stmt], call_stmt: &mut BTreeMap<NodeId, NodeId>) {
    for stmt in body {
        index_call_stmt(stmt, stmt.id(), call_stmt);
    }
}

/// O5 (PF-4): indexes every call's callee name (identifier callees;
/// the dotted routes never carried a displacement refusal).
pub fn index_call_callees_root(ast: &[Stmt]) -> BTreeMap<NodeId, String> {
    let mut map = BTreeMap::new();
    index_call_callees(ast, &mut map);
    map
}

fn index_call_callees(body: &[Stmt], map: &mut BTreeMap<NodeId, String>) {
    for stmt in body {
        match stmt {
            Stmt::LocalDecl { exprs, .. } | Stmt::Print { exprs, .. } => {
                for e in exprs {
                    index_call_callee(e, map);
                }
            }
            Stmt::Assignment { expr, .. } | Stmt::Expr { expr, .. } => index_call_callee(expr, map),
            Stmt::IndexAssign {
                obj, key, value, ..
            } => {
                index_call_callee(obj, map);
                index_call_callee(key, map);
                index_call_callee(value, map);
            }
            Stmt::While {
                condition, body, ..
            } => {
                index_call_callee(condition, map);
                index_call_callees(body, map);
            }
            Stmt::Do { body, .. } => index_call_callees(body, map),
            Stmt::If {
                condition,
                then_body,
                else_body,
                ..
            } => {
                index_call_callee(condition, map);
                index_call_callees(then_body, map);
                index_call_callees(else_body, map);
            }
            Stmt::Return { value, .. } => {
                if let Some(e) = value {
                    index_call_callee(e, map);
                }
            }
            Stmt::Break { .. } => {}
        }
    }
}

fn index_call_callee(expr: &Expr, map: &mut BTreeMap<NodeId, String>) {
    match expr {
        Expr::Call {
            id, callee, args, ..
        } => {
            if let Expr::Identifier { name, .. } = callee.as_ref() {
                map.insert(*id, name.to_string());
            }
            index_call_callee(callee, map);
            for a in args {
                index_call_callee(a, map);
            }
        }
        Expr::TableCtor { entries, .. } => {
            for (k, v) in entries {
                if let CtorKey::Expr(ke) = k {
                    index_call_callee(ke, map);
                }
                index_call_callee(v, map);
            }
        }
        Expr::Index { obj, key, .. } => {
            index_call_callee(obj, map);
            index_call_callee(key, map);
        }
        Expr::BinaryOp { left, right, .. } => {
            index_call_callee(left, map);
            index_call_callee(right, map);
        }
        Expr::UnaryOp { expr, .. } => index_call_callee(expr, map),
        Expr::Field { obj, .. } => index_call_callee(obj, map),
        _ => {}
    }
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
                exit_slots: BTreeMap::new(),
                upval_displaced: BTreeMap::new(),
            };
        }
        let mut param_effects: Vec<ParamEffect> = Vec::new();
        let mut ret = RetEffect::NonTable;
        let mut ret_allocs: BTreeSet<AllocId> = BTreeSet::new();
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
