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
use super::own::{AllocId, CellId, CellKey, OwnArena, OwnUniverse};
use super::own_cfg::OwnCfg;
use super::own_cfg::build_cfgs;
use super::own_facts::{CellClass, OwnFacts};
use super::own_solve::{
    CallEffects, CalleeOracle, CellVal, DisplaceSite, EnvState, ExprVal, InstanceSummary,
    ParamEffect, RetEffect, SolveOutput, Solver, UpvalSeed,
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
                        }
                    }
                }
                to_dirty.push(*owner);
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
    /// Assembles the transport facts from the converged outcomes.
    fn assemble(&self) -> OwnFacts {
        let mut facts = OwnFacts::empty();
        let outcomes = self.outcomes.borrow();
        for (id, output) in outcomes.iter() {
            facts.summaries.insert(*id, output.summary.clone());
            facts.exit_states.insert(*id, output.exit_states.clone());
            facts.exit_allocs.insert(*id, output.exit_allocs.clone());
        }
        for (id, output) in outcomes.iter() {
            for snaps in output.snapshots.values() {
                for (key, seed) in snaps {
                    let class = CellClass::of_own_state(&seed.val.own);
                    let entry = facts.cell_classes.entry(*id).or_default();
                    let slot = entry.entry(key.clone()).or_insert(CellClass::Unclassified);
                    *slot = CellClass::join(*slot, class);
                }
            }
        }
        facts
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
            return CallEffects {
                param_effects: Vec::new(),
                ret: RetEffect::Unknown,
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

/// The Step 5.5 reconciliation — the no-op O1 lands; O2 lights it per
/// residual class (the alias-of-upvalue exit suppression first).
pub(super) fn reconcile(
    _facts: &OwnFacts,
    _own: &mut super::OwnershipState,
    _diagnostics: &mut Vec<Diagnostic>,
) {
}
