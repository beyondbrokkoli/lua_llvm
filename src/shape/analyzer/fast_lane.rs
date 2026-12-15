use super::*;

#[derive(Clone)]
struct LaneFrame {
    loop_id: NodeId,
    guard_key: BindingKey,
    pre_header: BTreeMap<BindingKey, String>,
    nested: BTreeMap<BindingKey, String>,
    guard_assigned: bool,
    guard_shadow: bool,
    entry_const: Option<i64>,
    cond_base: u32,
    step: Option<i64>,
    step_broken: bool,
    base_sites: BTreeMap<String, BTreeSet<usize>>,
    planned: bool,
    entry_ec: Option<EntryConst>,
    bound: Option<BoundId>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum BoundId {
    Lit(i64),
    Key(BindingKey),
}

impl LaneFrame {
    fn guard_live(&self) -> bool {
        !self.guard_assigned && !self.guard_shadow
    }
}

type LaneSnapshot = Vec<(bool, bool)>;

fn snapshot(frames: &[LaneFrame]) -> LaneSnapshot {
    frames
        .iter()
        .map(|f| (f.guard_assigned, f.guard_shadow))
        .collect()
}

fn restore(frames: &mut [LaneFrame], saved: &LaneSnapshot) {
    for (f, s) in frames.iter_mut().zip(saved) {
        f.guard_shadow = s.1;
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct EntryConst {
    value: i64,
    epoch: u64,
}

#[derive(Clone, Default)]
struct BindFact {
    entry: Option<EntryConst>,
    sites: Option<BTreeSet<usize>>,
    copied: Option<CopyProv>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct CopyProv {
    key: BindingKey,
    cond: u32,
    ec: Option<EntryConst>,
}

#[derive(Clone)]
struct ConstEnv {
    bindings: BTreeMap<String, BindFact>,
    shadows: Vec<BTreeMap<String, Option<BindFact>>>,
    tick: u64,
}

impl ConstEnv {
    fn new() -> Self {
        ConstEnv {
            bindings: BTreeMap::new(),
            shadows: vec![BTreeMap::new()],
            tick: 0,
        }
    }

    fn get(&self, name: &str) -> Option<EntryConst> {
        self.bindings.get(name).and_then(|f| f.entry)
    }

    fn sites(&self, name: &str) -> Option<BTreeSet<usize>> {
        self.bindings.get(name).and_then(|f| f.sites.clone())
    }

    fn declares(&self, name: &str) -> bool {
        self.bindings.contains_key(name)
    }

    fn fresh_epoch(&mut self, value: i64) -> EntryConst {
        self.tick += 1;
        EntryConst {
            value,
            epoch: self.tick,
        }
    }

    fn declare(&mut self, name: &str, init: Option<EntryConst>, sites: Option<BTreeSet<usize>>) {
        let prev = self.bindings.get(name).cloned();
        self.shadows
            .last_mut()
            .expect("the root block never closes")
            .insert(name.to_string(), prev);
        self.bindings.insert(
            name.to_string(),
            BindFact {
                entry: init,
                sites,
                copied: None,
            },
        );
    }

    fn set_copied(&mut self, name: &str, prov: CopyProv) {
        if let Some(f) = self.bindings.get_mut(name) {
            f.copied = Some(prov);
        }
    }

    fn assign(&mut self, name: &str, sites: Option<BTreeSet<usize>>) {
        self.bindings.insert(
            name.to_string(),
            BindFact {
                entry: None,
                sites,
                copied: None,
            },
        );
    }

    fn set_sites(&mut self, name: &str, sites: Option<BTreeSet<usize>>) {
        if let Some(f) = self.bindings.get_mut(name) {
            f.sites = sites;
        }
    }

    fn enter_block(&mut self) {
        self.shadows.push(BTreeMap::new());
    }

    fn exit_block(&mut self) {
        let Some(lifted) = self.shadows.pop() else {
            return;
        };
        for (name, prev) in lifted {
            match prev {
                Some(state) => {
                    self.bindings.insert(name, state);
                }
                None => {
                    self.bindings.remove(&name);
                }
            }
        }
    }
}

struct PlanSets {
    pre_header: BTreeMap<BindingKey, String>,
    nested: BTreeMap<BindingKey, String>,
    base_sites: BTreeMap<String, BTreeSet<usize>>,
    guard: BindingKey,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum WriteSubject {
    Site(usize),
    Name(String),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Kill {
    ObservableRead,
    FieldRead,
    ConditionalStore,
    BaseRebound,
    StepBroken,
    Break,
    LenObserved,
}

#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
enum ClaimState {
    #[default]
    Live,
    Declined,
    Poisoned,
}

struct LaneSink<'a> {
    plans: &'a BTreeMap<NodeId, PlanSets>,
    sites: &'a BTreeMap<NodeId, usize>,
    row_values: &'a BTreeSet<NodeId>,
    keys: KeyMaps<'a>,
    fast: BTreeMap<NodeId, FastStoreElig>,
    ctor: BTreeMap<NodeId, BTreeSet<NodeId>>,
    other_writes: BTreeSet<WriteSubject>,
    fill_proofs: BTreeMap<usize, super::super::facts::FillProof>,
    index_base: i64,
    claims: BTreeMap<(NodeId, String), Claim>,
    row_stored: BTreeSet<WriteSubject>,
    loop_depth: u32,
    active_loops: Vec<NodeId>,
    completed: Vec<(String, BindingKey, NodeId, BTreeSet<NodeId>)>,
    late_assigned: BTreeSet<NodeId>,
    kills: BTreeMap<(NodeId, String), BTreeSet<Kill>>,
    loop_kills: BTreeMap<NodeId, BTreeSet<Kill>>,
    steps: BTreeMap<NodeId, Option<i64>>,
    border_seals: BTreeMap<NodeId, BTreeMap<BindingKey, i64>>,
    read_sights: BTreeMap<(NodeId, String), Vec<i64>>,
    loop_starts: Vec<u64>,
    carried: BTreeMap<NodeId, NodeId>,
    same_bound: BTreeSet<NodeId>,
    iv_verdict: BTreeMap<NodeId, bool>,
    clean_loops: BTreeSet<NodeId>,
    bound_moves: BTreeSet<NodeId>,
    bound_pending: BTreeMap<NodeId, String>,
    // Card 78: the re-entry gate. `fn_depth` counts enclosing function
    // bodies (the root chunk is 0); `seal_withheld` records the loops
    // whose exit seals must not mint — a closure body whose bound is
    // not a literal. The exit seals (the span stamp and the border
    // stamp) write the guard variable's runtime value; a call-variant
    // guard regresses the extent across calls (the D-A defect: two
    // calls of one factory closure, the second with a smaller bound,
    // re-stamped `#` DOWN). Top-level loops run once; a literal bound
    // cannot differ between calls; both keep their seals.
    fn_depth: u32,
    seal_withheld: BTreeSet<NodeId>,
}

#[derive(Default)]
struct Claim {
    shapes: BTreeSet<KeyShape>,
    minted: Vec<(NodeId, i64)>,
    entry: Option<i64>,
    offset_k: Option<i64>,
    base_key: Option<BindingKey>,
    kills: BTreeSet<Kill>,
    state: ClaimState,
}

impl Claim {
    fn poisoned(&self) -> bool {
        self.state == ClaimState::Poisoned
    }

    // The len seal's kill gate (Cards 29/33/51): LenObserved kills
    // honestly (#t inside the loop consults the extent being stamped);
    // FieldRead is the SPARE (Card 51, ruled 12-14) — a string-key read
    // of the claimed base consults only the string map
    // (get_skey_core; alm_tbl_has's str path) and never reads dense
    // len, span_len, or border, so the stale extent is unobservable
    // through it. The spare covers the trapping skey twin too
    // (Card 50): the skey trap fires on a string-map miss without
    // inspecting the dense extent. Any future change coupling
    // string-key lookups to dense len invalidates this spare.
    fn sealable(&self) -> bool {
        !self
            .kills
            .iter()
            .any(|k| !matches!(k, Kill::LenObserved | Kill::FieldRead))
    }

    fn border_proof(&self) -> Option<i64> {
        if self.kills.contains(&Kill::ConditionalStore)
            || self.kills.contains(&Kill::BaseRebound)
            || self.kills.contains(&Kill::StepBroken)
            || self.kills.contains(&Kill::Break)
            || self.kills.contains(&Kill::LenObserved)
        {
            return None;
        }
        self.minted.first().map(|&(_, k)| k)
    }
}

impl Analyzer {
    pub(super) fn mint_fast_lane(&mut self, stmts: &[Stmt]) {
        let mut finder = CarrierFinder {
            refs: &self.holds.ref_keys,
            num_assigns: &self.holds.num_assigns,
            clean: BTreeSet::new(),
        };
        let _ = crate::visit::walk_stmts(&mut finder, stmts);
        let clean_loops = finder.clean;
        let sets: BTreeMap<NodeId, PlanSets> = self
            .layout
            .reserve_plans
            .iter()
            .map(|(&id, p)| {
                (
                    id,
                    PlanSets {
                        pre_header: p
                            .pre_header
                            .iter()
                            .map(|pb| (pb.key.clone(), pb.name().to_string()))
                            .collect(),
                        nested: p
                            .nested
                            .iter()
                            .map(|k| (k.clone(), k.name.to_string()))
                            .collect(),
                        base_sites: p
                            .pre_header
                            .iter()
                            .map(|pb| (pb.name().to_string(), pb.sites.clone()))
                            .collect(),
                        guard: p.guard_key.clone(),
                    },
                )
            })
            .collect();
        let mut sink = LaneSink {
            plans: &sets,
            sites: &self.lattice.sites,
            row_values: &self.own.row_value_stores,
            keys: KeyMaps {
                refs: &self.holds.ref_keys,
                binds: &self.holds.bind_keys,
            },
            fast: BTreeMap::new(),
            ctor: BTreeMap::new(),
            claims: BTreeMap::new(),
            row_stored: BTreeSet::new(),
            loop_depth: 0,
            active_loops: Vec::new(),
            completed: Vec::new(),
            late_assigned: BTreeSet::new(),
            index_base: self.surface.index_base(),
            other_writes: BTreeSet::new(),
            fill_proofs: BTreeMap::new(),
            kills: BTreeMap::new(),
            loop_kills: BTreeMap::new(),
            steps: BTreeMap::new(),
            border_seals: BTreeMap::new(),
            read_sights: BTreeMap::new(),
            loop_starts: Vec::new(),
            carried: BTreeMap::new(),
            same_bound: BTreeSet::new(),
            iv_verdict: BTreeMap::new(),
            clean_loops,
            bound_moves: BTreeSet::new(),
            bound_pending: BTreeMap::new(),
            fn_depth: 0,
            seal_withheld: BTreeSet::new(),
        };
        scan_stmts(stmts, &mut Vec::new(), &mut ConstEnv::new(), &mut sink, 0);
        let pending = std::mem::take(&mut sink.bound_pending);
        if !pending.is_empty() {
            let mut site = LoopSite {
                pending: &pending,
                loops: Vec::new(),
                fns: vec![None],
                site: BTreeMap::new(),
            };
            let _ = crate::visit::walk_stmts(&mut site, stmts);
            for (id, name) in &pending {
                let still = site.site.get(id).is_some_and(|&(outer, func)| {
                    let mut judge = BoundJudge {
                        name,
                        outer,
                        func,
                        loops: Vec::new(),
                        own: func.is_none(),
                        depth: 0,
                        shadow: 0,
                        lowers: false,
                    };
                    let _ = crate::visit::walk_stmts(&mut judge, stmts);
                    !judge.lowers
                });
                if !still {
                    sink.bound_moves.insert(*id);
                }
            }
        }
        let carried: Vec<(NodeId, NodeId)> = sink.carried.iter().map(|(i, c)| (*i, *c)).collect();
        for (inner, carrier) in carried {
            if sink.clean_loops.contains(&carrier) && sink.iv_verdict.get(&carrier) == Some(&true) {
                continue;
            }
            let bases: Vec<String> = sink
                .claims
                .keys()
                .filter(|(l, _)| *l == inner)
                .map(|(_, b)| b.clone())
                .collect();
            for base in bases {
                sink.poison(inner, &base);
            }
        }
        let sights = std::mem::take(&mut sink.read_sights);
        for ((loop_id, base), ks) in &sights {
            let store_k = sink
                .claims
                .get(&(*loop_id, base.clone()))
                .and_then(|rec| rec.minted.first())
                .map(|&(_, k)| k);
            let honest = match store_k {
                Some(k_s) => ks.iter().all(|&k_r| k_r >= k_s),
                None => false,
            };
            if !honest {
                sink.kills
                    .entry((*loop_id, base.clone()))
                    .or_default()
                    .insert(Kill::ObservableRead);
            }
        }
        for (loop_id, hits) in sink.ctor {
            if let Some(plan) = self.layout.reserve_plans.get_mut(&loop_id) {
                plan.ctor_reserves = hits;
            }
        }
        let mut key_offsets: BTreeMap<NodeId, Option<i64>> = BTreeMap::new();
        for ((loop_id, _), rec) in &sink.claims {
            if let Some(k) = rec.offset_k {
                let entry = key_offsets.entry(*loop_id).or_insert(None);
                if entry.is_none_or(|current| k > current) {
                    *entry = Some(k);
                }
            }
        }
        let mut claim_counts: BTreeMap<usize, usize> = BTreeMap::new();
        for (loop_id, base) in sink.claims.keys() {
            if let Some(sites) = sink
                .plans
                .get(loop_id)
                .and_then(|ps| ps.base_sites.get(base))
            {
                for s in sites {
                    *claim_counts.entry(*s).or_default() += 1;
                }
            }
        }
        for ((loop_id, base), rec) in sink.claims.iter_mut() {
            if let Some(ks) = sink.kills.get(&(*loop_id, base.clone())) {
                rec.kills.extend(ks.iter().copied());
            }
            if let Some(ks) = sink.loop_kills.get(loop_id) {
                rec.kills.extend(ks.iter().copied());
            }
        }
        for ((loop_id, base), rec) in &sink.claims {
            if rec.poisoned() {
                continue;
            }
            if sink.carried.contains_key(loop_id) && !sink.same_bound.contains(loop_id) {
                continue;
            }
            if sink.bound_moves.contains(loop_id) {
                continue;
            }
            let starts_at_phys_zero = rec.entry.is_some_and(|entry| {
                !rec.minted.is_empty()
                    && rec
                        .minted
                        .iter()
                        .all(|(_, k)| entry.checked_add(*k) == Some(0))
            });
            let no_break = !rec.kills.contains(&Kill::Break);
            let claim_sites = sink
                .plans
                .get(loop_id)
                .and_then(|ps| ps.base_sites.get(base))
                .cloned()
                .unwrap_or_default();
            let sole_writer = !claim_sites.is_empty()
                && claim_sites
                    .iter()
                    .all(|s| claim_counts.get(s).copied().unwrap_or(0) == 1)
                && !claim_sites
                    .iter()
                    .any(|s| sink.other_writes.contains(&WriteSubject::Site(*s)))
                && !sink
                    .other_writes
                    .contains(&WriteSubject::Name(base.clone()));
            let scalar = !rec.minted.is_empty()
                && rec
                    .minted
                    .iter()
                    .all(|(s, _)| sink.fast.get(s).is_some_and(|e| !e.row_reserve));
            let contiguous = sink.steps.get(loop_id).copied().flatten() == Some(1);
            if starts_at_phys_zero
                && no_break
                && sole_writer
                && scalar
                && contiguous
                && let Some(border_k) = rec.border_proof()
            {
                for s in &claim_sites {
                    sink.fill_proofs
                        .insert(*s, crate::shape::FillProof { prefix_run: true });
                }
                // Card 78: the withheld loops keep the fill proofs
                // (store-side coverage only grows across re-entry) but
                // mint no border stamp — the stamp is the regressing
                // face.
                if !sink.seal_withheld.contains(loop_id) {
                    sink.border_seals.entry(*loop_id).or_default().insert(
                        rec.base_key
                            .clone()
                            .expect("a proof-carrying claim minted — its base key is recorded"),
                        border_k,
                    );
                }
            }
        }
        self.layout.fill_proofs = sink.fill_proofs;
        self.layout.border_seals = sink.border_seals;
        self.layout.seal_withheld = sink.seal_withheld;
        for (loop_id, max_k) in key_offsets {
            if let Some(plan) = self.layout.reserve_plans.get_mut(&loop_id) {
                plan.key_offset = max_k;
            }
        }
        let mut seal_plans: BTreeMap<NodeId, BTreeMap<BindingKey, super::super::facts::SealPlan>> =
            BTreeMap::new();
        for ((loop_id, _base), rec) in &sink.claims {
            if rec.poisoned() || rec.minted.is_empty() {
                continue;
            }
            let scalar_only = rec
                .minted
                .iter()
                .all(|(s, _)| sink.fast.get(s).is_some_and(|e| !e.row_reserve));
            if !scalar_only {
                continue;
            }
            if !rec.sealable() {
                continue;
            }
            let Some(step) = sink.steps.get(loop_id).copied().flatten() else {
                continue;
            };
            if step != 1 {
                continue;
            }
            let starts_at_zero = rec.entry.is_some_and(|entry| {
                rec.minted
                    .iter()
                    .all(|(_, k)| entry.checked_add(*k) == Some(0))
            });
            if !starts_at_zero {
                continue;
            }
            let Some(&(_, k)) = rec.minted.first() else {
                continue;
            };
            let seal_base_key = rec
                .base_key
                .clone()
                .expect("a sealable claim minted — its base key is recorded");
            seal_plans
                .entry(*loop_id)
                .or_default()
                .insert(seal_base_key, super::super::facts::SealPlan { k, step });
        }
        self.layout.seal_plans = seal_plans;
        self.layout.fast_stores = sink.fast;
    }
}

enum Sighting {
    FallThrough,
    Decline,
    Collapse,
}

struct KeyMaps<'a> {
    refs: &'a BTreeMap<NodeId, BindingKey>,
    binds: &'a BTreeMap<(NodeId, String), BindingKey>,
}

impl LaneSink<'_> {
    fn ref_key(&self, e: &Expr) -> Option<BindingKey> {
        if let Expr::Identifier { id, .. } = e {
            self.keys.refs.get(id).cloned()
        } else {
            None
        }
    }

    fn target_key(&self, stmt_id: NodeId, name: &str) -> Option<BindingKey> {
        self.keys.binds.get(&(stmt_id, name.to_string())).cloned()
    }

    fn claimed_base(&self, e: &Expr, frame: &LaneFrame) -> Option<String> {
        match self.ref_key(e) {
            Some(k) => frame
                .pre_header
                .get(&k)
                .or_else(|| frame.nested.get(&k))
                .cloned(),
            None => {
                let name = get_base_identifier(e)?;
                frame
                    .pre_header
                    .values()
                    .chain(frame.nested.values())
                    .find(|n| n.as_str() == name)
                    .cloned()
            }
        }
    }

    fn claimed_target(&self, stmt_id: NodeId, name: &str, frame: &LaneFrame) -> Option<String> {
        match self.target_key(stmt_id, name) {
            Some(k) => frame
                .pre_header
                .get(&k)
                .or_else(|| frame.nested.get(&k))
                .cloned(),
            None => frame
                .pre_header
                .values()
                .chain(frame.nested.values())
                .find(|n| n.as_str() == name)
                .cloned(),
        }
    }

    fn is_guard_ref(&self, e: &Expr, frame: &LaneFrame) -> bool {
        match self.ref_key(e) {
            Some(k) => k == frame.guard_key,
            None => matches!(e, Expr::Identifier { name, .. }
                if name.as_str() == frame.guard_key.name.as_ref()),
        }
    }

    fn is_guard_target(&self, stmt_id: NodeId, name: &str, frame: &LaneFrame) -> bool {
        match self.target_key(stmt_id, name) {
            Some(k) => k == frame.guard_key,
            None => name == frame.guard_key.name.as_ref(),
        }
    }

    fn poison(&mut self, loop_id: NodeId, base: &str) {
        let rec = self.claims.entry((loop_id, base.to_string())).or_default();
        if rec.poisoned() {
            return;
        }
        let dead = std::mem::take(&mut rec.minted);
        rec.offset_k = None;
        rec.state = ClaimState::Poisoned;
        for (stmt_id, _) in dead {
            self.fast.remove(&stmt_id);
        }
    }

    fn decline_step(&mut self, loop_id: NodeId) {
        let bases: Vec<String> = self
            .claims
            .keys()
            .filter(|(l, _)| *l == loop_id)
            .map(|(_, b)| b.clone())
            .collect();
        for base in bases {
            let Some(rec) = self.claims.get_mut(&(loop_id, base)) else {
                continue;
            };
            let dead = std::mem::take(&mut rec.minted);
            if rec.state != ClaimState::Poisoned {
                rec.state = ClaimState::Declined;
            }
            for (stmt_id, _) in dead {
                self.fast.remove(&stmt_id);
            }
        }
    }

    fn book_sighting(&mut self, loop_id: NodeId, base: &str, shape: KeyShape) -> Sighting {
        let rec = self.claims.entry((loop_id, base.to_string())).or_default();
        if rec.poisoned() {
            return Sighting::Decline;
        }
        if !rec.shapes.insert(shape) {
            return Sighting::Decline;
        }
        if rec.shapes.len() > 1 {
            let dead = std::mem::take(&mut rec.minted);
            rec.state = ClaimState::Poisoned;
            for (stmt_id, _) in dead {
                self.fast.remove(&stmt_id);
            }
            return Sighting::Collapse;
        }
        Sighting::FallThrough
    }

    fn note_late_assignment(&mut self, name: &str, key: Option<&BindingKey>) {
        let victims: Vec<NodeId> = self
            .completed
            .iter()
            .filter(|(guard, gkey, loop_id, enclosing)| {
                let hit = match key {
                    Some(tk) => gkey == tk,
                    None => guard == name,
                };
                hit && !self.late_assigned.contains(loop_id)
                    && enclosing.iter().any(|e| self.active_loops.contains(e))
            })
            .map(|(_, _, loop_id, _)| *loop_id)
            .collect();
        for loop_id in victims {
            self.late_assigned.insert(loop_id);
            let bases: Vec<String> = self
                .claims
                .keys()
                .filter(|(l, _)| *l == loop_id)
                .map(|(_, b)| b.clone())
                .collect();
            for base in bases {
                self.poison(loop_id, &base);
            }
        }
    }
}

fn scan_stmts(
    stmts: &[Stmt],
    frames: &mut Vec<LaneFrame>,
    env: &mut ConstEnv,
    sink: &mut LaneSink,
    cond: u32,
) {
    for stmt in stmts {
        scan_stmt(stmt, frames, env, sink, cond);
    }
}

fn scan_stmt(
    stmt: &Stmt,
    frames: &mut Vec<LaneFrame>,
    env: &mut ConstEnv,
    sink: &mut LaneSink,
    cond: u32,
) {
    match stmt {
        Stmt::LocalDecl { names, exprs, .. } => {
            for expr in exprs {
                scan_expr(expr, sink, frames, cond);
            }
            for (name, expr) in names.iter().zip(exprs.iter()) {
                if let Expr::TableCtor { entries, .. } = expr
                    && entries.iter().any(|(k, _)| {
                        !matches!(
                            k,
                            CtorKey::Const {
                                positional: true,
                                ..
                            }
                        )
                    })
                {
                    sink.other_writes.insert(subject_of(sink, expr, name));
                }
            }
            for (idx, name) in names.iter().enumerate() {
                for frame in frames.iter() {
                    if let Some(claim) = sink.claimed_target(stmt.id(), name, frame) {
                        sink.kills
                            .entry((frame.loop_id, claim))
                            .or_default()
                            .insert(Kill::BaseRebound);
                    }
                    if sink.is_guard_target(stmt.id(), name, frame) {
                        sink.loop_kills
                            .entry(frame.loop_id)
                            .or_default()
                            .insert(Kill::StepBroken);
                    }
                }
                let init = match exprs.get(idx) {
                    Some(Expr::Integer { value, .. }) => Some(env.fresh_epoch(*value)),
                    Some(Expr::Identifier { name: src, .. }) => env.get(src),
                    _ => None,
                };
                let init_sites = match exprs.get(idx) {
                    Some(e @ (Expr::TableCtor { .. } | Expr::Call { .. })) => {
                        sink.sites.get(&e.id()).map(|&s| BTreeSet::from([s]))
                    }
                    Some(Expr::Identifier { name: src, .. }) => env.sites(src),
                    _ => None,
                };
                if !matches!(exprs.get(idx), Some(Expr::TableCtor { entries, .. }) if entries.is_empty())
                {
                    let subject = match exprs.get(idx) {
                        Some(e @ Expr::TableCtor { .. }) => {
                            sink.sites.get(&e.id()).map(|&s| WriteSubject::Site(s))
                        }
                        _ => None,
                    }
                    .unwrap_or_else(|| WriteSubject::Name(name.clone()));
                    sink.row_stored.insert(subject);
                }
                let copy_prov = match exprs.get(idx) {
                    Some(e @ Expr::Identifier { .. }) => sink.ref_key(e).map(|key| CopyProv {
                        key,
                        cond,
                        ec: init,
                    }),
                    _ => None,
                };
                env.declare(name, init, init_sites);
                if let Some(prov) = copy_prov {
                    env.set_copied(name, prov);
                }
                for frame in frames.iter_mut() {
                    if sink.is_guard_target(stmt.id(), name, frame) {
                        frame.guard_shadow = true;
                    }
                }
            }
        }
        Stmt::Assignment { name, expr, .. } => {
            scan_expr(expr, sink, frames, cond);
            if !matches!(expr, Expr::TableCtor { entries, .. } if entries.is_empty()) {
                let subject = match expr {
                    Expr::TableCtor { .. } => {
                        sink.sites.get(&expr.id()).map(|&s| WriteSubject::Site(s))
                    }
                    _ => None,
                }
                .unwrap_or_else(|| WriteSubject::Name(name.clone()));
                sink.row_stored.insert(subject);
            }
            let expr_sites = match expr {
                e @ (Expr::TableCtor { .. } | Expr::Call { .. }) => {
                    sink.sites.get(&e.id()).map(|&s| BTreeSet::from([s]))
                }
                Expr::Identifier { name: src, .. } => env.sites(src),
                _ => None,
            };
            env.assign(name, expr_sites);
            for frame in frames.iter_mut() {
                if sink.is_guard_target(stmt.id(), name, frame) {
                    frame.guard_assigned = true;
                    let canonical = match expr {
                        Expr::BinaryOp {
                            op: BinOp::Add,
                            left,
                            right,
                            ..
                        } => {
                            let left_guard = sink.is_guard_ref(left, frame);
                            match (&**right, left_guard) {
                                (Expr::Integer { value, .. }, true) if *value >= 1 => Some(*value),
                                _ => None,
                            }
                        }
                        _ => None,
                    };
                    if cond != frame.cond_base {
                        frame.step_broken = true;
                    } else {
                        match (canonical, frame.step, frame.step_broken) {
                            (Some(c), None, false) => frame.step = Some(c),
                            (Some(c), Some(s), false) if s == c => {}
                            _ => frame.step_broken = true,
                        }
                    }
                }
                if let Some(claim) = sink.claimed_target(stmt.id(), name, frame) {
                    sink.kills
                        .entry((frame.loop_id, claim))
                        .or_default()
                        .insert(Kill::BaseRebound);
                }
            }
            let target_key = sink.target_key(stmt.id(), name);
            sink.note_late_assignment(name, target_key.as_ref());
        }
        Stmt::IndexAssign {
            obj, key, value, ..
        } => {
            scan_expr(obj, sink, frames, cond);
            scan_expr(key, sink, frames, cond);
            scan_expr(value, sink, frames, cond);
            let is_ctor = matches!(value, Expr::TableCtor { .. });
            let row_kind = is_ctor || sink.row_values.contains(&stmt.id());
            let base_subjects = get_base_identifier(obj)
                .and_then(|base| env.sites(base))
                .map(|sites| {
                    sites
                        .iter()
                        .map(|&s| WriteSubject::Site(s))
                        .collect::<Vec<_>>()
                });
            claim_store(
                stmt.id(),
                obj,
                key,
                row_kind,
                frames,
                sink,
                cond,
                &base_subjects,
            );
            if !sink.fast.contains_key(&stmt.id())
                && let Some(base) = get_base_identifier(obj)
            {
                match &base_subjects {
                    Some(subjects) => {
                        for subject in subjects {
                            sink.other_writes.insert(subject.clone());
                        }
                    }
                    None => {
                        sink.other_writes.insert(WriteSubject::Name(base.clone()));
                    }
                }
            }
            if is_ctor && let Some(k) = sink.ref_key(obj) {
                for frame in frames.iter().rev() {
                    if frame.nested.contains_key(&k) {
                        sink.ctor
                            .entry(frame.loop_id)
                            .or_default()
                            .insert(stmt.id());
                        break;
                    }
                }
            }
        }
        Stmt::While {
            condition, body, ..
        } => {
            scan_expr(condition, sink, frames, cond);
            let enclosing: BTreeSet<NodeId> = sink.active_loops.iter().copied().collect();
            let plan_guard = extract_guard(condition)
                .filter(|_| sink.plans.contains_key(&stmt.id()))
                .map(|(g, _)| g.to_string());
            let outer_pushed_at = sink.loop_starts.last().copied().unwrap_or(0);
            sink.loop_starts.push(env.tick);
            let mut pushed = false;
            let mut guard_key: Option<BindingKey> = None;
            let bound = bound_of(condition, sink.keys.refs);
            if let Some(guard) = plan_guard.as_deref()
                && let Some(sets) = sink.plans.get(&stmt.id())
            {
                assert!(
                    guard == sets.guard.name.as_ref(),
                    "the lane's guard '{}' and the plan's guard key '{}' disagree — the \
                     recorded loop and the plan desynced on the guard's binding identity",
                    guard,
                    sets.guard.name
                );
                guard_key = Some(sets.guard.clone());
                // Card 78: a planned loop inside a function body whose
                // bound is not a literal — the guard's value is
                // call-variant, so the exit seals' stamps (the guard
                // value + a constant) regress the extent across calls.
                // Both stamps withhold; the drain answers honestly.
                if sink.fn_depth > 0 && !matches!(bound, Some(BoundId::Lit(_))) {
                    sink.seal_withheld.insert(stmt.id());
                }
                let entry_ec = env
                    .get(guard)
                    .filter(|c| c.epoch > outer_pushed_at)
                    .or_else(|| {
                        carried_entry(
                            env,
                            frames.as_slice(),
                            sink,
                            guard,
                            cond,
                            stmt.id(),
                            bound.as_ref(),
                        )
                    });
                let entry_const = entry_ec.map(|c| c.value);
                if !enclosing.is_empty() {
                    let outermost_pushed_at = sink.loop_starts[0];
                    match bound.as_ref() {
                        Some(BoundId::Lit(_)) => {}
                        Some(BoundId::Key(k)) => {
                            let exact_every_entry = env
                                .get(k.name.as_ref())
                                .is_some_and(|c| c.epoch > outermost_pushed_at);
                            if !exact_every_entry {
                                if env.declares(k.name.as_ref()) {
                                    sink.bound_pending.insert(stmt.id(), k.name.to_string());
                                } else {
                                    sink.bound_moves.insert(stmt.id());
                                }
                            }
                        }
                        None => {
                            sink.bound_moves.insert(stmt.id());
                        }
                    }
                }
                frames.push(LaneFrame {
                    loop_id: stmt.id(),
                    guard_key: sets.guard.clone(),
                    pre_header: sets.pre_header.clone(),
                    nested: sets.nested.clone(),
                    guard_assigned: false,
                    guard_shadow: false,
                    entry_const,
                    cond_base: cond + 1,
                    step: None,
                    step_broken: false,
                    base_sites: sets.base_sites.clone(),
                    planned: true,
                    entry_ec,
                    bound,
                });
                pushed = true;
            } else if let Some(g) = guard_expr(condition)
                && let Expr::Identifier { name, .. } = g
                && let Some(key) = sink.ref_key(g)
            {
                let entry_ec = env.get(name).filter(|c| c.epoch > outer_pushed_at);
                frames.push(LaneFrame {
                    loop_id: stmt.id(),
                    guard_key: key,
                    pre_header: BTreeMap::new(),
                    nested: BTreeMap::new(),
                    guard_assigned: false,
                    guard_shadow: false,
                    entry_const: entry_ec.map(|c| c.value),
                    cond_base: cond + 1,
                    step: None,
                    step_broken: false,
                    base_sites: BTreeMap::new(),
                    planned: false,
                    entry_ec,
                    bound,
                });
                pushed = true;
            }
            sink.loop_depth += 1;
            sink.active_loops.push(stmt.id());
            scan_block(body, frames, env, sink, cond + 1);
            sink.active_loops.pop();
            sink.loop_depth -= 1;
            sink.loop_starts.pop();
            if pushed {
                let frame = frames.pop().expect("pushed implies a frame");
                let step = if frame.step_broken { None } else { frame.step };
                let iv_clean = step == Some(1) && !frame.guard_shadow;
                sink.iv_verdict.insert(frame.loop_id, iv_clean);
                if frame.planned {
                    sink.steps.insert(frame.loop_id, step);
                    if step != Some(1) {
                        sink.decline_step(frame.loop_id);
                        sink.loop_kills
                            .entry(frame.loop_id)
                            .or_default()
                            .insert(Kill::StepBroken);
                    }
                    sink.completed.push((
                        plan_guard.expect("pushed implies a guard"),
                        guard_key.expect("pushed implies the plan's guard key"),
                        stmt.id(),
                        enclosing,
                    ));
                }
            }
        }
        Stmt::Do { body, .. } => {
            scan_block(body, frames, env, sink, cond);
        }
        Stmt::If {
            condition,
            then_body,
            else_body,
            ..
        } => {
            scan_expr(condition, sink, frames, cond);
            let saved = snapshot(frames);
            let saved_env = env.clone();
            let mut then_frames = frames.clone();
            let mut then_env = env.clone();
            scan_stmts(then_body, &mut then_frames, &mut then_env, sink, cond + 1);
            let mut else_frames = frames.clone();
            let mut else_env = env.clone();
            scan_stmts(else_body, &mut else_frames, &mut else_env, sink, cond + 1);
            for (i, frame) in frames.iter_mut().enumerate() {
                frame.guard_assigned =
                    saved[i].0 || then_frames[i].guard_assigned || else_frames[i].guard_assigned;
                frame.step_broken =
                    frame.step_broken || then_frames[i].step_broken || else_frames[i].step_broken;
            }
            restore(frames, &saved);
            *env = saved_env;
            let names: Vec<String> = env.bindings.keys().cloned().collect();
            for name in names {
                let t = then_env
                    .bindings
                    .get(&name)
                    .and_then(|f| f.entry)
                    .map(|c| c.value);
                let e = else_env
                    .bindings
                    .get(&name)
                    .and_then(|f| f.entry)
                    .map(|c| c.value);
                let sites = match (
                    then_env.bindings.get(&name).and_then(|f| f.sites.clone()),
                    else_env.bindings.get(&name).and_then(|f| f.sites.clone()),
                ) {
                    (Some(ts), Some(es)) if ts == es => Some(ts),
                    _ => None,
                };
                if t != e || t.is_none() {
                    env.assign(&name, sites);
                } else {
                    env.set_sites(&name, sites);
                }
            }
        }
        Stmt::Print { exprs, .. } => {
            for e in exprs {
                scan_expr(e, sink, frames, cond);
            }
        }
        Stmt::Expr { expr, .. } => scan_expr(expr, sink, frames, cond),
        Stmt::Return { value, .. } => {
            if let Some(e) = value {
                scan_expr(e, sink, frames, cond);
            }
        }
        Stmt::Break { .. } => {
            if let Some(frame) = frames.iter().rev().find(|f| f.planned) {
                sink.loop_kills
                    .entry(frame.loop_id)
                    .or_default()
                    .insert(Kill::Break);
            }
        }
    }
}

fn scan_block(
    stmts: &[Stmt],
    frames: &mut Vec<LaneFrame>,
    env: &mut ConstEnv,
    sink: &mut LaneSink,
    cond: u32,
) {
    let saved = snapshot(frames);
    env.enter_block();
    scan_stmts(stmts, frames, env, sink, cond);
    for (frame, s) in frames.iter_mut().zip(&saved) {
        frame.guard_assigned = frame.guard_assigned || s.0;
    }
    restore(frames, &saved);
    env.exit_block();
}

#[allow(clippy::too_many_arguments)]
fn claim_store(
    stmt_id: NodeId,
    obj: &Expr,
    key: &Expr,
    row_kind: bool,
    frames: &[LaneFrame],
    sink: &mut LaneSink,
    cond: u32,
    base_subjects: &Option<Vec<WriteSubject>>,
) {
    let row_subject = |base: &str| -> Vec<WriteSubject> {
        match base_subjects {
            Some(subjects) => subjects.clone(),
            None => vec![WriteSubject::Name(base.to_string())],
        }
    };
    let Some(base) = get_base_identifier(obj) else {
        return;
    };
    if matches!(obj, Expr::Identifier { .. }) {
        for frame in frames.iter().rev() {
            let Some(claim) = sink.claimed_base(obj, frame) else {
                continue;
            };
            if guard_key_shape(key, &frame.guard_key.name, sink.index_base).is_none() {
                sink.poison(frame.loop_id, &claim);
            }
        }
    }
    for frame in frames.iter().rev() {
        if !frame.planned {
            continue;
        }
        if !frame.guard_live() {
            continue;
        }
        if sink.late_assigned.contains(&frame.loop_id) {
            continue;
        }
        let Some(shape) = guard_key_shape_by(key, |e| sink.is_guard_ref(e, frame), sink.index_base)
        else {
            continue;
        };
        let k_phys = match shape {
            KeyShape::Guard => -sink.index_base,
            KeyShape::GuardOffset(k) => k,
        };
        match sink.book_sighting(frame.loop_id, base, shape) {
            Sighting::Decline | Sighting::Collapse => continue,
            Sighting::FallThrough => {}
        }
        if let Some(rec) = sink.claims.get_mut(&(frame.loop_id, base.clone()))
            && rec.entry.is_none()
        {
            rec.entry = frame.entry_const;
        }
        let first = frame.entry_const;
        let admitted = matches!(first, Some(c) if c.checked_add(k_phys).is_some_and(|v| v >= 0));
        if !admitted {
            continue;
        }
        let starts_at_zero = matches!(first, Some(c) if c.checked_add(k_phys) == Some(0));
        let Some(base_key) = sink.ref_key(obj) else {
            continue;
        };
        let route_pre_header = frame.pre_header.contains_key(&base_key);
        let route_nested = frame.nested.contains_key(&base_key);
        if !route_pre_header && !route_nested {
            continue;
        }
        if row_kind
            && (sink.row_stored.contains(&WriteSubject::Name(base.clone()))
                || frame.base_sites.get(base).is_some_and(|ss| {
                    ss.iter()
                        .any(|s| sink.row_stored.contains(&WriteSubject::Site(*s)))
                }))
        {
            continue;
        }
        if row_kind && sink.loop_depth != 1 {
            continue;
        }
        {
            if let Some(rec) = sink.claims.get_mut(&(frame.loop_id, base.clone())) {
                let maxed = rec.offset_k.is_none_or(|current| k_phys > current);
                if maxed {
                    rec.offset_k = Some(k_phys);
                }
            }
        }
        if route_pre_header {
            if cond != frame.cond_base {
                sink.kills
                    .entry((frame.loop_id, base.clone()))
                    .or_default()
                    .insert(Kill::ConditionalStore);
                return;
            }
            if !starts_at_zero {
                return;
            }
            sink.fast.insert(
                stmt_id,
                FastStoreElig {
                    loop_id: frame.loop_id,
                    base: base_key.clone(),
                    key: shape,
                    row_reserve: false,
                },
            );
            if let Some(rec) = sink.claims.get_mut(&(frame.loop_id, base.clone())) {
                rec.minted.push((stmt_id, k_phys));
                rec.base_key = Some(base_key.clone());
            }
            if row_kind {
                for subject in row_subject(base) {
                    sink.row_stored.insert(subject);
                }
            }
            return;
        }
        if route_nested {
            continue;
        }
    }
    if row_kind && matches!(obj, Expr::Identifier { .. }) {
        for subject in row_subject(base) {
            sink.row_stored.insert(subject);
        }
    }
}

fn scan_expr(expr: &Expr, sink: &mut LaneSink, frames: &[LaneFrame], cond: u32) {
    match expr {
        Expr::Function { params, body, .. } => {
            let saved_depth = sink.loop_depth;
            let saved_loops = std::mem::take(&mut sink.active_loops);
            let saved_starts = std::mem::take(&mut sink.loop_starts);
            sink.loop_depth = 0;
            sink.fn_depth += 1;
            let mut fresh = Vec::new();
            let mut env = ConstEnv::new();
            for p in params {
                env.declare(p, None, None);
            }
            scan_stmts(body, &mut fresh, &mut env, sink, cond);
            sink.fn_depth -= 1;
            sink.loop_depth = saved_depth;
            sink.active_loops = saved_loops;
            sink.loop_starts = saved_starts;
        }
        Expr::TableCtor { entries, .. } => {
            for (k, v) in entries {
                if let CtorKey::Expr(ke) = k {
                    scan_expr(ke, sink, frames, cond);
                }
                scan_expr(v, sink, frames, cond);
            }
        }
        Expr::Index { obj, key, .. } => {
            if get_base_identifier(obj).is_some() {
                for frame in frames.iter() {
                    let Some(claim) = sink.claimed_base(obj, frame) else {
                        continue;
                    };
                    let key_k =
                        guard_key_shape_by(key, |e| sink.is_guard_ref(e, frame), sink.index_base)
                            .map(|shape| match shape {
                                KeyShape::Guard => -sink.index_base,
                                KeyShape::GuardOffset(k) => k,
                            });
                    let spared = match key_k {
                        Some(k_r) => match sink.claims.get(&(frame.loop_id, claim.clone())) {
                            Some(rec) if !rec.minted.is_empty() => {
                                rec.minted.first().is_some_and(|&(_, k_s)| k_r > k_s)
                            }
                            _ => {
                                sink.read_sights
                                    .entry((frame.loop_id, claim.clone()))
                                    .or_default()
                                    .push(k_r);
                                true
                            }
                        },
                        None => false,
                    };
                    if !spared {
                        sink.kills
                            .entry((frame.loop_id, claim))
                            .or_default()
                            .insert(Kill::ObservableRead);
                    }
                }
            }
            scan_expr(obj, sink, frames, cond);
            scan_expr(key, sink, frames, cond);
        }
        Expr::Field { obj, .. } => {
            if get_base_identifier(obj).is_some() {
                for frame in frames.iter() {
                    if let Some(claim) = sink.claimed_base(obj, frame) {
                        sink.kills
                            .entry((frame.loop_id, claim))
                            .or_default()
                            .insert(Kill::FieldRead);
                    }
                }
            }
            scan_expr(obj, sink, frames, cond);
        }
        Expr::UnaryOp { op, expr, .. } => {
            if matches!(op, UnOp::Len) && get_base_identifier(expr).is_some() {
                for frame in frames.iter() {
                    if let Some(claim) = sink.claimed_base(expr, frame) {
                        let ks = sink.kills.entry((frame.loop_id, claim)).or_default();
                        ks.insert(Kill::ObservableRead);
                        ks.insert(Kill::LenObserved);
                    }
                }
            }
            scan_expr(expr, sink, frames, cond);
        }
        Expr::BinaryOp { left, right, .. } => {
            scan_expr(left, sink, frames, cond);
            scan_expr(right, sink, frames, cond);
        }
        Expr::Call { callee, args, .. } => {
            scan_expr(callee, sink, frames, cond);
            for a in args {
                scan_expr(a, sink, frames, cond);
            }
        }
        Expr::Integer { .. }
        | Expr::Float { .. }
        | Expr::Boolean { .. }
        | Expr::String { .. }
        | Expr::Nil { .. }
        | Expr::Identifier { .. }
        | Expr::SysAllocCount { .. }
        | Expr::SysExecCount { .. }
        | Expr::FfiModule { .. }
        | Expr::AsyncModule { .. } => {}
    }
}

fn subject_of(sink: &LaneSink<'_>, expr: &Expr, name: &str) -> WriteSubject {
    match sink.sites.get(&expr.id()) {
        Some(&s) => WriteSubject::Site(s),
        None => WriteSubject::Name(name.to_string()),
    }
}

fn guard_expr(condition: &Expr) -> Option<&Expr> {
    if let Expr::BinaryOp {
        op: BinOp::LessThan,
        left,
        ..
    } = condition
    {
        Some(left)
    } else {
        None
    }
}

fn bound_of(condition: &Expr, refs: &BTreeMap<NodeId, BindingKey>) -> Option<BoundId> {
    let Expr::BinaryOp {
        op: BinOp::LessThan,
        right,
        ..
    } = condition
    else {
        return None;
    };
    match &**right {
        Expr::Integer { value, .. } => Some(BoundId::Lit(*value)),
        e @ Expr::Identifier { .. } => refs.get(&e.id()).cloned().map(BoundId::Key),
        _ => None,
    }
}

fn carried_entry(
    env: &ConstEnv,
    frames: &[LaneFrame],
    sink: &mut LaneSink,
    guard: &str,
    cond: u32,
    loop_id: NodeId,
    bound: Option<&BoundId>,
) -> Option<EntryConst> {
    let outer = frames.last()?;
    if !sink.clean_loops.contains(&outer.loop_id) {
        return None;
    }
    let prov = env.bindings.get(guard)?.copied.as_ref()?;
    if prov.key != outer.guard_key {
        return None;
    }
    if prov.cond != outer.cond_base || cond != outer.cond_base {
        return None;
    }
    let ec = outer.entry_ec?;
    if prov.ec != Some(ec) {
        return None;
    }
    if !outer.guard_live() || outer.step.is_some() || outer.step_broken {
        return None;
    }
    if outer.bound.is_some() && outer.bound.as_ref() == bound {
        sink.same_bound.insert(loop_id);
    }
    sink.carried.insert(loop_id, outer.loop_id);
    Some(ec)
}

struct CarrierFinder<'a> {
    refs: &'a BTreeMap<NodeId, BindingKey>,
    num_assigns: &'a BTreeMap<BindingKey, Vec<NumExpr>>,
    clean: BTreeSet<NodeId>,
}

impl crate::visit::Visitor for CarrierFinder<'_> {
    type Break = std::convert::Infallible;

    fn visit_while(
        &mut self,
        condition: &Expr,
        body: &[Stmt],
        _loc: crate::ast::Loc,
        id: NodeId,
    ) -> Result<(), Self::Break> {
        if is_carrier(condition, body, self.refs, self.num_assigns) {
            self.clean.insert(id);
        }
        crate::visit::walk_expr(self, condition)?;
        crate::visit::walk_stmts(self, body)
    }
}

fn is_carrier(
    condition: &Expr,
    body: &[Stmt],
    refs: &BTreeMap<NodeId, BindingKey>,
    num_assigns: &BTreeMap<BindingKey, Vec<NumExpr>>,
) -> bool {
    let Some(g) = guard_expr(condition) else {
        return false;
    };
    if !matches!(g, Expr::Identifier { .. }) {
        return false;
    }
    let Some(key) = refs.get(&g.id()) else {
        return false;
    };
    let bound = bound_of(condition, refs);
    if bound.is_none() {
        return false;
    }
    if let Some(BoundId::Key(k)) = &bound
        && body_touches_name(body, k.name.as_ref())
    {
        return false;
    }
    if crate::ast::has_early_exit(body) || super::infer::body_has_call(body) {
        return false;
    }
    super::infer::guard_provably_nonneg(num_assigns, key)
}

fn body_touches_name(stmts: &[Stmt], name: &str) -> bool {
    struct Touch<'a>(&'a str, bool);
    impl crate::visit::Visitor for Touch<'_> {
        type Break = std::convert::Infallible;

        fn visit_assignment(
            &mut self,
            n: &str,
            expr: &Expr,
            _loc: crate::ast::Loc,
            _id: NodeId,
        ) -> Result<(), Self::Break> {
            self.1 |= n == self.0;
            crate::visit::walk_expr(self, expr)
        }

        fn visit_local_decl(
            &mut self,
            names: &[String],
            exprs: &[Expr],
            _loc: crate::ast::Loc,
            _id: NodeId,
        ) -> Result<(), Self::Break> {
            self.1 |= names.iter().any(|n| n == self.0);
            for e in exprs {
                crate::visit::walk_expr(self, e)?;
            }
            Ok(())
        }
    }
    let mut v = Touch(name, false);
    let _ = crate::visit::walk_stmts(&mut v, stmts);
    v.1
}

fn is_nondecreasing_write(name: &str, expr: &Expr) -> bool {
    let Expr::BinaryOp {
        op: BinOp::Add,
        left,
        right,
        ..
    } = expr
    else {
        return false;
    };
    let is_name = |e: &Expr| matches!(e, Expr::Identifier { name: n, .. } if n == name);
    let is_nonneg = |e: &Expr| matches!(e, Expr::Integer { value, .. } if *value >= 0);
    (is_name(left) && is_nonneg(right)) || (is_nonneg(left) && is_name(right))
}

struct LoopSite<'a> {
    pending: &'a BTreeMap<NodeId, String>,
    loops: Vec<NodeId>,
    fns: Vec<Option<NodeId>>,
    site: BTreeMap<NodeId, (NodeId, Option<NodeId>)>,
}

impl crate::visit::Visitor for LoopSite<'_> {
    type Break = std::convert::Infallible;

    fn visit_while(
        &mut self,
        condition: &Expr,
        body: &[Stmt],
        _loc: crate::ast::Loc,
        id: NodeId,
    ) -> Result<(), Self::Break> {
        if self.pending.contains_key(&id)
            && let (Some(outer), Some(func)) = (self.loops.first(), self.fns.last())
        {
            self.site.insert(id, (*outer, *func));
        }
        crate::visit::walk_expr(self, condition)?;
        self.loops.push(id);
        let walked = crate::visit::walk_stmts(self, body);
        self.loops.pop();
        walked
    }

    fn visit_function(
        &mut self,
        _params: &[String],
        body: &[Stmt],
        id: NodeId,
    ) -> Result<(), Self::Break> {
        let saved = std::mem::take(&mut self.loops);
        self.fns.push(Some(id));
        let walked = crate::visit::walk_stmts(self, body);
        self.fns.pop();
        self.loops = saved;
        walked
    }
}

struct BoundJudge<'a> {
    name: &'a str,
    outer: NodeId,
    func: Option<NodeId>,
    loops: Vec<NodeId>,
    own: bool,
    depth: usize,
    shadow: usize,
    lowers: bool,
}

impl crate::visit::Visitor for BoundJudge<'_> {
    type Break = std::convert::Infallible;

    fn enter_stmt(&mut self, stmt: &Stmt) -> Result<(), Self::Break> {
        if self.lowers || !self.own || self.shadow > 0 {
            return Ok(());
        }
        let judged = self.depth > 0 || self.loops.first() == Some(&self.outer);
        if !judged {
            return Ok(());
        }
        self.lowers = match stmt {
            Stmt::LocalDecl { names, .. } => {
                self.depth == 0 && names.iter().any(|n| n == self.name)
            }
            Stmt::Assignment { name, expr, .. } => {
                *name == self.name && !is_nondecreasing_write(self.name, expr)
            }
            _ => false,
        };
        Ok(())
    }

    fn visit_while(
        &mut self,
        condition: &Expr,
        body: &[Stmt],
        _loc: crate::ast::Loc,
        id: NodeId,
    ) -> Result<(), Self::Break> {
        crate::visit::walk_expr(self, condition)?;
        self.loops.push(id);
        let walked = crate::visit::walk_stmts(self, body);
        self.loops.pop();
        walked
    }

    fn visit_function(
        &mut self,
        params: &[String],
        body: &[Stmt],
        id: NodeId,
    ) -> Result<(), Self::Break> {
        let saved = (
            std::mem::take(&mut self.loops),
            self.own,
            self.depth,
            self.shadow,
        );
        if self.own {
            self.depth += 1;
            if params.iter().any(|p| p == self.name) {
                self.shadow += 1;
            }
        } else if Some(id) == self.func {
            self.own = true;
            self.depth = 0;
            self.shadow = 0;
        }
        let walked = crate::visit::walk_stmts(self, body);
        self.loops = saved.0;
        self.own = saved.1;
        self.depth = saved.2;
        self.shadow = saved.3;
        walked
    }
}
