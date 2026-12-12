use super::*;

#[derive(Clone)]
struct LaneFrame {
    loop_id: NodeId,
    // Card 48: the guard's BINDING key (the plan carries it — the
    // walk's loop-point resolution). Every guard comparison is a key
    // comparison; the name inside the key is the fallback face for a
    // reference the recorded maps cannot key.
    guard_key: BindingKey,
    // Card 48: the planned bases, keyed by binding. A decl mid-loop
    // mints a NEW key (never one of these), so a scoped shadow of a
    // claimed base's name no longer kills the claim — the shadow's
    // stores resolve to their own key and route nowhere; the claim's
    // seal reads its own binding by key at the exit. The old
    // `shadowed` name-set this replaces was the by-name radius: any
    // decl of the name killed the claim for the whole loop.
    pre_header: BTreeMap<BindingKey, String>,
    nested: BTreeMap<BindingKey, String>,
    guard_assigned: bool,
    guard_shadow: bool,
    // The guard's EXACT value at the loop's entry, from the scan's
    // ConstEnv — the only entry fact the lane trusts, and (Card 43)
    // exact on EVERY entry or None: the re-entry filter at the push
    // drops a constant whose establishing decl does not re-execute
    // inside every enclosing loop. See LaneClaims::entry for why the
    // walker's shape-derived bound is not one.
    entry_const: Option<i64>,
    // Card 29: the seal's shape facts, gathered during the same scan
    // that mints the stores. cond_base is the conditional-depth the
    // frame's own body top level sits at (a store minted deeper rides
    // an if or a nested loop — it keeps the in-arm maintenance). step
    // is the guard's uniform constant increment; step_broken records
    // any guard movement the extent formula cannot model.
    cond_base: u32,
    step: Option<i64>,
    step_broken: bool,
    // Card 45: the plan bases' real allocation sites — the claims'
    // subject identity (the sole-writer count and the row-store face
    // read the table through these, never through the name alone).
    base_sites: BTreeMap<String, BTreeSet<usize>>,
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

// The provenance-carrying constant. `epoch` is the scan tick of the
// literal decl that established the value — the fact the re-entry law
// (Card 43) reads: a constant is an entry fact at a loop only if that
// decl re-executes inside every enclosing loop, i.e. its epoch
// postdates the innermost enclosing loop's start. A copy carries its
// source's whole EntryConst, so the law judges the copy by the decl
// that established its source.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct EntryConst {
    value: i64,
    epoch: u64,
}

// Card 45: the binding's table identity rides beside the constant.
// `sites` names the allocation sites the binding's current value was
// born at — Some only where the scan can name them (a table or
// ffi.new initializer, a copy of such a binding); a plain assignment
// or any other initializer unresolves. None means "this name may
// hold a table the scan cannot name": its stores key the write
// ledgers by NAME (the whole by-name radius this card replaces for
// resolvable bases), never silently to a site.
#[derive(Clone, Default)]
struct BindFact {
    entry: Option<EntryConst>,
    sites: Option<BTreeSet<usize>>,
}

#[derive(Clone)]
struct ConstEnv {
    bindings: BTreeMap<String, BindFact>,
    shadows: Vec<BTreeMap<String, Option<BindFact>>>,
    // The scan's literal-decl clock: `fresh_epoch` increments it and
    // the minted epoch names the decl's scan position relative to the
    // enclosing loops' start ticks (the sink's loop_starts).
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

    // A literal decl mints a fresh epoch. Plain assignments never do —
    // they invalidate unconditionally (the conservative law Card 35
    // landed), and a copy re-uses the source's epoch wholesale.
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
        self.bindings
            .insert(name.to_string(), BindFact { entry: init, sites });
    }

    fn assign(&mut self, name: &str, sites: Option<BTreeSet<usize>>) {
        self.bindings
            .insert(name.to_string(), BindFact { entry: None, sites });
    }

    // The if-merge's site half: the entry verdict stands (the values
    // agreed), only the site identity is decided here.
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

// Card 48: the plan's shapes as the scan reads them — each base's
// BINDING key mapped to its claim name (the lane's internal claim
// handle; the key's own name IS the claim name, both minted from the
// walk's one loop-point resolution), plus each pre-header base's real
// allocation sites (the claim's subject identity, Card 45) and the
// guard's binding key. The key is the route: a store whose base
// resolves to one of these keys claims the route; a shadow's store
// resolves to its own key and never answers for the claim. A
// reference the recorded maps cannot key routes by name or declines,
// per face — the fallback is today's behavior or stricter, never
// looser.
struct PlanSets {
    pre_header: BTreeMap<BindingKey, String>,
    nested: BTreeMap<BindingKey, String>,
    base_sites: BTreeMap<String, BTreeSet<usize>>,
    guard: BindingKey,
}

// Card 45: a write-ledger subject — the table an event touched. A
// site where the scan can name one; the binding's name otherwise (an
// unresolvable base — a parameter, a call result — keeps the whole
// by-name radius: it kills claims whose base bears the same name,
// exactly as the name-keyed sets did).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum WriteSubject {
    Site(usize),
    Name(String),
}

// Card 46: the kill reasons. ONE event records the reason(s) it gives
// — the same event used to be inserted into two or three parallel
// sets — and each proof declares the reasons it tolerates (the law
// table on `Claim`):
//   - ObservableRead: a mid-loop read of the base that can observe
//     the written extent (Card 33's behind-the-cursor reads, the
//     read-sights resolve, and the extent face of a `#` read).
//   - FieldRead: a mid-loop Field read of the base (the str lane's
//     ghost key, outside the guard-offset algebra).
//   - ConditionalStore: a store minted under control flow — its
//     skipped iterations would leave the extent story short.
//   - BaseRebound: the base's binding shadowed or reassigned
//     mid-loop — the exit seal would resolve the wrong table.
//   - StepBroken: the guard's uniform-constant-step story broken (a
//     shadow of the guard's name, a non-canonical or non-unit
//     increment) — the extent arithmetic is dead.
//   - Break: the loop broke — the exit is not the loop's natural one.
//   - LenObserved: a mid-loop `#` read of the base — the running Lua
//     length is observable, which the border face cannot replay. It
//     rides BESIDE ObservableRead on the same event (the read
//     observes both faces); no event carries it alone today, so the
//     len seal's tolerance of it is a declaration, not an escape.
// A late guard write is NOT a kill: it poisons (ClaimState::Poisoned)
// — the whole claim dies, mints and offset alike.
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

// Card 46: the claim's life. Live — the mints stand. Declined — the
// Q4 step decline removed the mints but the claim stayed COHERENT, so
// the key offset survives for the reserve envelope. Poisoned — the
// claim is incoherent (a collapse, a late guard write, a wrong-guard
// store): everything dies, the offset retracts too.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
enum ClaimState {
    #[default]
    Live,
    Declined,
    Poisoned,
}

struct LaneSink<'a> {
    plans: &'a BTreeMap<NodeId, PlanSets>,
    // Card 45: the lattice's node → site map, so the scan can key the
    // write ledgers by the initializer's allocation site.
    sites: &'a BTreeMap<NodeId, usize>,
    row_values: &'a BTreeSet<NodeId>,
    // Card 48: the walk's recorded resolutions — every expression
    // identifier's binding key, every decl/assign target's key. The
    // one authority for "which binding is this name HERE".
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
    // Card 48: (guard name, guard key, loop id, enclosing loops) —
    // the late-assignment face matches by KEY where both sides carry
    // one, by name only as the fallback.
    completed: Vec<(String, BindingKey, NodeId, BTreeSet<NodeId>)>,
    late_assigned: BTreeSet<NodeId>,
    // Card 46: THE kill ledger — (loop, base) → the reasons recorded
    // against the claim, one insert per event face. Replaces
    // seal_kills + border_kills + len_reads: which kill kills which
    // proof is now the proofs' own tolerance lists (Claim::len_seal,
    // Claim::border_proof), not a distributed insert discipline.
    // loop_kills holds the LOOP-scoped reasons (the guard's story
    // broke, the loop broke) — loop facts, not claim facts — and the
    // finalization unions them into every claim of the loop. steps
    // keeps the step VALUE (None means the story broke) for the seal
    // plan's extent arithmetic; read_sights keeps Card 33's deferred
    // reads (values, resolved against the claim's own key offset —
    // the resolution lands in `kills`).
    kills: BTreeMap<(NodeId, String), BTreeSet<Kill>>,
    loop_kills: BTreeMap<NodeId, BTreeSet<Kill>>,
    steps: BTreeMap<NodeId, Option<i64>>,
    // Card 30: the border-seal plans, collected beside the FillProofs
    // — (loop, base) -> the claim's key offset k. Only proof-carrying
    // claims land here; the lowerer emits under --len=run alone.
    // Card 48: keyed by the claim's binding key (the facts the
    // lowerer reads all speak keys now).
    border_seals: BTreeMap<NodeId, BTreeMap<BindingKey, i64>>,
    // Card 33: the mid-loop reads recorded while the claim's store was
    // still unscanned — the read precedes the store in the body, so
    // its honesty is decided against the claim's own key offset after
    // the scan (the store key is unknown at read-scan time). The
    // after-store reads spare or kill inline.
    read_sights: BTreeMap<(NodeId, String), Vec<i64>>,
    // Card 43: the ConstEnv tick at which each enclosing loop started,
    // ALL loops (planned or not — a frame only pushes for a planned
    // loop, but an unplanned enclosing loop re-executes the body
    // exactly like a planned one, so the re-entry law must consult
    // every one). P1's own outer loop is unplanned; a frames-only
    // stack would have kept its inner claim's bogus first-entry fact.
    loop_starts: Vec<u64>,
}

// Card 46: ONE claim object. The proofs are its methods: each declares
// the kill reasons it tolerates, and the conjuncts it still checks
// itself (the entry fact, the sole-writer count, the scalar face) are
// the ones that are not kill events.
#[derive(Default)]
struct Claim {
    shapes: BTreeSet<KeyShape>,
    minted: Vec<(NodeId, i64)>,
    // The claim's ENTRY fact — the guard's exact value when the loop
    // is entered, stamped from the frame's ConstEnv constant. Every
    // entry-value conjunct (the mint's first-key-at-physical-zero,
    // the seal's, the border proof's) reads THIS, never a
    // shape-derived bound: the walker's num_assigns list is a lower
    // bound at best (a min over shapes — `local i = 0; i = 5` enters
    // at 5 with the bound reading 0) and not scope-faithful at worst
    // (a shadowing decl REPLACES the list and the name survives the
    // exit, so the bound could even pass a negative runtime guard
    // past the nonneg gate — the arm writing below the span). The
    // ConstEnv is exact by construction: literal decls and copies,
    // invalidated by every plain assignment, every block restore and
    // every if-merge disagreement. Exact by re-entry too (Card 43):
    // the frame's push keeps a constant only when its establishing
    // decl re-executes inside every enclosing loop, so the fact is
    // exact on every entry or it is None. A claim whose entry fact is
    // None never mints and never seals — the checked lane keeps it
    // exact.
    entry: Option<i64>,
    // The claim's key-offset fact — the max k_phys this claim's stores
    // carried while their shapes stayed coherent. It feeds the reserve
    // envelope's widened bound (the loop's `key_offset`), which speaks
    // the LOOP's key range, not the fast arm's fate: a store that
    // declines under the D3 Q4 predicate still keys the envelope (the
    // pre-card mint set the offset, and the reserve's stamp — the `#`
    // face under Reserve policy — is pinned to that arithmetic). Only
    // an INCOHERENT claim retracts it (a collapse, a late guard
    // assignment, a wrong-guard store — the poisons below).
    offset_k: Option<i64>,
    // Card 48: the claimed base's binding key — set when the claim
    // mints (the route resolved the base's key). The facts the
    // lowerer reads (seal_plans, border_seals) are keyed by it; the
    // (loop, name) pair stays as this map's internal handle. A claim
    // that never minted carries None and never reaches the facts.
    base_key: Option<BindingKey>,
    kills: BTreeSet<Kill>,
    state: ClaimState,
}

impl Claim {
    fn poisoned(&self) -> bool {
        self.state == ClaimState::Poisoned
    }

    // Card 46, the tolerance table, the len seal row: tolerates
    // LenObserved and nothing else. The loop-scoped kills (Break,
    // StepBroken) ride in the same set — the finalization unions
    // them in.
    fn sealable(&self) -> bool {
        !self.kills.iter().any(|k| *k != Kill::LenObserved)
    }

    // Card 46, the tolerance table, the border proof row: tolerates
    // ObservableRead and FieldRead (a read observes len, never
    // border — Card 32's law, now a table row instead of a
    // distributed invariant). Verdict: the claim's key offset k, the
    // seal's arithmetic — None means no proof.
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
        };
        scan_stmts(stmts, &mut Vec::new(), &mut ConstEnv::new(), &mut sink, 0);
        // Card 33: the before-store reads resolve here. A read
        // recorded while the claim's store was still unscanned
        // precedes it in the body: at its every execution the write
        // cursor sits at the claim's own store key, so a read at or
        // ahead of that key (k_r >= k_s) never touches a written cell
        // — the sealed shape's stale extent and the running extent
        // agree (both answer absent) and the seal survives. A read
        // behind the cursor observes the running extent — the kill
        // stands. A (loop, base) with no live claim keeps the kill
        // (nothing to spare).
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
            // D3: the offset rides the claim's key shape (`offset_k`),
            // which survives the Q4 step decline — the reserve
            // envelope's widened bound speaks the loop's stores, not
            // the fast arm's fate. Collapsed claims retracted it.
            if let Some(k) = rec.offset_k {
                let entry = key_offsets.entry(*loop_id).or_insert(None);
                if entry.is_none_or(|current| k > current) {
                    *entry = Some(k);
                }
            }
        }
        // Card 45: the claims are counted per ALLOCATION SITE — two
        // fills of one table under two names are two claims on one
        // site and neither proofs (P22); two same-named fills of two
        // different tables are two claims on two sites and each stands
        // on its own. A claim whose base carries no plan sites cannot
        // mint (its routes all decline), so it is not counted and
        // never proofs.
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
        // Card 46: the claim's kill set — its own ledger entries (the
        // claim-scoped events) united with the loop-scoped ones (the
        // guard's story broke, the loop broke). From here the proofs
        // read nothing but the claim.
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
            // Card 30: the physical-zero conjunct is base-agnostic —
            // the first store's physical index is entry + k with
            // k = -index_base (Guard) or the offset (GuardOffset), so
            // `entry + k == 0` reads the same in both spellings (base-1:
            // entry 1, k -1; base-0: entry 0, k 0). The old `index_base() == 1`
            // conjunct was the 1-based definition of "physical zero"
            // talking, and it kept every base-0 prefix fill out of the
            // Run-mode proofs — the unification gap. The entry fact is
            // the claim's own ConstEnv constant (Claim::entry):
            // exact or absent, never a shape-derived bound — the bound
            // admitted a first store above physical zero and the
            // proof's border stamp lied with it.
            let starts_at_phys_zero = rec.entry.is_some_and(|entry| {
                !rec.minted.is_empty()
                    && rec
                        .minted
                        .iter()
                        .all(|(_, k)| entry.checked_add(*k) == Some(0))
            });
            let no_break = !rec.kills.contains(&Kill::Break);
            // Card 32: sole_writer drops its row_stored conjunct. The
            // conjunct refused every row-valued fill — the birth mint
            // inserts the base into row_stored — which kept the whole
            // `t[i] = {}` family off the border face and the checked
            // lane under --len=run. Its second-store face (a repeat
            // row store that declined the mint) is other_writes'
            // jurisdiction: every non-minted IndexAssign to the base
            // lands there, so the one-writer story is unchanged. The
            // binding-identity and conditional-store faces are kill
            // events (BaseRebound, ConditionalStore) on the claim's
            // own set now; the row_stored ledger itself stays — the
            // mint-decline replace law reads it.
            // Card 45: the one-writer story speaks SITES. The claim's
            // sites are its plan base's real sites; every one must be
            // claimed by this claim alone, and no write ledger entry
            // may touch any of them. The name arm stays as the
            // fallback radius for unresolvable bases (a parameter's
            // store keyed by its name kills a same-named claim, as it
            // always did).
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
            // Card 30: the border face's two conjuncts. The stamp the
            // proof justifies is a CONTIGUITY law — border under Run is
            // the contiguous-prefix end, so the fill must advance by
            // one (a stride fill leaves gaps the reserve's high-water
            // stamp would lie about). And a mid-loop `#` read observes
            // the running Lua length, which no exit stamp can replay
            // (LenObserved — Card 32's cell-read kills, ObservableRead
            // and FieldRead, are this proof's TOLERATED reasons: a
            // read observes len, never border).
            let contiguous = sink.steps.get(loop_id).copied().flatten() == Some(1);
            if starts_at_phys_zero
                && no_break
                && sole_writer
                && scalar
                && contiguous
                && let Some(border_k) = rec.border_proof()
            {
                // Card 45: the proof is a property of each allocation
                // site the claim's base can name — choose_len reads it
                // by site, so it can only ever answer a lookup for one
                // of these very tables.
                for s in &claim_sites {
                    sink.fill_proofs
                        .insert(*s, crate::shape::FillProof { prefix_run: true });
                }
                // The border seal rides the proof: the claim's key
                // offset is the seal's arithmetic (all minted stores
                // share one shape, so one k speaks for the claim).
                // Card 48: keyed by the claim's binding key — the
                // lowerer resolves the sealed table through it.
                sink.border_seals.entry(*loop_id).or_default().insert(
                    rec.base_key
                        .clone()
                        .expect("a proof-carrying claim minted — its base key is recorded"),
                    border_k,
                );
            }
        }
        self.layout.fill_proofs = sink.fill_proofs;
        self.layout.border_seals = sink.border_seals;
        for (loop_id, max_k) in key_offsets {
            if let Some(plan) = self.layout.reserve_plans.get_mut(&loop_id) {
                plan.key_offset = max_k;
            }
        }
        // Card 29: the seal pass. A (loop, base) claim seals when its
        // minted stores are all scalar (pre_header direct fills — the
        // row_reserve route keeps its in-arm maintenance), the loop
        // never broke, the guard kept its uniform constant step, and
        // nothing killed the claim (Card 46: the len seal tolerates
        // LenObserved and nothing else — every other reason on the
        // claim's own set, loop-scoped ones included, is fatal).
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
            // D3 Q4 conjunct 2, belt on the seal itself: only a unit
            // ascending step's extent formula lands on the written
            // frontier; a stride's `guard_final + (k + 1 - step)` stamps
            // past the skipped slots. (The frame pop already declined
            // non-unit-step claims — this is the seal's own guard.)
            if step != 1 {
                continue;
            }
            // D3 Q4 conjunct 1, belt on the seal: the claim's first key
            // must land on physical zero, or the extent stamps past the
            // unwritten prefix below it. The fact is the claim's own
            // ConstEnv entry (exact or absent — Claim::entry), so
            // the belt is not relying on the mint's gate: it IS the
            // same exactness, read from the claim.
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
            // Card 48: keyed by the claim's binding key — the
            // lowerer resolves the sealed table through it.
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

// Card 48: the walk's recorded resolutions, borrowed for one scan.
// refs: expression identifier → the BindingKey it resolved to at the
// reference; binds: (stmt id, decl/assign target) → the binding the
// shape landed on. Recorded by infer_expr's identifier arm and the
// walk's two target arms — one resolution authority, the walk's live
// scope stack.
struct KeyMaps<'a> {
    refs: &'a BTreeMap<NodeId, BindingKey>,
    binds: &'a BTreeMap<(NodeId, String), BindingKey>,
}

impl LaneSink<'_> {
    // The recorded key of an expression-position identifier; None for
    // non-identifiers and for references the walk never recorded (a
    // desync the corpus must never show — the fallback faces decide).
    fn ref_key(&self, e: &Expr) -> Option<BindingKey> {
        if let Expr::Identifier { id, .. } = e {
            self.keys.refs.get(id).cloned()
        } else {
            None
        }
    }

    // The recorded key of a decl/assignment target.
    fn target_key(&self, stmt_id: NodeId, name: &str) -> Option<BindingKey> {
        self.keys.binds.get(&(stmt_id, name.to_string())).cloned()
    }

    // Which claim (its name) this base expression belongs to in this
    // frame. Keyed where the record exists; the name radius where it
    // does not (the pre-48 comparison). None means "keyed, and this
    // binding claims nothing" — a shadow or a stranger never answers
    // for the plan's base.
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

    // Which claim a decl/assignment TARGET rebinds — the BaseRebound
    // face. A recorded decl mints a NEW key, never one of the plan's,
    // so a scoped shadow decl claims nothing (the precision the name
    // radius never had); the name fallback keeps the unrecorded face
    // at today's behavior.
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

    // Is this identifier expression a reference to the frame's guard
    // BINDING?
    fn is_guard_ref(&self, e: &Expr, frame: &LaneFrame) -> bool {
        match self.ref_key(e) {
            Some(k) => k == frame.guard_key,
            None => matches!(e, Expr::Identifier { name, .. }
                if name.as_str() == frame.guard_key.name.as_ref()),
        }
    }

    // Is this decl/assignment target the frame's guard BINDING? (A
    // recorded decl never is — decls mint new keys; only the
    // assignment face and the unrecorded fallback can match.)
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

    // D3 Q4 conjunct 2: the loop's step verdict is not unit — the
    // claim's fast stores decline (the in-arm maintenance and the
    // seal's extent would advance `len` past the slots the skipped
    // iterations left unwritten), but the claim is COHERENT: its key
    // shape survives, so `offset_k` stays and the reserve envelope
    // keeps today's arithmetic. Unlike `poison` this is not a
    // collapse — the stores ride the checked lane, where the park
    // rule keeps them exact.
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
            // Card 46: the Q4 step decline is a Declined state, not a
            // poison — a poisoned claim never downgrades to Declined.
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

    // Card 48: the late-assignment face matches by KEY where both
    // sides carry one — the assignment target's recorded binding vs
    // the completed loop's guard binding. A shadow's assignment (its
    // own key) no longer poisons a completed loop whose guard merely
    // bears the same name; the name radius stays for an unrecorded
    // target (the pre-48 comparison, never looser).
    fn note_late_assignment(&mut self, name: &str, key: Option<&BindingKey>) {
        let victims: Vec<NodeId> = self
            .completed
            .iter()
            .filter(|(guard, gkey, loop_id, enclosing)| {
                let hit = match key {
                    // Card 48: a completed loop always carries its
                    // guard's key (the plan minted it); only an
                    // unrecorded TARGET falls back to the name.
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
                    // Card 45: the dynamic-key ctor writes into the
                    // table its own site names — never into whatever
                    // other table a same-named binding holds elsewhere.
                    sink.other_writes.insert(subject_of(sink, expr, name));
                }
            }
            // Card 29: a binding declared inside the loop body under a
            // claimed base's name replaces what the exit block would
            // resolve — the seal reads the base's register at the
            // loop's exit, so the claim loses its seal. Card 48: the
            // faces are KEYED — a recorded decl mints a NEW binding (a
            // fresh key), so a scoped shadow of a claimed base's name
            // claims nothing: its stores resolve to their own key and
            // route nowhere, and the seal reads the claim's own
            // binding by key at the exit. The name radius stays for a
            // target the recorded maps cannot key (the pre-48
            // comparison, never looser).
            for (idx, name) in names.iter().enumerate() {
                for frame in frames.iter() {
                    if let Some(claim) = sink.claimed_target(stmt.id(), name, frame) {
                        // Card 46: ONE event, ONE reason — BaseRebound
                        // (both proofs forbid it; the exit seal would
                        // stamp the replacement's table).
                        sink.kills
                            .entry((frame.loop_id, claim))
                            .or_default()
                            .insert(Kill::BaseRebound);
                    }
                    if sink.is_guard_target(stmt.id(), name, frame) {
                        // The guard's own binding shadowed mid-loop:
                        // the uniform-increment story is over
                        // (StepBroken, loop-scoped). A recorded decl
                        // never matches — decls mint new keys — so
                        // this face lives only in the unrecorded
                        // fallback now.
                        sink.loop_kills
                            .entry(frame.loop_id)
                            .or_default()
                            .insert(Kill::StepBroken);
                    }
                }
                let init = match exprs.get(idx) {
                    Some(Expr::Integer { value, .. }) => Some(env.fresh_epoch(*value)),
                    // A pure variable copy copies the VALUE — and the
                    // provenance: the copy's EntryConst is the source's
                    // whole (value + epoch), so the re-entry law judges
                    // the copy by the decl that established its source.
                    // The source's later movements are its own — the
                    // copy already happened. `local i = j` keeps the
                    // entry fact exact where the copy spelling would
                    // otherwise force the fill to the checked lane, and
                    // `local k = j` under a moving j loses it (Card 43).
                    Some(Expr::Identifier { name: src, .. }) => env.get(src),
                    _ => None,
                };
                // Card 45: the site identity rides the same initializer
                // rules — a table or ffi.new initializer names its
                // site, a copy carries the source's sites, anything
                // else is unresolvable.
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
                env.declare(name, init, init_sites);
                for frame in frames.iter_mut() {
                    // Card 48: the guard-shadow face is keyed (and
                    // lives only in the unrecorded fallback — a
                    // recorded decl never mints the guard's key). The
                    // `shadowed` name-set is gone: the key routing
                    // subsumes it.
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
            // Card 45: the rebinding re-resolves the site identity —
            // `t = {}` moves the name onto the new table's site, so a
            // later store through the name keys the new site (and the
            // old site stops answering for it).
            let expr_sites = match expr {
                e @ (Expr::TableCtor { .. } | Expr::Call { .. }) => {
                    sink.sites.get(&e.id()).map(|&s| BTreeSet::from([s]))
                }
                Expr::Identifier { name: src, .. } => env.sites(src),
                _ => None,
            };
            env.assign(name, expr_sites);
            // Card 29: the guard's own increment carries the seal's
            // step — it must be the canonical `guard = guard + const`
            // form, at the body's top level, exactly once per loop
            // body. Anything else (a foreign assignment, a conditional
            // one, a second increment) breaks the extent formula. A
            // reassignment of a claimed base's name moves the table
            // the exit block would seal.
            for frame in frames.iter_mut() {
                // Card 48: keyed — an assignment targets the LIVE
                // binding, so its recorded key IS the plan's key when
                // it targets the claimed base; a shadow's assignment
                // claims nothing and the guard's story ignores it. The
                // name radius stays for an unrecorded target.
                if sink.is_guard_target(stmt.id(), name, frame) {
                    frame.guard_assigned = true;
                    let canonical = match expr {
                        Expr::BinaryOp {
                            op: BinOp::Add,
                            left,
                            right,
                            ..
                        } => {
                            // Card 48: the add's left face is the guard
                            // BINDING — the recorded key answers, the
                            // name is the fallback.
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
                    // Card 46: ONE event, ONE reason — BaseRebound (the
                    // reassignment moves the table the exit block would
                    // seal; both proofs forbid it).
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
            // The obj is scanned in full: a flat store's target is a
            // bare Identifier (no kill — Identifiers never kill), and
            // any Index in the obj chain (t[i][j] = …, the row-store
            // spelling) READS its base to reach the row — the kill
            // fires through scan_expr. (The bridge caught this one:
            // nested_fill_minted_rows' `t[i] = {}; t[i][0] = i + 3`
            // died the null-row fatal under a sealed claim, because
            // the loop body's own t[i] read consulted an extent the
            // sealed arm had stopped maintaining.)
            scan_expr(obj, sink, frames, cond);
            scan_expr(key, sink, frames, cond);
            scan_expr(value, sink, frames, cond);
            let is_ctor = matches!(value, Expr::TableCtor { .. });
            let row_kind = is_ctor || sink.row_values.contains(&stmt.id());
            // Card 45: the store's subject is the base binding's site
            // where the scan can name it — the same resolution the
            // env's decl/assign rules stamped.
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
            if is_ctor {
                // Card 48: the nested-base ctor face is keyed; an
                // unrecorded base declines (no reserve — the
                // conservative face).
                if let Some(k) = sink.ref_key(obj) {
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
        }
        Stmt::While {
            condition, body, ..
        } => {
            scan_expr(condition, sink, frames, cond);
            let enclosing: BTreeSet<NodeId> = sink.active_loops.iter().copied().collect();
            let plan_guard = extract_guard(condition)
                .filter(|_| sink.plans.contains_key(&stmt.id()))
                .map(|(g, _)| g.to_string());
            // Card 43, the re-entry law: the tick at which the
            // innermost ENCLOSING loop started (0 at top level). The
            // stack holds every loop's start tick, planned or not.
            let outer_pushed_at = sink.loop_starts.last().copied().unwrap_or(0);
            sink.loop_starts.push(env.tick);
            let mut pushed = false;
            let mut guard_key: Option<BindingKey> = None;
            if let Some(guard) = plan_guard.as_deref()
                && let Some(sets) = sink.plans.get(&stmt.id())
            {
                // Card 48: the plan's guard key names the same binding
                // the condition spells — both come from the walk's one
                // recorded loop-point resolution. A mismatch is a
                // structural desync, not a program error.
                assert!(
                    guard == sets.guard.name.as_ref(),
                    "the lane's guard '{}' and the plan's guard key '{}' disagree — the \
                     recorded loop and the plan desynced on the guard's binding identity",
                    guard,
                    sets.guard.name
                );
                guard_key = Some(sets.guard.clone());
                // The entry fact is exact on EVERY entry or it is None.
                // The guard's ConstEnv constant counts only if the
                // literal decl that established it — its epoch; a copy
                // carries its source's epoch — was scanned after the
                // innermost enclosing loop started: scan order is
                // execution order, so such a decl sits inside every
                // enclosing loop, before this statement, and
                // re-executes before this loop on every enclosing
                // iteration. Anything established earlier was scanned
                // before the innermost enclosing loop began and holds
                // for the FIRST entry only — the P1/P2 class wrote with
                // it (the arm at data - 8*|k|; the unwritten cell read
                // as present-0). The value survives; the re-entry law
                // is what drops the fact.
                let entry_const = env
                    .get(guard)
                    .filter(|c| c.epoch > outer_pushed_at)
                    .map(|c| c.value);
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
                sink.steps.insert(frame.loop_id, step);
                // D3 Q4 conjunct 2: a claim whose loop does not advance
                // by unit steps cannot mint fast stores — the in-arm
                // maintenance and the exit seal both advance `len` past
                // the slots the skipped iterations left unwritten (the
                // seal's extent arithmetic `guard_final + (k + 1 -
                // step)` is general, so a sealed stride claim stamped
                // the hole itself). Every claim of this loop declines;
                // its stores ride the checked lane, where the park
                // rule keeps them exact — and the claim's key shape
                // survives for the reserve envelope (`decline_step`
                // keeps `offset_k`).
                if step != Some(1) {
                    sink.decline_step(frame.loop_id);
                    // Card 46: the step story is dead — StepBroken,
                    // loop-scoped, inherited by every claim of the
                    // loop.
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
            // `*env = saved_env` restores the epochs along with
            // everything else (Card 43: the block shadow log saves and
            // restores whole EntryConsts). The merge compares VALUES
            // to decide invalidation — a branch-local shadow carrying
            // the same value with a fresher epoch never touched the
            // outer binding, so the outer fact stands.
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
                // Card 45: the site identity merges like the constant —
                // a branch disagreement unresolves (the binding may
                // hold either table; neither site speaks for it alone),
                // agreement keeps it.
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
            if let Some(frame) = frames.last() {
                // Card 46: Break is loop-scoped — every claim of the
                // loop inherits it at the finalization's union.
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
    // Card 45: the base binding's site subjects, resolved by the
    // caller out of the env (None = unresolvable — the name radius).
    base_subjects: &Option<Vec<WriteSubject>>,
) {
    // The row-store face's subjects: the table the store touched. The
    // minted-store insert (below) and the after-frame insert both use
    // it.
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
            // Card 48: the STENCIL stays the spelling face — a key
            // expression that does not SPELL the guard's name at a
            // guard shape poisons, exactly as pre-48; a
            // shadow-spelled key (the guard's name resolving to a
            // scoped shadow's binding) must NOT poison: the keyed
            // mint stencil below declines that store's mint and the
            // claim stays coherent (the bridge pin
            // guard_shadow_scopes_to_its_block froze the
            // non-poisoning; the len seal is a max, so the
            // shadow-keyed checked store's honest len bump survives
            // it, and the border face dies via other_writes). The
            // claimed-base gate is keyed: a shadow's store writes
            // another table and claims nothing; the name radius stays
            // for an unrecorded reference.
            let Some(claim) = sink.claimed_base(obj, frame) else {
                continue;
            };
            if guard_key_shape(key, &frame.guard_key.name, sink.index_base).is_none() {
                sink.poison(frame.loop_id, &claim);
            }
        }
    }
    for frame in frames.iter().rev() {
        if !frame.guard_live() {
            continue;
        }
        if sink.late_assigned.contains(&frame.loop_id) {
            continue;
        }
        // Card 48: the stencil is keyed — the key expression's guard
        // face must reference the guard BINDING (the recorded key); a
        // shadow's `i` in the key expression no longer shapes the
        // store. is_guard_ref falls back per-identifier to the name.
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
        // The claim's entry fact rides the frame's ConstEnv constant —
        // stamped once, since every store of the loop shares the frame
        // and the frame's entry is fixed at the push. A None here (the
        // guard's entry value not statically exact) keeps the whole
        // claim off the fast arm and the seals: the mint's admission
        // below reads the same fact, so the offset ledger and the
        // entry fact never disagree about what the loop can claim.
        if let Some(rec) = sink.claims.get_mut(&(frame.loop_id, base.clone()))
            && rec.entry.is_none()
        {
            rec.entry = frame.entry_const;
        }
        let first = frame.entry_const;
        // The pre-card admission gate stays the offset-recording gate:
        // a store whose first key lands in-range spoke the reserve
        // envelope's key range whenever it minted, and it still does
        // under the Q4 declines below (the envelope speaks the loop's
        // stores, not the fast arm's fate). A store whose first key is
        // out of range never minted and never spoke — `t` at base-1 in
        // len_run_border (first key physical -1) keeps its plain
        // reserve.
        let admitted = matches!(first, Some(c) if c.checked_add(k_phys).is_some_and(|v| v >= 0));
        if !admitted {
            continue;
        }
        // D3 Q4 conjunct 1: the claim's first key must land on
        // physical ZERO for the fast arm, judged on the EXACT entry
        // value — the frame's ConstEnv constant, never a shape-derived
        // bound. The bound the plan once carried was a min over the
        // walker's shape list and not scope-faithful: `local i = 0;
        // i = 5` enters at 5 with the bound reading 0 (the minted
        // arm's unconditional span write made the slots below it
        // readable — the in-span hole, back), and a shadowing decl
        // REPLACED the list wholesale, passing a negative runtime
        // guard past the nonneg gate (the arm writing below the
        // span). A fill whose entry value the scan cannot pin exactly
        // rides the checked lane, where the park rule keeps every
        // answer exact.
        let starts_at_zero = matches!(first, Some(c) if c.checked_add(k_phys) == Some(0));
        // Card 48: the routes are keyed — the store's base must
        // resolve to the plan's binding. The old `shadowed` blocker is
        // subsumed: a shadowed name resolves to its own key and no
        // route answers it. An unrecorded base declines (no record,
        // no mint — the conservative face).
        let Some(base_key) = sink.ref_key(obj) else {
            continue;
        };
        let route_pre_header = frame.pre_header.contains_key(&base_key);
        let route_nested = frame.nested.contains_key(&base_key);
        if !route_pre_header && !route_nested {
            continue;
        }
        // Card 45: the mint-decline replace law reads the table, not
        // the name — a row store on any site the claim's base names
        // declines it, and the name arm keeps the unresolvable radius.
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
            // The key-offset fact records for every store the
            // pre-card code would have minted — mint, Q4 decline, all
            // the same (the collapse retracts; see LaneClaims). The
            // row-kind declines above predate the card and never
            // minted, so they never spoke.
            if let Some(rec) = sink.claims.get_mut(&(frame.loop_id, base.clone())) {
                let maxed = rec.offset_k.is_none_or(|current| k_phys > current);
                if maxed {
                    rec.offset_k = Some(k_phys);
                }
            }
        }
        if route_pre_header {
            // D3 Q4 conjunct 3: a store minted under an if (or any
            // deeper control flow) does not execute every iteration —
            // its fast-mint maintenance would advance `len` past the
            // slots its skipped iterations left unwritten. The store
            // declines to the checked lane (set_core parks its jumps
            // and keeps every answer exact); the seal and border
            // ledgers keep their kills, since the claim's extent
            // story is dead either way.
            if cond != frame.cond_base {
                // Card 46: ONE event, ONE reason — ConditionalStore (a
                // store under control flow breaks the contiguity the
                // border law stands on AND the extent story the len
                // seal replays; both proofs forbid it).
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
                // Card 48: the minted claim carries its base's binding
                // key — the seal and border facts the lowerer reads
                // are keyed by it.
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
            // D3 Q4: the nested route's stores execute under the INNER
            // loop's control flow, whose executedness the lattice
            // cannot see — a skipped outer iteration's inner run would
            // leave the next outer-key store jumping past unwritten
            // slots. The route declines entirely until a card proves
            // the inner executedness; its stores ride the checked
            // lane, where the park rule keeps them exact.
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
            let mut fresh = Vec::new();
            let mut env = ConstEnv::new();
            for p in params {
                env.declare(p, None, None);
            }
            scan_stmts(body, &mut fresh, &mut env, sink, cond);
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
            // Card 33: a read of a claimed base inside the loop
            // consults the written extent the loop's own stores are
            // extending — the exit seal would leave it stale. THE
            // EXACTNESS (the upgrade of Card 29's any-read kill): the
            // stale extent and the running extent agree wherever the
            // read's cell is not yet written, so a read whose key is
            // the claim's own guard shifted at or ahead of the claim's
            // store key never touches a written cell at any execution
            // — both shapes answer absent there and the seal survives
            // the read. After the claim's store (scanned already) the
            // cursor sits one past the store key: the spare needs
            // k_r >= k_s + 1. Before the store (the store still
            // unscanned) the cursor sits at the store key: the spare
            // needs k_r >= k_s, decided by the post-scan resolve
            // against the claim's own key offset. Every other read
            // observes the running extent — the kill stands.
            if get_base_identifier(obj).is_some() {
                for frame in frames.iter() {
                    // Card 48: the read-kill face is keyed — a base
                    // that resolves to another binding claims nothing.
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
            // Card 33: the Field read keeps the unconditional kill —
            // the str lane's key is the ghost's dynamic key, outside
            // the guard-offset algebra the exactness spare speaks;
            // whether the string map's independence from the dense
            // extent earns it a spare is its own card (the str lane's
            // laws are the lead's territory). Card 46: FieldRead is
            // the len seal's reason and the border proof's TOLERATED
            // one (a read observes len, never border).
            if get_base_identifier(obj).is_some() {
                for frame in frames.iter() {
                    // Card 48: keyed — a shadow's field read claims
                    // nothing.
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
                    // Card 48: keyed — a shadow's `#` claims nothing.
                    if let Some(claim) = sink.claimed_base(expr, frame) {
                        // Card 46: ONE event, TWO faces — the `#` read
                        // observes the written extent (ObservableRead,
                        // which the len seal forbids) AND the running
                        // Lua length (LenObserved, which the border
                        // proof forbids: no exit stamp can replay it —
                        // Card 30's law, the Stamp promotion dies with
                        // the proof and the checked lane walks the
                        // running count instead).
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

// Card 45: the write subject of a table-valued initializer — its
// allocation site where the lattice named one, the binding's name
// otherwise.
fn subject_of(sink: &LaneSink<'_>, expr: &Expr, name: &str) -> WriteSubject {
    match sink.sites.get(&expr.id()) {
        Some(&s) => WriteSubject::Site(s),
        None => WriteSubject::Name(name.to_string()),
    }
}
