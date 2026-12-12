//! The Absent fact (Card 13c, `--nil=minimal`): per allocation site,
//! statement-order unions — the written const keys, the dynamic-write
//! kill, the escape kill — and the read candidates proven absent against
//! the converged maps after the walk's fixpoint. Everything here is
//! gated on the flag: the recorders run on the DEFAULT surface
//! (--nil=minimal, D1's flip); --nil=zero, the escape hatch, records
//! nothing and sees nothing (it keeps the zero-render law).

use super::facts::NilKey;
use super::{Analyzer, GhostKey};
use crate::ast::{Expr, NodeId};
use crate::shape::core::{is_ghost, is_root};
use crate::shape::helpers::const_key_value;
use crate::shape::ty::Ty;
use crate::surface::NilMode;
use std::collections::BTreeSet;

impl Analyzer {
    pub(super) fn nil_gate(&self) -> bool {
        self.surface.nil_mode() == NilMode::Minimal
    }

    /// The site a nil fact lands on: root and boundary sentinels carry no
    /// allocation, a ghost resolves to the row it displaced (a store
    /// through a displaced row writes the same allocation).
    fn nil_real_site(&self, s: usize) -> Option<usize> {
        if is_root(&s) {
            None
        } else if is_ghost(&s) {
            self.lattice.ghost_site.get(&s).copied()
        } else {
            Some(s)
        }
    }

    fn nil_key(key: &GhostKey) -> NilKey {
        match key {
            GhostKey::Int(slot) => NilKey::Int(*slot),
            GhostKey::Str(name) => NilKey::Str(name.clone()),
        }
    }

    /// A const key lands in its lane's written set.
    pub(super) fn note_nil_write(&mut self, site: usize, key: &NilKey) {
        if !self.nil_gate() {
            return;
        }
        match key {
            NilKey::Int(slot) => {
                self.reads
                    .nil_written_int
                    .entry(site)
                    .or_default()
                    .insert(*slot);
            }
            NilKey::Str(name) => {
                self.reads
                    .nil_written_str
                    .entry(site)
                    .or_default()
                    .insert(name.clone());
            }
        }
    }

    /// A key that does not fold kills its lane's proofs on the site. The
    /// lane follows the key's type; an unknown-typed key could be either
    /// lane, so both die.
    pub(super) fn note_nil_dyn(&mut self, site: usize, kty: &Ty) {
        if !self.nil_gate() {
            return;
        }
        match kty {
            Ty::Str => {
                self.reads.nil_dyn_str.insert(site);
            }
            Ty::Int => {
                self.reads.nil_dyn_int.insert(site);
            }
            _ => {
                self.reads.nil_dyn_str.insert(site);
                self.reads.nil_dyn_int.insert(site);
            }
        }
    }

    /// A store `obj[key] = value`: the key folds to its lane's written
    /// set, or kills the lane. Sites resolve through the alias set.
    pub(super) fn note_nil_store(&mut self, sites: &BTreeSet<usize>, key: &Expr, kty: &Ty) {
        if !self.nil_gate() {
            return;
        }
        let real: Vec<usize> = sites
            .iter()
            .copied()
            .filter_map(|s| self.nil_real_site(s))
            .collect();
        if real.is_empty() {
            return;
        }
        match key {
            Expr::String { value, .. } => {
                for s in real {
                    self.note_nil_write(s, &NilKey::Str(value.clone()));
                }
            }
            _ => match const_key_value(key, self.surface.index_base()) {
                Some(slot) => {
                    for s in real {
                        self.note_nil_write(s, &NilKey::Int(slot));
                    }
                }
                None => {
                    for s in real {
                        self.note_nil_dyn(s, kty);
                    }
                }
            },
        }
    }

    /// A table value reached a call, a closure, another table, or a
    /// return: every proof on its allocation dies.
    pub(super) fn note_nil_escape(&mut self, sites: impl IntoIterator<Item = usize>) {
        if !self.nil_gate() {
            return;
        }
        for s in sites {
            if let Some(site) = self.nil_real_site(s) {
                self.reads.nil_escaped.insert(site);
            }
        }
    }

    /// A const-key read is a candidate: proven absent only if every site
    /// it can read still proves the key absent after convergence. The
    /// sites are stored RAW — root/boundary sentinels and ghosts resolve
    /// at evaluation time (the evaluation below), never here: a
    /// record-time filter_map would silently drop a root site from a
    /// mixed set and prove absence past a boundary assignment, and an
    /// unresolved ghost would be lost if its ghost_site entry lands on a
    /// later fixpoint pass. An empty site set poisons the node — no
    /// resolvable site proves nothing, and the union across passes must
    /// remember that a visit saw nothing.
    pub(super) fn note_nil_read(&mut self, node: NodeId, sites: &BTreeSet<usize>, key: &GhostKey) {
        if !self.nil_gate() {
            return;
        }
        if sites.is_empty() {
            self.reads.nil_read_poisoned.insert(node);
            return;
        }
        let k = Self::nil_key(key);
        let entry = self.reads.nil_read_candidates.entry(node).or_default();
        for s in sites.iter().copied() {
            entry.insert((s, k.clone()));
        }
    }
}

impl Analyzer {
    /// The post-fixpoint evaluation: a candidate read is in nil_reads
    /// when every (site, key) pair still proves absence — not escaped,
    /// no dynamic write in the key's lane, the key unwritten. The
    /// recorders are gated on --nil=minimal (the default surface
    /// records — D1's flip); under --nil=zero the accumulators stay
    /// empty and the evaluation trivially returns nothing, so it needs
    /// no gate of its own. Sites resolve
    /// HERE, against the converged lattice: a root/boundary sentinel or
    /// a ghost without a site fails its pair, and one failing pair kills
    /// the whole read.
    pub(super) fn evaluate_nil_reads(&self) -> BTreeSet<NodeId> {
        let mut out = BTreeSet::new();
        for (node, pairs) in &self.reads.nil_read_candidates {
            if self.reads.nil_read_poisoned.contains(node) {
                continue;
            }
            // no resolvable sites proves nothing — an empty candidate set
            // must never read as "absent everywhere"
            if pairs.is_empty() {
                continue;
            }
            let proven = pairs.iter().all(|(site, key)| {
                let site = if is_root(site) {
                    None
                } else if is_ghost(site) {
                    self.lattice.ghost_site.get(site).copied()
                } else {
                    Some(*site)
                };
                let Some(site) = site else {
                    return false;
                };
                // Card 13d: a row-element site stays walk-typed. The walk
                // minted row ghosts and lineage for reads through it and
                // the lifetime machinery resolves Ptr reprs for those
                // bindings (release keeps, capture housing) — an absent
                // proof would flip the repr under facts that expect a
                // row. Reconciling the two is a later card; until then
                // the row lane proves nothing.
                if matches!(self.lattice.site_elem.get(site), Some(Ty::Tbl(_))) {
                    return false;
                }
                if self.reads.nil_escaped.contains(&site) {
                    return false;
                }
                match key {
                    NilKey::Int(slot) => {
                        !self.reads.nil_dyn_int.contains(&site)
                            && !self
                                .reads
                                .nil_written_int
                                .get(&site)
                                .is_some_and(|w| w.contains(slot))
                    }
                    NilKey::Str(name) => {
                        !self.reads.nil_dyn_str.contains(&site)
                            && !self
                                .reads
                                .nil_written_str
                                .get(&site)
                                .is_some_and(|w| w.contains(name))
                    }
                }
            });
            if proven {
                out.insert(*node);
            }
        }
        out
    }

    /// Tier 3a: the trap set — the numeric-pair consumers' bracket
    /// reads that are NOT proven absent. A proven-absent operand
    /// refuses at the checker (Any arithmetic), so subtracting
    /// nil_reads keeps the universe equal to the consume. No per-site
    /// pairs here: the trap is runtime-arbitrated, so the static
    /// kills (escape, dyn write, row filter) do not apply — a killed
    /// proof is exactly a read the runtime must arbitrate.
    pub(super) fn evaluate_trap_reads(&self, nil_reads: &BTreeSet<NodeId>) -> BTreeSet<NodeId> {
        self.reads
            .trap_read_candidates
            .iter()
            .filter(|n| !nil_reads.contains(n))
            .copied()
            .collect()
    }

    /// Tier 3b-i: the probe set — the nil literal's bracket-read
    /// siblings that are NOT proven absent. A proven-absent operand
    /// folds at the checker (13d extended: absent == nil is true), so
    /// subtracting nil_reads keeps the two rulings from colliding.
    /// What survives is Indeterminate or Present — Present is not a
    /// tracked tier, so neither is a static proof: the runtime
    /// arbitrates. The lowerer mints alm_tbl_has, whose answer is Card
    /// 16's zero-fill predicate read as its complement — one law, two
    /// faces, no second predicate. No per-site pairs here either: the
    /// same runtime-arbitration argument as the trap's (a killed proof
    /// is exactly a read the runtime must arbitrate, and Trap B's
    /// (InstanceId, NodeId) rekey concern does not arise).
    pub(super) fn evaluate_probe_reads(&self, nil_reads: &BTreeSet<NodeId>) -> BTreeSet<NodeId> {
        self.reads
            .probe_read_candidates
            .iter()
            .filter(|n| !nil_reads.contains(n))
            .copied()
            .collect()
    }

    /// Tier 3b: the guarded value's eq-scalar set — the bracket reads
    /// whose == / ~= sibling is a NEVER-NIL scalar-or-table and that are
    /// NOT proven absent. The nil_reads subtraction is the probe's own
    /// mirror: a proven-absent operand folds at the checker (absent ==
    /// scalar is false, 13d), so its entry would collide with the fold
    /// ruling. What survives is Indeterminate or Present — Present is
    /// not a tracked tier, so neither is a static proof: the runtime
    /// arbitrates through the diamond (the presence call answers, the
    /// present path loads and compares). No per-site pairs here either:
    /// the same runtime-arbitration argument as the trap's and probe's
    /// (a killed proof is exactly a read the runtime must arbitrate,
    /// and Trap B's (InstanceId, NodeId) rekey concern does not arise).
    /// The dead-weight residual is the refusal class: a candidate whose
    /// comparison the checker refuses (a cross-scalar sibling) never
    /// reaches the lowerer — the set stays a lowering fact, never a
    /// static proof (Q15).
    pub(super) fn evaluate_guarded_eq_reads(
        &self,
        nil_reads: &BTreeSet<NodeId>,
    ) -> BTreeSet<NodeId> {
        self.reads
            .guarded_eq_read_candidates
            .iter()
            .filter(|n| !nil_reads.contains(n))
            .copied()
            .collect()
    }

    /// Tier 3b: the box-on-exit set — the value consumers' bracket
    /// reads. Two record faces feed one set, because they lower as ONE
    /// thing (the guarded value whose join phi is the dynamic cell):
    /// print's direct bracket args (their own accumulator), and the
    /// store's direct RHS reads whose destination proved Table<Any> at
    /// convergence — the same candidates map the store trap routes
    /// (Q10's amendment made the routing split at evaluation, against
    /// the CONVERGED lattice: homogeneous destinations keep the store
    /// trap, Any destinations hold ALM_ANY_NIL and route HERE — a nil
    /// RHS is expressible alm there — and anything else downgrades to
    /// the plain get, the honest miss). The nil_reads subtraction: a
    /// proven-absent read already types Any and mints load_any_nil at
    /// the Index arm — its entry would double-mint. Present is not a
    /// tracked tier: a present read rides the same diamond, the runtime
    /// answer is the arbiter. No per-site pairs beyond the destination
    /// gate: the same runtime-arbitration argument as the trap's.
    pub(super) fn evaluate_box_exit_reads(&self, nil_reads: &BTreeSet<NodeId>) -> BTreeSet<NodeId> {
        let mut out: BTreeSet<NodeId> = self
            .reads
            .box_read_candidates
            .iter()
            .filter(|n| !nil_reads.contains(n))
            .copied()
            .collect();
        for (node, sites) in &self.reads.trap_store_read_candidates {
            if nil_reads.contains(node) {
                continue;
            }
            let all_any = !sites.is_empty()
                && sites.iter().all(|s| {
                    self.nil_real_site(*s).is_some_and(|site| {
                        matches!(self.lattice.site_elem.get(site), Some(Ty::Any))
                    })
                });
            if all_any {
                out.insert(*node);
            }
        }
        out
    }

    /// Tier 3b: the two-probe eq set — the eq/ne comparisons whose BOTH
    /// operands are bracket reads and that are NOT the 13d fold's own
    /// shape. The nil_reads consult is the fold's boundary, not a
    /// subtraction mirror: an eq whose operands are BOTH proven absent
    /// folds at the checker (nil == nil is true, 13d's own arm —
    /// nil_minimal_absent pins the line), so its entry would collide
    /// with the fold ruling; what survives is the both-Indeterminate
    /// tree (the runtime arbitrates both presences) and the mixed
    /// reduction (exactly one operand proven absent — the absent side
    /// IS the nil value, the answer is the surviving read's presence
    /// alone). No per-site pairs here: the same runtime-arbitration
    /// argument as the trap's and probe's (a killed proof is exactly a
    /// read the runtime must arbitrate, and Trap B's (InstanceId,
    /// NodeId) rekey concern does not arise). The dead-weight residual
    /// is the refusal class: an eq the checker refuses (a cross-scalar
    /// face pair) never reaches the lowerer — the set stays a lowering
    /// fact, never a static proof (Q15).
    pub(super) fn evaluate_two_probe_eqs(&self, nil_reads: &BTreeSet<NodeId>) -> BTreeSet<NodeId> {
        self.reads
            .two_probe_eq_candidates
            .iter()
            .filter(|(_, (l, r))| !(nil_reads.contains(l) && nil_reads.contains(r)))
            .map(|(eq, _)| *eq)
            .collect()
    }

    /// Tier 3b-iv: the store-trap set — the store's direct RHS bracket
    /// reads that are NOT proven absent AND whose destination still
    /// proves a homogeneous elem face at convergence. The nil_reads
    /// subtraction is the same mirror the trap and probe ride: a
    /// proven-absent RHS types Any and the existing store typing rules
    /// refuse it (nil_minimal_refuse_store — a homogeneous Table<T>
    /// cannot store nil), so its entry would be dead weight at best and
    /// a second ruling at worst. The destination gate is Q10's
    /// amendment: Table<Any> destinations hold ALM_ANY_NIL, so a nil
    /// RHS is expressible alm there routing to Card 20's box-on-exit —
    /// never a fatal trap. The sites resolve HERE, against the
    /// converged lattice (the nil_read_candidates discipline): the
    /// record-time face is per-pass and the accumulator unions across
    /// passes, so a destination that widened on a later pass must not
    /// keep a stale candidate alive — the converged site_elem is the
    /// face the runtime will actually allocate. An unresolvable site (a
    /// root/boundary sentinel, an unresolved ghost) proves nothing: the
    /// honest downgrade is the plain get, never a wrong trap.
    pub(super) fn evaluate_trap_store_reads(
        &self,
        nil_reads: &BTreeSet<NodeId>,
    ) -> BTreeSet<NodeId> {
        let mut out = BTreeSet::new();
        for (node, sites) in &self.reads.trap_store_read_candidates {
            if nil_reads.contains(node) {
                continue;
            }
            let homogeneous = sites.iter().all(|s| {
                self.nil_real_site(*s).is_some_and(|site| {
                    matches!(
                        self.lattice.site_elem.get(site),
                        Some(Ty::Int | Ty::Flt | Ty::Bool | Ty::Str | Ty::Tbl(_))
                    )
                })
            });
            if homogeneous {
                out.insert(*node);
            }
        }
        out
    }
}
