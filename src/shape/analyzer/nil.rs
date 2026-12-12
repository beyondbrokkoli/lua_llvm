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
    pub(super) fn evaluate_nil_reads(&self) -> BTreeSet<NodeId> {
        let mut out = BTreeSet::new();
        for (node, pairs) in &self.reads.nil_read_candidates {
            if self.reads.nil_read_poisoned.contains(node) {
                continue;
            }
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

    pub(super) fn evaluate_trap_reads(&self, nil_reads: &BTreeSet<NodeId>) -> BTreeSet<NodeId> {
        self.reads
            .trap_read_candidates
            .iter()
            .filter(|n| !nil_reads.contains(n))
            .copied()
            .collect()
    }

    pub(super) fn evaluate_probe_reads(&self, nil_reads: &BTreeSet<NodeId>) -> BTreeSet<NodeId> {
        self.reads
            .probe_read_candidates
            .iter()
            .filter(|n| !nil_reads.contains(n))
            .copied()
            .collect()
    }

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

    pub(super) fn evaluate_two_probe_eqs(&self, nil_reads: &BTreeSet<NodeId>) -> BTreeSet<NodeId> {
        self.reads
            .two_probe_eq_candidates
            .iter()
            .filter(|(_, (l, r))| !(nil_reads.contains(l) && nil_reads.contains(r)))
            .map(|(eq, _)| *eq)
            .collect()
    }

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
