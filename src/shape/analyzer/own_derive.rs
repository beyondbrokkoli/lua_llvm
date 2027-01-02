use super::BindingKey;
use super::own::{AllocId, CellKey, PointId, PointKey, SlotLane};
use super::own_build::Oracle;
use super::own_cfg::OwnCfg;
use super::own_facts::{CellClass, KeepShape, KeepVerdict, OwnFacts};
use super::own_solve::{BorrowSource, CellVal, OwnState, SlotVal, SolveOutput};
use crate::ast::{NodeId, Stmt};
use crate::diag::Diagnostic;
use crate::shape::facts::{DoExitFree, InstanceId, Keep};
use std::collections::{BTreeMap, BTreeSet};

impl<'a, 'u> Oracle<'a, 'u> {
    fn derive_displace_keeps(&self, facts: &mut OwnFacts) {
        let outcomes = self.outcomes.borrow();
        for (id, output) in outcomes.iter() {
            let Some(arena) = self.arenas.get(id) else {
                continue;
            };
            for (stmt, event) in &output.store_events {
                if event.dyn_lane && event.param_routed {
                    continue;
                }
                let mut keeps: BTreeMap<(BindingKey, Option<BindingKey>), KeepVerdict> =
                    BTreeMap::new();
                let mut kept_borrowers: BTreeSet<BindingKey> = BTreeSet::new();
                let mut doomed = event.doomed.clone();
                let mut blind = event.blind_slots.clone();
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
                            if event.rhs_source.as_ref() == Some(key)
                                && val.allocs.iter().all(|a| {
                                    !doomed.contains(a) || event.displaced_allocs.contains(a)
                                })
                            {
                                continue;
                            }
                            let displaced_allocs: BTreeSet<AllocId> = val
                                .allocs
                                .iter()
                                .filter(|a| event.displaced_allocs.contains(a))
                                .copied()
                                .collect();
                            kept_borrowers.insert(key.clone());
                            keeps.insert(
                                (key.clone(), None),
                                KeepVerdict {
                                    shape: self.keep_shape(*id, key),
                                    orphaned: !val.allocs.is_empty()
                                        && val
                                            .allocs
                                            .iter()
                                            .all(|a| event.displaced_allocs.contains(a)),
                                    displaced_allocs,
                                    key: key.clone(),
                                },
                            );
                        }
                        for (closure_key, cval) in states {
                            if !scoped.is_some_and(|set| set.contains(closure_key)) {
                                continue;
                            }
                            for (face_key, face_val) in &cval.closure_faces {
                                if scoped.is_some_and(|set| set.contains(face_key)) {
                                    continue;
                                }
                                if kept_borrowers.contains(face_key) {
                                    continue;
                                }
                                if !self.borrows_doomed(face_val, &doomed, &blind) {
                                    continue;
                                }
                                keeps.insert(
                                    (closure_key.clone(), Some(face_key.clone())),
                                    KeepVerdict {
                                        key: closure_key.clone(),
                                        shape: KeepShape::EnvFace {
                                            face: face_key.clone(),
                                        },
                                        orphaned: false,
                                        displaced_allocs: BTreeSet::new(),
                                    },
                                );
                            }
                        }
                    }
                }
                let mut anc = *id;
                while let Some((parent, call)) = self.direct_parent_of.get(&anc).copied() {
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
                    if let Some(states) = parent_out.point_states.get(&before) {
                        let scoped = self.in_scope.get(&parent).and_then(|m| m.get(&enclosing));
                        for (key, val) in states {
                            if !scoped.is_some_and(|set| set.contains(key)) {
                                continue;
                            }
                            if !self.borrows_doomed(val, &doomed, &blind) {
                                continue;
                            }
                            kept_borrowers.insert(key.clone());
                            keeps.insert(
                                (key.clone(), None),
                                KeepVerdict {
                                    shape: self.keep_shape(parent, key),
                                    orphaned: false,
                                    displaced_allocs: BTreeSet::new(),
                                    key: key.clone(),
                                },
                            );
                        }
                        for (closure_key, cval) in states {
                            if !scoped.is_some_and(|set| set.contains(closure_key)) {
                                continue;
                            }
                            for (face_key, face_val) in &cval.closure_faces {
                                if scoped.is_some_and(|set| set.contains(face_key)) {
                                    continue;
                                }
                                if kept_borrowers.contains(face_key) {
                                    continue;
                                }
                                if !self.borrows_doomed(face_val, &doomed, &blind) {
                                    continue;
                                }
                                keeps.insert(
                                    (closure_key.clone(), Some(face_key.clone())),
                                    KeepVerdict {
                                        key: closure_key.clone(),
                                        shape: KeepShape::EnvFace {
                                            face: face_key.clone(),
                                        },
                                        orphaned: false,
                                        displaced_allocs: BTreeSet::new(),
                                    },
                                );
                            }
                        }
                    }
                    anc = parent;
                }
                if !keeps.is_empty() {
                    let verdicts: Vec<KeepVerdict> = keeps.into_values().collect();
                    facts
                        .displace_keeps
                        .entry(*id)
                        .or_default()
                        .insert(*stmt, verdicts);
                }
            }
        }
    }

    fn derive_exit_edge_frees(&self, facts: &mut OwnFacts) {
        let outcomes = self.outcomes.borrow();
        let mut derived: BTreeMap<NodeId, Vec<DoExitFree>> = BTreeMap::new();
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
                // Card 3f: rows a CALLEE displaced out of this instance's
                // housing are detached here too. A callee store that replaced
                // slot (a, lane) detached that slot's closure in the caller's
                // frame (the auto lane inlines the callee), and a binding of
                // this frame holding one of those rows — the escaped strict
                // descendant — releases it through the detached lane.
                let callee_detached: BTreeSet<AllocId> = self
                    .caller_displaced
                    .borrow()
                    .get(id)
                    .map(|disp| {
                        disp.iter()
                            .filter_map(|k| slots.get(k))
                            .flat_map(|sv| closure_over_slots(&sv.allocs, slots))
                            .collect()
                    })
                    .unwrap_or_default();
                let detached_all: BTreeSet<AllocId> =
                    detached_rows.union(&callee_detached).copied().collect();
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
                    // Card 3f: a moved-out cell is not a live holder — its
                    // allocs are the stale pre-move set. Left in, it covers
                    // (or is covered by) the live borrower that now holds the
                    // row, and the row's release is planned on a register the
                    // move nulled (inert at runtime) or on nothing at all.
                    if key.depth < floor
                        || !scoped.contains(key)
                        || val.allocs.is_empty()
                        || matches!(val.own, OwnState::Moved)
                    {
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
                            .all(|a| detached_all.contains(a) && !reach.contains(a));
                    if all_displaced && !overwrite_keys.contains(*key) {
                        // Card 3f: the detached early-out takes the normal
                        // path's reach rule (below): a strict descendant of
                        // the dying row rides the return value, so the
                        // keeper's detached release must keep it —
                        // `keep_lane` routes the row through the keep-aware
                        // branch, which unions the escaping register. None of
                        // the row's own allocs is in `reach` here (that is
                        // `all_displaced`), so every hit is a descendant.
                        let keep_lane = trees
                            .get(*key)
                            .is_some_and(|t| t.iter().any(|x| reach.contains(x)));
                        for a in &val.allocs {
                            if !detached_all.contains(a) || reach.contains(a) {
                                continue;
                            }
                            if callee_detached.contains(a) {
                                // the derived-only merge keeps a row that has
                                // no legacy twin only when it is named here —
                                // the callee-detached escapee has none
                                derived_only_eligible
                                    .entry(*stmt)
                                    .or_default()
                                    .insert((a.site_index(), key.name.to_string()));
                            }
                            entries.push(DoExitFree {
                                site: a.site_index(),
                                carrier: key.name.to_string(),
                                keeps: Vec::new(),
                                detached: true,
                                keep_lane,
                                key: Some((*key).clone()),
                                by_site: false,
                            });
                        }
                        continue;
                    }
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
                        if detached_all.contains(a) {
                            continue;
                        }
                        let tree = closure_over_slots(&BTreeSet::from([*a]), slots);
                        let keep_lane = tree.iter().any(|t| reach.contains(t));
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
                        while let Some((parent, call)) = self.direct_parent_of.get(&anc).copied() {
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
                        let mut anc = *id;
                        let mut anc_tree = below.clone();
                        while let Some((parent, call)) = self.direct_parent_of.get(&anc).copied() {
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
            let dv_all = derived.get(&stmt).cloned().unwrap_or_default();
            // Card 3e Family C: a carrier with an `ArmSplit` free on
            // this return edge never gets an unconditional derived row —
            // the arm free is the only death contract for that carrier
            // on this edge (both the by_site extras and the plain rows).
            let arm_carriers: BTreeSet<&str> = self
                .inputs
                .arm_exit_edge_frees
                .get(&stmt)
                .map(|arms| arms.iter().map(|e| e.carrier.as_str()).collect())
                .unwrap_or_default();
            let dv_all: Vec<DoExitFree> = dv_all
                .into_iter()
                .filter(|f| !arm_carriers.contains(f.carrier.as_str()))
                .collect();
            let any_derived = !dv_all.is_empty();
            let extras: Vec<DoExitFree> = dv_all.iter().filter(|f| f.by_site).cloned().collect();
            let dv: Vec<DoExitFree> = dv_all.into_iter().filter(|f| !f.by_site).collect();
            if legacy.is_empty() && any_derived {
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
                    continue;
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
                while let Some((parent, call)) = self.direct_parent_of.get(&anc).copied() {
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

    fn keep_shape(&self, inst: InstanceId, key: &BindingKey) -> KeepShape {
        let depth = self
            .inputs
            .instances
            .get(&inst)
            .and_then(|info| info.fn_node)
            .map(|f| self.inputs.fn_body_depths.get(&f).copied().unwrap_or(0))
            .unwrap_or(0);
        let inst_fn = self
            .inputs
            .instances
            .get(&inst)
            .and_then(|info| info.fn_node);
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
                && self
                    .inputs
                    .fn_capture_owners
                    .get(f)
                    .and_then(|o| o.get(key.name.as_ref()))
                    .copied()
                    == Some(inst_fn)
        });
        if boxed {
            KeepShape::Slot
        } else {
            KeepShape::Name(key.name.to_string())
        }
    }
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

    fn owner_alloc_must_be_displaced_before(
        &self,
        outcomes: &BTreeMap<InstanceId, SolveOutput>,
        owner_alloc: AllocId,
        d_stmt: NodeId,
    ) -> bool {
        let mut direct_kids: BTreeMap<(InstanceId, NodeId), Vec<InstanceId>> = BTreeMap::new();
        for (inst, (parent, call_id)) in self.direct_parent_of.iter() {
            direct_kids
                .entry((*parent, *call_id))
                .or_default()
                .push(*inst);
        }
        let barriers_for = |inst: InstanceId, must_on_exit: &BTreeSet<InstanceId>| {
            let mut barriers: BTreeSet<PointId> = BTreeSet::new();
            let Some(arena) = self.arenas.get(&inst) else {
                return barriers;
            };
            if let Some(output) = outcomes.get(&inst) {
                for (ev_stmt, ev) in &output.store_events {
                    if (ev.displaced_allocs.contains(&owner_alloc)
                        || ev.doomed.contains(&owner_alloc))
                        && let Some(pt) = arena.point_id(&PointKey::Before(*ev_stmt))
                    {
                        barriers.insert(pt);
                    }
                }
            }
            for ((parent, call_id), kids) in &direct_kids {
                if *parent != inst
                    || kids.is_empty()
                    || !kids.iter().all(|k| must_on_exit.contains(k))
                {
                    continue;
                }
                let Some(stmt) = self.call_stmt.get(call_id).copied() else {
                    continue;
                };
                if let Some(pt) = arena.point_id(&PointKey::Before(stmt)) {
                    barriers.insert(pt);
                }
            }
            barriers
        };
        let mut must_on_exit: BTreeSet<InstanceId> = BTreeSet::new();
        loop {
            let mut changed = false;
            for (inst, cfg) in self.cfgs.iter() {
                if must_on_exit.contains(inst) {
                    continue;
                }
                let barriers = barriers_for(*inst, &must_on_exit);
                if all_paths_hit_barrier(cfg, cfg.exit(), &barriers) {
                    must_on_exit.insert(*inst);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let mut d_instances: Vec<InstanceId> = Vec::new();
        for (inst, arena) in self.arenas.iter() {
            let Some(pt) = arena.point_id(&PointKey::Before(d_stmt)) else {
                continue;
            };
            let Some(cfg) = self.cfgs.get(inst) else {
                continue;
            };
            if cfg.rpo().contains(&pt) {
                d_instances.push(*inst);
            }
        }
        if d_instances.is_empty() {
            return false;
        }
        d_instances.into_iter().all(|d_inst| {
            let mut cur_inst = d_inst;
            let mut cur_stmt = d_stmt;
            loop {
                let Some(cfg) = self.cfgs.get(&cur_inst) else {
                    return false;
                };
                let Some(arena) = self.arenas.get(&cur_inst) else {
                    return false;
                };
                let Some(target) = arena.point_id(&PointKey::Before(cur_stmt)) else {
                    return false;
                };
                let barriers = barriers_for(cur_inst, &must_on_exit);
                if all_paths_hit_barrier(cfg, target, &barriers) {
                    return true;
                }
                let Some((parent, call_id)) = self.direct_parent_of.get(&cur_inst).copied() else {
                    return false;
                };
                let Some(stmt) = self.call_stmt.get(&call_id).copied() else {
                    return false;
                };
                cur_inst = parent;
                cur_stmt = stmt;
            }
        })
    }

    pub(super) fn assemble(&self) -> OwnFacts {
        let mut facts = OwnFacts::empty();
        let lines = super::own_facts::line_index(self.inputs.ast);
        let mut captured_by_owner: BTreeMap<Option<NodeId>, BTreeSet<BindingKey>> = BTreeMap::new();
        for (capturer, caps) in &self.creation_captures {
            for (name, key) in caps {
                let owner = self
                    .inputs
                    .fn_capture_owners
                    .get(capturer)
                    .and_then(|m| m.get(name))
                    .copied()
                    .flatten();
                captured_by_owner
                    .entry(owner)
                    .or_default()
                    .insert(key.clone());
            }
        }
        let outcomes = self.outcomes.borrow();
        let mut mixed: BTreeMap<InstanceId, BTreeMap<BindingKey, u32>> = BTreeMap::new();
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
        self.derive_displace_keeps(&mut facts);
        self.derive_exit_edge_frees(&mut facts);
        let mut refusals: BTreeSet<(String, usize)> = BTreeSet::new();
        self.derive_refusals(&mut refusals);
        self.derive_displace_refusals(&facts, &lines, &mut refusals);
        let captured_here = |inst_fn: Option<NodeId>, key: &BindingKey| -> bool {
            captured_by_owner
                .get(&inst_fn)
                .is_some_and(|s| s.contains(key))
                || inst_fn.is_some_and(|f| {
                    self.creation_captures
                        .get(&f)
                        .is_some_and(|m| m.values().any(|k| k == key))
                })
        };
        for (id, output) in outcomes.iter() {
            let ownable: BTreeSet<AllocId> = self
                .prep
                .get(id)
                .map(|p| p.local_allocs.clone())
                .unwrap_or_default();
            let inst_fn = self.inputs.instances.get(id).and_then(|info| info.fn_node);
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
                if !captured_here(inst_fn, key) {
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
                                        BorrowSource::SlotPath { alloc, lanes } => {
                                            live_exit_slot_path(
                                                &facts,
                                                id,
                                                *alloc,
                                                lanes,
                                                &box_roots,
                                                facts.exit_allocs.get(id).and_then(|m| m.get(key)),
                                            )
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
            if !output.rebind_suppressions.is_empty() {
                facts
                    .suppressed_rebind_releases
                    .insert(*id, output.rebind_suppressions.clone());
            }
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
        for (_, keys) in mixed {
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
        for d in self.inputs.step4_deferrals {
            let owner_site = self.inputs.ghost_site.get(&d.owner_ghost).copied();
            let retracted = owner_site.is_some_and(|o| {
                let owner_alloc = AllocId::from_site(o);
                self.owner_alloc_must_be_displaced_before(&outcomes, owner_alloc, d.stmt)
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

fn all_paths_hit_barrier(cfg: &OwnCfg, target: PointId, barriers: &BTreeSet<PointId>) -> bool {
    if !cfg.rpo().contains(&target) {
        return false;
    }
    let mut visited: BTreeSet<PointId> = BTreeSet::new();
    let mut work: Vec<PointId> = vec![cfg.entry()];
    visited.insert(cfg.entry());
    while let Some(cur) = work.pop() {
        if cur == target {
            return false;
        }
        if barriers.contains(&cur) {
            continue;
        }
        for succ in cfg.successors(cur) {
            if visited.insert(succ) {
                work.push(succ);
            }
        }
    }
    true
}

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

/// Card 3f: the per-hop generalization of the `Slot` liveness check for a
/// `SlotPath` source — every hop's slot is live at the exit, the cell's
/// rows (when it has any) sit in the final hop, and the root is reachable
/// from the sweep roots. A displaced hop is a dead path, so the answer is
/// `false` exactly as it is for a displaced `Slot`.
fn live_exit_slot_path(
    facts: &OwnFacts,
    inst: &InstanceId,
    alloc: AllocId,
    lanes: &[SlotLane],
    roots: &BTreeSet<AllocId>,
    rows: Option<&BTreeSet<AllocId>>,
) -> bool {
    let Some((first, rest)) = lanes.split_first() else {
        return false;
    };
    let Some(sv) = live_exit_slot(facts, inst, alloc, first) else {
        return false;
    };
    let mut frontier = sv.allocs.clone();
    for lane in rest {
        let mut next = BTreeSet::new();
        for a in &frontier {
            let Some(sv) = live_exit_slot(facts, inst, *a, lane) else {
                return false;
            };
            next.extend(sv.allocs.iter().copied());
        }
        frontier = next;
    }
    if let Some(rows) = rows
        && !rows.iter().all(|a| frontier.contains(a))
    {
        return false;
    }
    reachable_from(facts, inst, roots, alloc)
}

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

pub(super) fn sweep_roots(facts: &OwnFacts, inst: &InstanceId, all: bool) -> BTreeSet<AllocId> {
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

pub(super) fn still_housed_under(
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
            BorrowSource::SlotPath { alloc, lanes } => {
                if !live_exit_slot_path(facts, inst, *alloc, lanes, roots, allocs) {
                    return false;
                }
            }
        }
    }
    true
}
