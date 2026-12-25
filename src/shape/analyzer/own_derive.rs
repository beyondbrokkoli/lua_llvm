// Card O7c: the builder's verdict derivations, split out of
// own_build.rs as a pure move (zero behavior change): the derived
// keep/displace/refusal lanes and their arbitration against the
// walk-era rows (`derive_displace_keeps`, `derive_exit_edge_frees`,
// `edge_rows_match`, `derive_refusals`, `derive_displace_refusals`,
// `borrows_doomed`, `is_overwritten_root`, `keep_shape`,
// `parent_unowned`), the `assemble` pass that renders `OwnFacts`, and
// the sweep helpers the Step-5.5 reconciliation shares
// (`sweep_roots`, `still_housed_under`). The driver lives in
// `own_build.rs`; the input seam lives in `own_inputs.rs`.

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
                // Card P3e: the keep map keys (borrower, face) — the
                // direct borrowers ride `(key, None)`; an escaped
                // closure's env-face keep rides `(closure, Some(face))`.
                // `kept_borrowers` records the borrowers a direct keep
                // already covers, so the face scans never double-keep
                // (the zero-drift guarantee over the existing faces).
                let mut keeps: BTreeMap<(BindingKey, Option<BindingKey>), KeepVerdict> =
                    BTreeMap::new();
                let mut kept_borrowers: BTreeSet<BindingKey> = BTreeSet::new();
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
                        // --- Card P3e: the escaped closures' env faces
                        // ---
                        //
                        // The same pre-store states, read through the
                        // closure values' capture faces: a face whose
                        // borrower is NOT in the storing scope (and no
                        // direct keep covers it) borrows a row the store
                        // displaces — the escape-direction keep, the
                        // mirror image of the ancestor climb. The face
                        // key is the CREATOR-side binding (the walk's
                        // coordinate the env face entries and the box
                        // registry key on).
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
                // --- the ancestor (caller-chain) live borrowers ---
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
                            kept_borrowers.insert(key.clone());
                            keeps.insert(
                                (key.clone(), None),
                                KeepVerdict {
                                    shape: self.keep_shape(parent, key),
                                    // An ancestor-chain borrower's rows
                                    // ride the caller's slots — the
                                    // orphan upgrade stays a
                                    // this-instance, this-store verdict.
                                    orphaned: false,
                                    displaced_allocs: BTreeSet::new(),
                                    key: key.clone(),
                                },
                            );
                        }
                        // Card P3e: the ancestor-side escape faces —
                        // the same scan one frame up: a CALLER's
                        // closure borrows the row the callee's store
                        // displaces (the cross-frame shared row). The
                        // doomed set here is already the climb's
                        // call-slot expansion, so a face over a row
                        // hanging under the displaced subtree keeps.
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
                // Card P3g: the capture must belong to THIS instance's
                // declaring fn — a sibling function's capture of the
                // same (name, depth, gen) never boxes another fn's
                // local.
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

    /// O7 (Card N1): the Step-4 retraction predicate on the CFG — the
    /// owner's row was displaced (or doomed) on EVERY control path
    /// that reaches the re-read at `d_stmt`. The all-paths check is
    /// edge reachability over interned points, never program order:
    /// no source-line comparison, no `NodeId`/`PointId` ordering
    /// anywhere. The barrier set per instance: its own store events
    /// naming the row, plus the call sites whose EVERY direct child
    /// displaces before its exit (crossing the call's `Before` point
    /// means all expansions displaced — the caller-side summary). The
    /// climb follows the direct parent chain to ROOT: an instance
    /// that does not displace before the re-read consults its
    /// caller's path to the call site that reached it. The retraction
    /// needs EVERY instance whose reachable code re-reads at `d_stmt`
    /// covered — one uncovered expansion keeps the refusal (the
    /// unsafe first call in a call-store-call shape).
    fn owner_alloc_must_be_displaced_before(
        &self,
        outcomes: &BTreeMap<InstanceId, SolveOutput>,
        owner_alloc: AllocId,
        d_stmt: NodeId,
    ) -> bool {
        // The per-instance direct call children: keyed (parent, call
        // statement), the expansions one call site mints.
        let mut direct_kids: BTreeMap<(InstanceId, NodeId), Vec<InstanceId>> = BTreeMap::new();
        for (inst, (parent, call_id)) in self.direct_parent_of.iter() {
            direct_kids
                .entry((*parent, *call_id))
                .or_default()
                .push(*inst);
        }
        // The instance's barrier set — all points live in `inst`'s
        // own arena: the stores' statements and the call statements
        // are `inst`'s body. A barrier point blocks the search: every
        // path past it carries the displacement.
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
        // The instances that displace the row before their EXIT, to
        // fixed point: a conditional store blocks its own instance
        // until a callee barrier covers the bypassed paths. Monotone
        // and finite — instances only join, never leave.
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
        // Every instance whose reachable code re-reads at `d_stmt` —
        // the retraction needs ALL of them covered.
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

    /// Assembles the transport facts from the converged outcomes.
    pub(super) fn assemble(&self) -> OwnFacts {
        let mut facts = OwnFacts::empty();
        let lines = super::own_facts::line_index(self.inputs.ast);
        // Card P3g: the captured keys scoped by DECLARING owner — the
        // old flat union let a sibling function's capture contaminate
        // another fn's same-name binding (the Helium face).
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
        // displacement evidence cannot retract them. The retract
        // (Card N1): the owner's row maps through the ghost→site
        // bridge AND was displaced (or doomed) on EVERY control path
        // that reaches the re-read — the all-paths CFG barrier check
        // over the recorded store events and the all-displacing call
        // sites, climbed to ROOT through the direct parent chain. No
        // source-line program order anywhere: the comparison is edge
        // reachability over interned points. The upheld faces render
        // the walk-era wording byte-identically (the guard face: no
        // store, no mapping — no evidence, the law stands).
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

/// Card N1: the all-paths barrier check — does EVERY path from
/// `cfg.entry()` to `target` cross a barrier point strictly before
/// arriving? A plain worklist from the entry: the target itself ends
/// the search (an uncovered arrival → false — some path reached the
/// point bare); a barrier point is never expanded (every path past it
/// carries the displacement). Reachability over interned points only
/// — no program-order comparison anywhere. A `target` outside the
/// reachable order (`rpo()`) refuses conservatively: no evidence, the
/// law stands.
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

/// The O2.5 still-housed predicate (A1/A2's exact form): the
/// borrower's exit state borrows through live undisplaced slots and
/// parameters only — every named slot is a live edge holding the
/// binding's rows, whose housing hangs in a swept tree reachable
/// from `roots`; `Param` sources pass only for the reconcile's
/// O_all roots (the row is the caller's — the teardown must stay
/// suppressed), never for the BoxedOwner-only discharge roots; an
/// upvalue source never prunes here (the upvalue clause discharges
/// directly).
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
        }
    }
    true
}
