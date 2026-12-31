use super::super::BindingKey;
use super::super::constraints::UnknownStore;
use super::{BindingCoord, Checker, Frame, WalkSnap, omni};
use crate::ast::NodeId;
use crate::diag::Diagnostic;
use crate::shape::ty::Ty;
use crate::shape::{BOUNDARY_ROOT, MOVED_ROOT, is_ghost, is_root, join_ty};
use std::collections::{BTreeMap, BTreeSet};

impl Checker {
    pub(super) fn begin_scope(&mut self) {
        self.frames.push(Frame {
            types: BTreeMap::new(),
            keys: BTreeMap::new(),
            fns: BTreeMap::new(),
            born: BTreeSet::new(),
            captures: BTreeSet::new(),
        });
    }
    pub(super) fn end_scope(&mut self) {
        if omni::enabled()
            && let Some(dying) = self.frames.last()
        {
            for (name, ptr) in &dying.fns {
                let survived = self.frames[..self.frames.len() - 1]
                    .iter()
                    .any(|f| f.fns.contains_key(name));
                if survived || ptr.is_none() {
                    continue;
                }
                let born_here = dying.born.contains(name);
                let chain_rescue = self
                    .inline_stack
                    .last()
                    .and_then(|cur| self.ctx.fn_def_sites.get(cur))
                    .and_then(|chain| chain.get(name).copied().flatten())
                    .is_some();
                let root_rescue = self.root_fns.contains_key(name);
                let snap_rescue = self.snap.fns.contains_key(name);
                let rescue = chain_rescue || root_rescue || snap_rescue;
                let rescuer = if chain_rescue {
                    "inline-chain"
                } else if root_rescue {
                    "root-home"
                } else {
                    "master-snapshot"
                };
                omni::checker_burial(name, *ptr, born_here, rescue, rescuer);
            }
        }
        self.frames.pop();
        // DEPTH-SPACE INVARIANT (Patch 1 documentation): the codebase
        // runs THREE depth coordinate systems joined by fixed offsets —
        // (1) the walk's scope space (every BindingKey depth; INCLUDES
        // the boundary root scope), (2) the checker's `frames` stack
        // (EXCLUDES it — the boundary root scope has no checker frame),
        // so walk_depth == frame_index + 1, and (3) the lowerer's scope
        // space (adds the isolation base scope plus the fn frame's own
        // root; translated by `base = fn_frames.last().base` in
        // `compiled_keep_verdicts`, with the root-extent identity noted
        // on `compiled_call_keep_verdicts`), plus the FrameBorrowProbe's
        // body-relative space shifted by `fn_body_depths` (`body_offset`).
        // THIS +1: the borrowers' depths live in the walk's scope space,
        // which is one deeper than the frame stack — the scope that just
        // closed sits at frames.len() + 1 in that space, so the retain
        // below prunes exactly that scope and everything deeper. Two
        // shadow predicates deliberately DISAGREE on same-scope
        // semantics and must never be "unified": `borrowers_ok`
        // (impl_stmt.rs) compares the borrower's registered depth
        // against the CURRENT binding's depth (a same-depth re-decl is
        // handled by the retire-or-mark paths instead), while
        // `w1_lift_candidate` (compiled_calls.rs) checks
        // `frames.iter().skip(*depth)` — strictly DEEPER shadows only —
        // and the probe's store wall uses
        // `scopes.iter().skip(d + 1)` for the same deeper-only face.
        let closed = self.frames.len() + 1;
        self.frame_row_borrows.retain(|_, borrowers| {
            borrowers.retain(|(d, _)| *d < closed);
            !borrowers.is_empty()
        });
        // the captured-shadowed marks die with their scope too (F7 P0
        // Bug D): a block-1 mark must not refuse a block-2 store whose
        // same-named borrower is a fresh, uncaptured binding
        self.captured_shadowed_borrows.retain(|(d, _)| *d < closed);
        self.call_result_locals.retain(|(d, _)| *d < closed);
        // Oversight fix 1c: the passthrough exemption dies with its
        // scope too — a closed inner block's tracked passthrough local
        // must not exempt a sibling block's same-named binding from the
        // fail-closed guard
        self.passthrough_locals.retain(|(d, _)| *d < closed);
    }

    pub(super) fn flow_coord_read(&self, name: &str) -> BindingCoord {
        (
            self.checking_compiled.or(self.inline_stack.last().copied()),
            self.frames
                .iter()
                .rposition(|f| f.types.contains_key(name))
                .unwrap_or(usize::MAX),
            name.to_string(),
        )
    }

    pub(super) fn flow_coord_decl(&self, name: &str) -> BindingCoord {
        (
            self.checking_compiled.or(self.inline_stack.last().copied()),
            if self.frames.is_empty() {
                usize::MAX
            } else {
                self.frames.len() - 1
            },
            name.to_string(),
        )
    }

    pub(super) fn declare_var(
        &mut self,
        lat: &UnknownStore,
        name: String,
        ty: Ty,
        key: Option<BindingKey>,
    ) -> Result<(), Diagnostic> {
        let coord = self.flow_coord_decl(&name);
        self.divergent_flow_tys.remove(&coord);
        self.original_homes.remove(&coord);
        if let Some(frame) = self.frames.last_mut() {
            if let Some(victim) = frame.keys.get(&name).cloned()
                && key.is_some()
                && let Some(victim_ty) = frame.types.get(&name)
            {
                self.displaced.entry(victim).or_insert(victim_ty.clone());
            }
            frame.captures.remove(&name);
            if let Some(key) = key {
                frame.keys.insert(name.clone(), key);
            }
            frame.types.insert(name, ty);
            return Ok(());
        }
        self.cur_decls.insert(name.clone());
        let (view, _) = self.view_type(lat, &name, &self.decl_snap);
        if view != Some(ty.clone()) {
            self.top.insert(name, ty);
        }
        Ok(())
    }

    pub(super) fn recorded_key(&self, stmt: NodeId, name: &str) -> Option<BindingKey> {
        self.bind_keys_all.get(&(stmt, name.to_string())).cloned()
    }

    pub(super) fn active_env(&self) -> Option<&BTreeMap<String, Ty>> {
        self.expansion_envs.last()?.as_ref()
    }

    pub(super) fn active_env_override(&self, name: &str) -> Option<Ty> {
        if self.expansion_envs.last()?.is_some() {
            self.env_overrides.last()?.get(name).cloned()
        } else {
            None
        }
    }

    pub(super) fn active_env_face(&self, name: &str) -> Option<Ty> {
        if let Some(face) = self.active_env() {
            face.get(name).cloned()
        } else {
            None
        }
    }

    pub(super) fn call_through_base(&self) -> usize {
        self.expansion_envs
            .iter()
            .rposition(|e| e.is_some())
            .map(|i| self.expansion_frame_bases[i])
            .unwrap_or(0)
    }

    pub(super) fn frames_resolve(&self, name: &str) -> Option<Ty> {
        let base = self.call_through_base();
        self.frames[base..]
            .iter()
            .rev()
            .find_map(|f| f.types.get(name).cloned())
    }

    pub(super) fn name_is_boxed_capture(&self, name: &str) -> bool {
        self.ctx
            .fn_captures
            .values()
            .any(|caps| caps.contains(name))
    }

    pub(super) fn var_type(
        &mut self,
        lat: &mut UnknownStore,
        name: &str,
    ) -> Result<Ty, Diagnostic> {
        if let Some(ty) = self.divergent_flow_tys.get(&self.flow_coord_read(name)) {
            return Ok(ty.clone());
        }
        if let Some(ty) = self.frames_resolve(name) {
            return Ok(lat.resolve(&ty));
        }
        if let Some(ty) = self.active_env_override(name) {
            return Ok(ty);
        }
        if let Some(ty) = self.active_env_face(name) {
            return Ok(ty);
        }
        if let Some(ty) = self.top.get(name) {
            return Ok(lat.resolve(ty));
        }
        let (view, seed_read) = self.view_type(lat, name, &self.snap);
        if seed_read {
            self.seed_read = true;
        }
        view.ok_or_else(|| {
            Diagnostic::scope(format!("reference to undeclared variable '{}'", name))
        })
    }

    pub(super) fn var_type_depth0(
        &mut self,
        lat: &mut UnknownStore,
        name: &str,
    ) -> Result<Ty, Diagnostic> {
        if let Some(ty) = self.top.get(name) {
            return Ok(lat.resolve(ty));
        }
        let (view, seed_read) = self.view_type(lat, name, &self.snap);
        if seed_read {
            self.seed_read = true;
        }
        view.ok_or_else(|| {
            Diagnostic::scope(format!("reference to undeclared variable '{}'", name))
        })
    }

    pub(super) fn var_type_at_depth(
        &mut self,
        lat: &mut UnknownStore,
        name: &str,
        depth: usize,
    ) -> Result<Ty, Diagnostic> {
        if depth == 0 {
            if let Some(ty) = self.frames_resolve(name) {
                return Ok(lat.resolve(&ty));
            }
            return self.var_type_depth0(lat, name);
        }
        if let Some(frame) = self.frames.get(depth - 1)
            && let Some(ty) = frame.types.get(name)
        {
            return Ok(lat.resolve(ty));
        }
        self.var_type(lat, name)
    }

    pub(super) fn var_type_callable(&mut self, lat: &mut UnknownStore, name: &str) -> Option<Ty> {
        if let Some(ty) = self.divergent_flow_tys.get(&self.flow_coord_read(name)) {
            return Some(ty.clone());
        }
        if let Some(ty) = self.frames_resolve(name) {
            return Some(lat.resolve(&ty));
        }
        if let Some(ty) = self.active_env_override(name) {
            return Some(ty);
        }
        if let Some(ty) = self.active_env_face(name) {
            return Some(ty);
        }
        if let Some(ty) = self.top.get(name) {
            return Some(lat.resolve(ty));
        }
        let (view, seed_read) = self.view_type(lat, name, &self.snap);
        if seed_read {
            self.seed_read = true;
        }
        view.map(|t| lat.resolve(&t))
    }

    fn view_type(&self, lat: &UnknownStore, name: &str, snap: &WalkSnap) -> (Option<Ty>, bool) {
        let fn_binding = self
            .frames
            .iter()
            .rev()
            .find_map(|f| f.fns.get(name).copied())
            .or_else(|| snap.fns.get(name).copied());
        if let Some(Some(ptr)) = fn_binding
            && let Some(id) = lat.fn_value_node(ptr)
        {
            return (Some(lat.resolve(&Ty::Unknown(id))), false);
        }
        let Some(bind) = snap.binds.get(name) else {
            return (None, false);
        };
        if name == "arg" && bind.aliases.contains(&BOUNDARY_ROOT) {
            let id = lat.boundary_seed();
            let resolved = lat.resolve(&Ty::Unknown(id));
            let seed_read = matches!(resolved, Ty::Unknown(_));
            return (Some(Ty::Tbl(Box::new(resolved))), seed_read);
        }
        if bind.aliases.contains(&MOVED_ROOT)
            && let Some(sites) = snap.severed.get(name)
            && !sites.is_empty()
        {
            let mut elem = Ty::Pending;
            for &s in sites {
                if !is_root(&s) && !is_ghost(&s) {
                    let site_view = lat.resolve(&self.ctx.elems[s]);
                    elem = join_ty(&elem, &site_view);
                }
            }
            return (Some(Ty::Tbl(Box::new(elem))), false);
        }
        if let Some(&id) = snap.scalars.get(name) {
            return (
                Some(match &bind.ty {
                    Ty::Tbl(_) => Ty::Tbl(Box::new(lat.resolve(&Ty::Unknown(id)))),
                    _ => lat.resolve(&Ty::Unknown(id)),
                }),
                false,
            );
        }
        match &bind.ty {
            Ty::Tbl(live_elem) => {
                let mut elem = Ty::Pending;
                for &s in bind.aliases.iter() {
                    if !is_root(&s) && !is_ghost(&s) {
                        let site_view = lat.resolve(&self.ctx.elems[s]);
                        elem = join_ty(&elem, &site_view);
                    }
                }
                if matches!(elem, Ty::Pending) {
                    elem = live_elem.as_ref().clone();
                }
                (Some(Ty::Tbl(Box::new(elem))), false)
            }
            other => (Some(other.clone()), false),
        }
    }

    pub(super) fn write_back(&mut self, name: &str, ty: Ty) {
        if let Some(frame) = self
            .frames
            .iter_mut()
            .rev()
            .find(|f| f.types.contains_key(name))
        {
            frame.types.insert(name.to_string(), ty);
        } else {
            self.top.insert(name.to_string(), ty);
        }
    }

    pub(super) fn hold_entry(&mut self, name: &str, ty: Ty) {
        if let Some(frame) = self
            .frames
            .iter_mut()
            .rev()
            .find(|f| f.types.contains_key(name))
        {
            frame.types.insert(name.to_string(), ty);
        } else if !self.top.contains_key(name) {
            self.top.insert(name.to_string(), ty);
        }
    }
}
