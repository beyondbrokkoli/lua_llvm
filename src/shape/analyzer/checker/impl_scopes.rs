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
    }

    /// Card F6b Stage 2a polish (Fix C): the binding coordinate a READ
    /// or REBIND of `name` addresses — the innermost frame holding the
    /// name, or the root sentinel when no frame holds it (root-stream
    /// bindings ride `top`). Owned by the fn whose body is being
    /// checked, so sibling and nested bodies' same-name bindings never
    /// share an entry. Never calls `resolve_fn_binding` (the N-law).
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

    /// Card F6b Stage 2a polish (Fix C): the binding coordinate a
    /// DECLARATION addresses — the frame the new binding lands in
    /// (the innermost open frame), or the root sentinel. The read and
    /// decl coordinates coincide for every binding a read can reach:
    /// a fresh declaration lands in the innermost frame and stays the
    /// innermost holder until a deeper frame shadows it (with its own
    /// coordinate).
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
        // Card F6b Stage 2a: a fresh declaration supersedes any
        // divergent flow the name carried. Card F6b Stage 2a polish
        // (Fix C): the clear rides the NEW binding's coordinate — a
        // shadowing declaration never wipes an outer binding's entry,
        // and a reused slot (a sibling body's same-name local) clears
        // the stale entry it replaces. Card F6b Stage 2b (the audit
        // hygiene): the name's FIRST FN HOME is superseded too — a
        // redeclared slot's stale home cannot witness a later rebind.
        // The decl-path stamp runs AFTER this clear (LocalDecl stamps
        // post-declare), so the fresh literal's own home survives.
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

    /// Card F4: the conservative boxing proxy — does ANY accepted fn
    /// capture this name (the walk's capture sets are precomputed)?
    /// A captured carrier rides a box whose slot rewrites per path,
    /// so a join-carried closure rebind onto it has no dominating env
    /// register to fold; the assign face's residual refuses those.
    /// The proxy over-approximates (a capture in a never-executed fn
    /// counts too) — every shape it refuses was already refused at
    /// baseline, so the lift stays drift-free by construction.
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
        // Card F6b Stage 2a: the DIVERGENT FLOW override — the arm/loop
        // rebind lift's join rides this map (it persists across the
        // interleave's per-statement snapshots, which the frame/top
        // writes do not). Card F6b Stage 2a polish (Fix C): the read
        // rides the name's binding coordinate — a shadowed or
        // sibling-fn `f` never answers for another binding.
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
        // Card F6b Stage 2a: the DIVERGENT FLOW override (see var_type;
        // Fix C keys it by the binding coordinate).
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
