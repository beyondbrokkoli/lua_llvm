use super::super::BindingKey;
use super::super::constraints::UnknownStore;
use super::Checker;
use super::type_helpers::type_name;
use crate::ast::{Expr, NodeId};
use crate::diag::Diagnostic;
use crate::shape::ty::Ty;
use crate::shape::{is_ghost, is_root};
use std::collections::BTreeMap;

impl Checker {
    pub(super) fn check_condition(
        &mut self,
        lat: &mut UnknownStore,
        condition: &Expr,
        kw: &str,
    ) -> Result<(), Diagnostic> {
        let ty = self.check_expr(lat, condition)?;
        let ty = self.pin_bool(lat, &ty)?;
        if ty != Ty::Bool {
            let note = self.any_provenance_note(lat, &ty, condition);
            return Err(Diagnostic::ty(format!(
                "'{}' condition must be a Boolean, got {}{}",
                kw,
                type_name(&ty),
                note.unwrap_or_default()
            )));
        }
        Ok(())
    }

    pub(super) fn create_closure(
        &mut self,
        lat: &mut UnknownStore,
        expr: &Expr,
        name: &str,
        ptr: NodeId,
    ) -> Result<Ty, Diagnostic> {
        if self.inline_stack.contains(&ptr) {
            return Err(Diagnostic::ty(format!(
                "'{name}' cannot escape its own expansion — \
                 a closure cannot capture itself"
            )));
        }
        // Card F1: the V1 straight-line gate is OPEN — closures may be
        // created inside conditional arms and loop bodies. Their
        // Tier-1 boundary is the escape guards (Stmt::Return,
        // Stmt::Assignment, record literals) reading `cond_floors` /
        // `fn_base_frames`; F4's null-phi env teardown lifts it.
        let caps = self.ctx.fn_captures.get(&ptr).cloned().unwrap_or_default();
        let depths = self.ctx.fn_capture_depths.get(&ptr).cloned();
        let gens = self.ctx.fn_capture_gens.get(&ptr).cloned();
        let mut face: BTreeMap<String, Ty> = BTreeMap::new();
        let mut face_err: Option<Diagnostic> = None;
        for cap in &caps {
            let archived = depths.as_ref().and_then(|m| m.get(cap)).and_then(|&d| {
                let g = gens.as_ref().and_then(|m| m.get(cap)).copied().unwrap_or(0);
                let key = BindingKey {
                    depth: d,
                    name: cap.as_str().into(),
                    generation: g,
                };
                self.displaced.get(&key).map(|ty| (ty.clone(), d))
            });
            let resolved = match archived {
                Some((ty, _)) => Ok(ty),
                None => match depths.as_ref().and_then(|m| m.get(cap)) {
                    Some(&d) => self.var_type_at_depth(lat, cap, d),
                    None => self.var_type(lat, cap),
                },
            };
            match resolved {
                Ok(ty) => {
                    face.insert(cap.clone(), lat.resolve(&ty));
                }
                Err(err) => {
                    face_err = Some(err);
                    break;
                }
            }
        }
        if let Some(err) = face_err {
            return Err(err);
        }
        match self.env_faces.get(&ptr) {
            None => {
                self.env_face_depths.insert(
                    ptr,
                    self.ctx
                        .fn_capture_depths
                        .get(&ptr)
                        .cloned()
                        .unwrap_or_default(),
                );
                self.env_face_gens.insert(
                    ptr,
                    self.ctx
                        .fn_capture_gens
                        .get(&ptr)
                        .cloned()
                        .unwrap_or_default(),
                );
                self.env_faces.insert(ptr, face);
            }
            Some(prev) => {
                for (n, t) in &face {
                    match prev.get(n) {
                        Some(p) => {
                            lat.unify(p, t)?;
                        }
                        None => {
                            panic!(
                                "'{name}' has no capture '{n}' at an earlier \
                                 creation site — captures are fixed body \
                                 text: one body, one face set, and \
                                 env_faces is inserted before any \
                                 Ty::Closure escapes",
                            );
                        }
                    }
                }
            }
        }
        self.shadow_pair().creation_envs.insert(expr.id(), ptr);
        Ok(Ty::Closure(ptr))
    }

    /// Card F4 (W4): the rebind-time face stamp — a fn literal
    /// assigned to an outer name must carry its env face from the
    /// ASSIGNMENT on (the lowerer's eager mint reads it; the calls
    /// through the name mount it), not lazily at a first value use.
    /// Mirrors `create_closure`'s construction: the face resolves the
    /// captured bindings while they are alive, stamps depths/gens,
    /// and unifies against any earlier creation site's face.
    pub(super) fn stamp_rebind_env_face(
        &mut self,
        lat: &mut UnknownStore,
        ptr: NodeId,
    ) -> Result<(), Diagnostic> {
        let caps = self.ctx.fn_captures.get(&ptr).cloned().unwrap_or_default();
        let depths = self.ctx.fn_capture_depths.get(&ptr).cloned();
        let gens = self.ctx.fn_capture_gens.get(&ptr).cloned();
        let mut face: BTreeMap<String, Ty> = BTreeMap::new();
        for cap in &caps {
            let archived = depths.as_ref().and_then(|m| m.get(cap)).and_then(|&d| {
                let g = gens.as_ref().and_then(|m| m.get(cap)).copied().unwrap_or(0);
                let key = BindingKey {
                    depth: d,
                    name: cap.as_str().into(),
                    generation: g,
                };
                self.displaced.get(&key).cloned()
            });
            let resolved = match archived {
                Some(ty) => Ok(ty),
                None => match depths.as_ref().and_then(|m| m.get(cap)) {
                    Some(&d) => self.var_type_at_depth(lat, cap, d),
                    None => self.var_type(lat, cap),
                },
            };
            let ty = resolved?;
            face.insert(cap.clone(), lat.resolve(&ty));
        }
        match self.env_faces.get(&ptr) {
            None => {
                self.env_face_depths.insert(ptr, depths.unwrap_or_default());
                self.env_face_gens.insert(ptr, gens.unwrap_or_default());
                self.env_faces.insert(ptr, face);
            }
            Some(prev) => {
                for (n, t) in &face {
                    match prev.get(n) {
                        Some(p) => {
                            lat.unify(p, t)?;
                        }
                        None => panic!(
                            "capture '{n}' missing from an earlier creation \
                             site's face — captures are fixed body text: one \
                             body, one face set"
                        ),
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn reject_face_extraction(expr: &Expr, ty: &Ty) -> Result<(), Diagnostic> {
        if matches!(expr, Expr::Field { .. }) && matches!(ty, Ty::Closure(_) | Ty::ClosureSet(_)) {
            return Err(Diagnostic::ty(
                "the face rides the field — a closure field cannot be \
                 extracted into a name; call it through the record",
            ));
        }
        Ok(())
    }

    pub(super) fn closure_field_fn(&self, obj: &Expr, field: &str) -> Option<NodeId> {
        let Expr::Identifier { name: n, .. } = obj else {
            return None;
        };
        let bind = self.snap.binds.get(n)?;
        let mut sites: Vec<usize> = bind.aliases.iter().copied().collect();
        if let Some(severed) = self.snap.severed.get(n) {
            sites.extend(severed.iter().copied());
        }
        for s in sites.iter() {
            if !is_root(s)
                && !is_ghost(s)
                && let Some(ptr) = self.closure_fields.get(&(*s, field.to_string()))
            {
                return Some(*ptr);
            }
        }
        None
    }

    pub(super) fn carries_closure(&self, expr: &Expr) -> bool {
        if let Expr::Identifier { name: n, .. } = expr
            && let Some(bind) = self.snap.binds.get(n)
        {
            let mut sites: Vec<usize> = bind.aliases.iter().copied().collect();
            if let Some(severed) = self.snap.severed.get(n) {
                sites.extend(severed.iter().copied());
            }
            return sites.iter().any(|s| {
                !is_root(s) && !is_ghost(s) && self.closure_fields.keys().any(|(site, _)| site == s)
            });
        }
        false
    }
}
