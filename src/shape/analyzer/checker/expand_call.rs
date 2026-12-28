use super::super::BindingKey;
use super::super::constraints::UnknownStore;
use super::type_helpers::{body_has_valued_return, type_name};
use super::{Checker, ReturnCtx};
use crate::ast::{Expr, NodeId};
use crate::diag::Diagnostic;
use crate::shape::facts::{InstanceId, InstanceInfo};
use crate::shape::ty::Ty;
use std::collections::{BTreeMap, BTreeSet};

impl Checker {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn expand_call(
        &mut self,
        lat: &mut UnknownStore,
        expr: &Expr,
        callee: &Expr,
        name: &str,
        fn_ptr: NodeId,
        call_through: bool,
        args: &[Expr],
    ) -> Result<Ty, Diagnostic> {
        // Card F6a Stage 2: the compiled-call route dispatches first —
        // the zero-instance path carries its own recursion contract
        // (the once-guard body check), and every inline path keeps the
        // W5 wall verbatim.
        // Card F6b Stage 2b (the R3 lift): a call-through-closure site
        // whose value resolves to a union-marked CAPTURE-FREE fn
        // dispatches compiled too — the R3 returned closures ride the
        // mono dispatch (the once-guard body check, the fixed
        // signature, the fn-word value) instead of re-expanding the
        // body at the call site. The site's mark rides the facts so
        // the lowerer's route agrees.
        let is_compiled_call = self.ctx.compiled_calls.contains(&expr.id())
            || (call_through
                && (self.ctx.compiled_fns.contains(&fn_ptr)
                    || self.divergent_targets.contains(&fn_ptr))
                && self.env_faces.get(&fn_ptr).is_none_or(|f| f.is_empty()));
        if self.inline_stack.contains(&fn_ptr) && !is_compiled_call {
            return Err(Diagnostic::ty(format!(
                "'{name}' is recursive — inline closures expand at \
                 their call sites, so a call chain may not reach back into itself"
            )));
        }
        if is_compiled_call {
            self.ctx.compiled_calls.insert(expr.id());
            return self.expand_compiled_call(lat, expr, name, fn_ptr, args);
        }
        // Card F4 (W4): the call-through-capture resolution's escape —
        // a capture that no longer resolves in the frames (its
        // declaring block-local died with its scope) is carried by the
        // escaped closure's ENV when the env face covers it: the route
        // mounts the face instead of refusing (the p2d_6 do-local
        // capture escape). A capture outside any env face keeps the
        // verbatim refusal.
        let mut env_route = call_through;
        if !call_through
            && let Some(caps) = self.ctx.fn_captures.get(&fn_ptr)
            && !caps.is_empty()
        {
            let depths = self.ctx.fn_capture_depths.get(&fn_ptr);
            for cap in caps {
                if depths.is_some_and(|m| m.get(cap) == Some(&0)) {
                    continue;
                }
                if self.frames_resolve(cap).is_none()
                    && self.active_env_override(cap).is_none()
                    && self.active_env_face(cap).is_none()
                {
                    if self
                        .env_faces
                        .get(&fn_ptr)
                        .is_some_and(|f| f.contains_key(cap))
                    {
                        env_route = true;
                        continue;
                    }
                    return Err(Diagnostic::ty(format!(
                        "'{name}' is a closure — call it through its value"
                    )));
                }
            }
        }
        let def = self.fn_defs.get(&fn_ptr).cloned().expect(
            "'{name}' holds no function body — fn_defs feeds every \
             resolver; the checker records every accepted fn's literal",
        );
        if args.len() != def.params.len() {
            return Err(Diagnostic::ty(format!(
                "'{name}' takes {} argument(s), got {}",
                def.params.len(),
                args.len()
            )));
        }
        let mut arg_tys = Vec::with_capacity(args.len());
        let stmt_position = std::mem::take(&mut self.stmt_position_call);
        for a in args {
            arg_tys.push(self.check_expr(lat, a)?);
        }

        match &def.signature {
            None => {
                if let Some(d) = self.fn_defs.get_mut(&fn_ptr) {
                    d.signature = Some(arg_tys.clone());
                }
            }
            Some(fixed) => enforce_monomorphic(lat, name, fixed, &arg_tys)?,
        }

        let body = def.body();

        if !stmt_position && !body_has_valued_return(body) {
            return Err(Diagnostic::ty(format!(
                "'{name}' is an expansion with no return — \
                 it produces no value"
            )));
        }

        let call_ptr = expr.id();

        let env_face = if env_route {
            match self.env_faces.get(&fn_ptr) {
                Some(face) => face
                    .iter()
                    .map(|(n, t)| (n.clone(), lat.resolve(t)))
                    .collect(),
                None => {
                    panic!(
                        "'{name}' dispatches with no recorded env — program \
                         order guarantees the creation precedes the \
                         dispatch (env_faces is stamped at creation)",
                    );
                }
            }
        } else {
            BTreeMap::new()
        };

        self.inline_stack.push(fn_ptr);
        self.expansion_frame_bases.push(self.frames.len());
        self.expansion_params.push(def.params.clone());
        let instance = self.mint_instance();
        let break_base = self.expansion_break_bases.last().copied().unwrap_or(0) + self.loop_depth;
        self.expansion_break_bases.push(break_base);
        // P3d: the direct caller is whoever sits on the expansion stack
        // right now (before the push below) — the frame whose body
        // holds this call site and whose pre-call states the ancestor
        // climbs must read first. The P2e `children` filing keeps its
        // outermost anchor (`.first()` after the pop); this edge is the
        // parallel direct chain the climbs consume.
        let direct_caller = self
            .instance_stack
            .last()
            .copied()
            .unwrap_or(InstanceId::ROOT);
        self.instances.insert(
            instance,
            InstanceInfo {
                call: Some(call_ptr),
                fn_node: Some(fn_ptr),
                params: def.params.clone(),
                body: body.to_vec(),
                frame_base: self.frames.len(),
                break_base,
                env_face: if env_route {
                    Some(env_face.clone())
                } else {
                    None
                },
                ret: None,
                children: BTreeMap::new(),
                direct_parent: Some((direct_caller, call_ptr)),
                creation_envs: BTreeMap::new(),
                closure_calls: BTreeSet::new(),
                index_key_lanes: BTreeMap::new(),
                access_elems: BTreeMap::new(),
            },
        );
        self.instance_stack.push(instance);
        self.expansion_envs
            .push(if env_route { Some(env_face) } else { None });
        self.env_overrides.push(BTreeMap::new());
        self.begin_scope();
        let param_depth = self.ctx.fn_body_depths.get(&fn_ptr).copied().unwrap_or(0);
        for (p, aty) in def.params.iter().zip(arg_tys) {
            let pty = lat.fresh();
            let key = BindingKey {
                depth: param_depth,
                name: p.as_str().into(),
                generation: 0,
            };
            self.declare_var(lat, p.clone(), pty.clone(), Some(key))?;
            lat.unify(&pty, &aty)?;
        }
        // Card F4 (W4): a mounted route declares its captures from the
        // env face (the plain name-route's live-frame declarations
        // below cannot resolve a dead block-local).
        if !env_route && let Some(depths) = self.ctx.fn_capture_depths.get(&fn_ptr).cloned() {
            for (n, &d) in &depths {
                if def.params.contains(n) {
                    continue;
                }
                let ty = match self
                    .capture_tys
                    .get(&fn_ptr)
                    .and_then(|m| m.get(n))
                    .or_else(|| self.env_faces.get(&fn_ptr).and_then(|f| f.get(n)))
                {
                    Some(ty) => ty.clone(),
                    None => match self.var_type_at_depth(lat, n, d) {
                        Ok(ty) => ty,
                        Err(_) => continue,
                    },
                };
                let frame = self.frames.last_mut().expect(
                    "begin_scope just pushed the expansion's frame — \
                     the capture declaration cannot outlive it",
                );
                let capture_gen = self
                    .ctx
                    .fn_capture_gens
                    .get(&fn_ptr)
                    .and_then(|m| m.get(n))
                    .copied()
                    .unwrap_or(0);
                frame.keys.insert(
                    n.clone(),
                    BindingKey {
                        depth: d,
                        name: n.as_str().into(),
                        generation: capture_gen,
                    },
                );
                frame.types.insert(n.clone(), ty);
                frame.captures.insert(n.clone());
            }
        }
        self.push_return_ctx(def.ret.clone());
        let saved_loop_depth = std::mem::replace(&mut self.loop_depth, 0);
        // Card F1: the callee's body-check frame base — a cond_floors
        // entry at or above this base is an arm OF THIS CALLEE (its
        // returns refuse), one below belongs to an outer caller (whose
        // arms the callee legitimately outlives).
        self.fn_base_frames.push(self.frames.len());
        self.check_block(lat, body);
        self.fn_base_frames.pop();
        self.loop_depth = saved_loop_depth;
        let ret = match self.return_ctxs.pop() {
            Some(ReturnCtx::Internal(ty)) => lat.resolve(&ty),
            _ => unreachable!("push_return_ctx just pushed an Internal context"),
        };
        self.end_scope();
        self.inline_stack.pop();
        self.expansion_frame_bases.pop();
        self.expansion_params.pop();
        self.instance_stack.pop();
        self.expansion_break_bases.pop();
        self.expansion_envs.pop();
        self.env_overrides.pop();

        self.call_fns.entry(call_ptr).or_default().insert(fn_ptr);
        let owner = self
            .instance_stack
            .first()
            .copied()
            .unwrap_or(InstanceId::ROOT);
        if let Some(owner_rec) = self.instances.get_mut(&owner) {
            owner_rec
                .children
                .entry(call_ptr)
                .or_default()
                .insert(instance);
        }
        if let Some(rec) = self.instances.get_mut(&instance) {
            rec.ret = Some(ret.clone());
        }
        let _ = callee;
        Ok(ret)
    }
}

pub(super) fn enforce_monomorphic(
    lat: &mut UnknownStore,
    name: &str,
    fixed: &[Ty],
    arg_tys: &[Ty],
) -> Result<(), Diagnostic> {
    for (i, (f, a)) in fixed.iter().zip(arg_tys.iter()).enumerate() {
        let both_closures = matches!(lat.resolve(f), Ty::Closure(_) | Ty::ClosureSet(_))
            && matches!(lat.resolve(a), Ty::Closure(_) | Ty::ClosureSet(_));
        if both_closures || lat.unify(f, a).is_ok() {
            continue;
        }
        let want = type_name(&lat.resolve(f));
        let got = type_name(&lat.resolve(a));
        return Err(Diagnostic::ty(format!(
            "argument {} of '{name}' is {got} where \
                     the first call fixed {want} — calls are monomorphic",
            i + 1
        )));
    }
    Ok(())
}
