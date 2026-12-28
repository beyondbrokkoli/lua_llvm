use super::super::BindingKey;
use super::super::constraints::UnknownStore;
use super::type_helpers::type_name;
use super::{CheckCtx, CheckFacts, Checker, ReturnCtx, WalkSnap, WalkState, omni, snap_of};
use crate::ast::{Expr, NodeId, Stmt};
use crate::diag::Diagnostic;
use crate::shape::facts::{FnDef, InstanceId, InstanceInfo};
use crate::shape::ty::Ty;
use std::collections::{BTreeMap, BTreeSet};

impl Checker {
    pub(crate) fn new(ctx: CheckCtx) -> Self {
        let index_base = ctx.index_base;
        Self {
            frames: Vec::new(),
            root_fns: BTreeMap::new(),
            top: BTreeMap::new(),
            cur_decls: BTreeSet::new(),
            snap: WalkSnap {
                binds: BTreeMap::new(),
                scalars: BTreeMap::new(),
                fns: BTreeMap::new(),
                severed: BTreeMap::new(),
                capture_severed: BTreeSet::new(),
            },
            decl_snap: WalkSnap {
                binds: BTreeMap::new(),
                scalars: BTreeMap::new(),
                fns: BTreeMap::new(),
                severed: BTreeMap::new(),
                capture_severed: BTreeSet::new(),
            },
            ctx,
            return_ctxs: vec![ReturnCtx::Boundary],
            inline_stack: Vec::new(),
            expansion_frame_bases: Vec::new(),
            expansion_params: Vec::new(),
            seed_read: false,
            boundary_reads: BTreeSet::new(),
            len_deferrals: Vec::new(),
            closure_elem_deferrals: Vec::new(),
            cur_stmt: None,
            cur_stmt_line: None,
            loop_depth: 0,
            fn_defs: BTreeMap::new(),
            call_fns: BTreeMap::new(),
            divergent_calls: BTreeMap::new(),
            divergent_targets: BTreeSet::new(),
            divergent_home_joins: BTreeMap::new(),
            divergent_flow_tys: BTreeMap::new(),
            original_homes: BTreeMap::new(),
            cond_constructs: Vec::new(),
            env_faces: BTreeMap::new(),
            env_face_depths: BTreeMap::new(),
            env_face_gens: BTreeMap::new(),
            capture_tys: BTreeMap::new(),
            env_route_rebinds: BTreeMap::new(),
            closure_fields: BTreeMap::new(),
            expansion_envs: Vec::new(),
            env_overrides: Vec::new(),
            instance_stack: Vec::new(),
            expansion_break_bases: Vec::new(),
            cond_depth: 0,
            body_checked: BTreeSet::new(),
            compiled_stored_params: BTreeMap::new(),
            call_result_locals: BTreeSet::new(),
            frame_row_borrows: BTreeMap::new(),
            compiled_fn_aliases: BTreeSet::new(),
            scc_faces_applied: BTreeSet::new(),
            checking_compiled: None,
            cycle_call_tys: BTreeMap::new(),
            compiled_env_aliases: BTreeMap::new(),
            cond_floors: Vec::new(),
            fn_base_frames: Vec::new(),
            ffi_verbs: BTreeMap::new(),
            builtin_verbs: BTreeMap::new(),
            ffi_mints: BTreeMap::new(),
            cdef_registry: BTreeMap::new(),
            mint_caps: BTreeMap::new(),
            binds: BTreeMap::new(),
            refs: BTreeMap::new(),
            bind_keys_all: BTreeMap::new(),
            displaced: BTreeMap::new(),
            index_base,
            instance_next: 0,
            instances: BTreeMap::from([(
                InstanceId::ROOT,
                InstanceInfo {
                    call: None,
                    fn_node: None,
                    params: Vec::new(),
                    body: Vec::new(),
                    frame_base: 0,
                    break_base: 0,
                    env_face: None,
                    ret: None,
                    children: BTreeMap::new(),
                    direct_parent: None,
                    creation_envs: BTreeMap::new(),
                    closure_calls: BTreeSet::new(),
                    index_key_lanes: BTreeMap::new(),
                    access_elems: BTreeMap::new(),
                },
            )]),
            local_types: BTreeMap::new(),
            bare_sites: BTreeMap::new(),
            boundary_elem: None,
            site_names: BTreeMap::new(),
            eq_folds: BTreeMap::new(),
            diagnostics: Vec::new(),
            stmt_position_call: false,
        }
    }

    pub(crate) fn snapshot_pre(
        &mut self,
        walk: &WalkState,
        severed: &BTreeMap<String, BTreeSet<usize>>,
        capture_severed: &BTreeSet<String>,
    ) {
        self.snap = snap_of(walk, severed, capture_severed);
    }
    pub(crate) fn snapshot_post(
        &mut self,
        walk: &WalkState,
        severed: &BTreeMap<String, BTreeSet<usize>>,
        capture_severed: &BTreeSet<String>,
    ) {
        self.decl_snap = snap_of(walk, severed, capture_severed);
    }

    pub(super) fn elem_of(&self, lat: &mut UnknownStore, ctor: &Expr) -> Ty {
        let id = self.ctx.sites[&ctor.id()];
        lat.resolve(&self.ctx.elems[id].clone())
    }

    pub(super) fn declare_fn_binding(&mut self, name: &str, ptr: Option<NodeId>) {
        if let Some(frame) = self.frames.last_mut() {
            frame.fns.insert(name.to_string(), ptr);
            frame.born.insert(name.to_string());
            omni::checker_fn_write(
                name,
                omni::FnHome::Frame(self.frames.len() - 1),
                ptr,
                "declare",
            );
        } else {
            self.root_fns.insert(name.to_string(), ptr);
            omni::checker_fn_write(name, omni::FnHome::Root, ptr, "declare");
        }
    }

    pub(super) fn assign_fn_binding(&mut self, name: &str, ptr: Option<NodeId>) {
        if let Some(depth) = self.frames.iter().rposition(|f| f.fns.contains_key(name)) {
            self.frames[depth].fns.insert(name.to_string(), ptr);
            omni::checker_fn_write(name, omni::FnHome::Frame(depth), ptr, "assign");
            return;
        }
        if self.cond_depth == 0
            && let Some(home) = self.root_fns.get_mut(name)
        {
            *home = ptr;
            omni::checker_fn_write(name, omni::FnHome::Root, ptr, "assign → root home");
            return;
        }
        omni::checker_fn_write(
            name,
            omni::FnHome::None,
            ptr,
            "assign — no home depth, dropped",
        );
    }

    pub(super) fn resolve_fn_binding(&self, name: &str) -> Option<Option<NodeId>> {
        let base = self.expansion_frame_bases.last().copied().unwrap_or(0);
        let mut tier = omni::Tier::Frames;
        let mut answer = self.frames[base..]
            .iter()
            .rev()
            .find_map(|f| f.fns.get(name).copied());
        if answer.is_none() {
            tier = omni::Tier::InlineChain;
            answer = self.inline_stack.last().and_then(|cur| {
                self.ctx
                    .fn_def_sites
                    .get(cur)
                    .and_then(|chain| chain.get(name))
                    .copied()
            });
        }
        if answer.is_none() {
            tier = omni::Tier::RootHome;
            answer = self.root_fns.get(name).copied();
        }
        if answer.is_none() {
            tier = omni::Tier::MasterSnap;
            answer = self.snap.fns.get(name).copied();
        }
        if omni::enabled() {
            omni::resolve_fn(name, tier, answer, &self.omni_frames_digest(base));
        }
        answer
    }

    fn omni_frames_digest(&self, base: usize) -> String {
        let mut s = String::new();
        for (i, frame) in self.frames[base..].iter().enumerate() {
            if frame.fns.is_empty() {
                continue;
            }
            s.push_str(if s.is_empty() { "[" } else { " | " });
            s.push_str(&format!("d{}{{", base + i));
            let mut first = true;
            for (n, ptr) in &frame.fns {
                if !first {
                    s.push_str(", ");
                }
                first = false;
                s.push_str(&match ptr {
                    Some(p) => format!("{n}=fn#{}", p.raw()),
                    None => format!("{n}=—"),
                });
            }
            s.push('}');
        }
        if !self.root_fns.is_empty() {
            s.push_str(if s.is_empty() { "[" } else { " | " });
            s.push_str("root{");
            let mut first = true;
            let shown = self.root_fns.len().min(6);
            for (i, (n, ptr)) in self.root_fns.iter().enumerate() {
                if i == shown {
                    s.push_str(&format!("…+{}", self.root_fns.len() - shown));
                    break;
                }
                if !first {
                    s.push_str(", ");
                }
                first = false;
                s.push_str(&match ptr {
                    Some(p) => format!("{n}=fn#{}", p.raw()),
                    None => format!("{n}=—"),
                });
            }
            s.push('}');
        }
        if s.is_empty() {
            "∅ (no rider frame carries a fn face)".to_string()
        } else {
            s + "]"
        }
    }

    pub(super) fn resolves_to_fn(&self, name: &str) -> bool {
        self.resolve_fn_binding(name).flatten().is_some()
    }

    /// Card F6b Stage 2b (the audit hygiene): the DECL binding's fn
    /// home — stamped at LocalDecl AFTER the declaration's own
    /// supersede-clear, so the fresh literal is its binding's first
    /// home and a redeclared slot's stale home died with the clear.
    /// The coordinate convention is the Fix C one (see
    /// `flow_coord_read`); read and decl coordinates coincide at the
    /// post-declare point.
    pub(super) fn stamp_original_home(&mut self, name: &str, home: NodeId) {
        self.original_homes.insert(self.flow_coord_read(name), home);
    }

    pub(super) fn bind_function(
        &mut self,
        lat: &mut UnknownStore,
        name: &str,
        expr: &Expr,
        rebind: bool,
    ) -> Ty {
        // Card F6b Stage 2a: the name's FIRST fn home — the fn-home
        // flow's pre-construct fn (the walk pre-registers an arm's
        // rebind home before the checker's assignment runs, so the
        // current home cannot witness it; the first binding is
        // immutable across the checker's passes). Card F6b Stage 2a
        // polish (Fix C): the home rides the binding's COORDINATE — a
        // shadowed `local f` or a sibling/nested fn's own `f` never
        // shares an entry. Card F6b Stage 2b (the audit hygiene): the
        // ASSIGNMENT binding keeps the first home the pass-stable law
        // recorded; the DECL binding's stamp moved to LocalDecl's
        // post-declare site (`stamp_original_home`) so a fresh
        // declaration's `original_homes` clear cannot wipe the fresh
        // literal's own home.
        if rebind {
            self.original_homes
                .entry(self.flow_coord_read(name))
                .or_insert(expr.id());
        }
        let Expr::Function { params, body, .. } = expr else {
            unreachable!("bind_function on a non-function");
        };
        let ret = Ty::Unknown(lat.ensure_fn_ret(expr.id()));
        self.fn_defs.insert(
            expr.id(),
            FnDef {
                params: params.clone(),
                body: body.to_vec(),
                ret: ret.clone(),
                signature: None,
            },
        );
        self.collect_nested_fn_defs(lat, body);
        let caps = self
            .ctx
            .fn_captures
            .get(&expr.id())
            .cloned()
            .unwrap_or_default();
        if !caps.is_empty() {
            let depths = self
                .ctx
                .fn_capture_depths
                .get(&expr.id())
                .cloned()
                .unwrap_or_default();
            let gens = self
                .ctx
                .fn_capture_gens
                .get(&expr.id())
                .cloned()
                .unwrap_or_default();
            let mut tys = BTreeMap::new();
            for cap in &caps {
                let d = depths.get(cap).copied().unwrap_or(0);
                let g = gens.get(cap).copied().unwrap_or(0);
                let key = BindingKey {
                    depth: d,
                    name: cap.as_str().into(),
                    generation: g,
                };
                if let Some(ty) = self.displaced.get(&key) {
                    tys.insert(cap.clone(), lat.resolve(ty));
                    continue;
                }
                if let Ok(ty) = self.var_type_at_depth(lat, cap, d) {
                    tys.insert(cap.clone(), lat.resolve(&ty));
                }
            }
            self.capture_tys.insert(expr.id(), tys);
        }
        let home_exists = self.frames.iter().any(|f| f.fns.contains_key(name))
            || self.root_fns.contains_key(name);
        if rebind && home_exists && self.cond_depth == 0 {
            self.assign_fn_binding(name, Some(expr.id()));
        } else {
            self.declare_fn_binding(name, Some(expr.id()));
        }
        Ty::Unknown(lat.ensure_fn_value(expr.id()))
    }

    /// Card F6b Stage 2b (the capture wall's bind-time reach): a
    /// capture created INSIDE a compiled body mints its env in the
    /// compiled frame. The sharing hazard the S3 capture walls arm
    /// fires HERE, at the bind, where the marking collector's static
    /// parent map sees every captor — a field-called inner closure
    /// (`s.Step()`) never resolves in the static call graph, so the
    /// expansion-time wall alone would miss the pair and the shape
    /// would compile into the cross-frame box death the wall exists
    /// for. Fn-valued captures stay exempt (the SCC's shared env is
    /// the design). Called right after every `bind_function` (both
    /// call sites are fallible).
    pub(super) fn refuse_shared_compiled_captures(
        &mut self,
        fn_ptr: NodeId,
    ) -> Result<(), Diagnostic> {
        if self.checking_compiled.is_none() {
            return Ok(());
        }
        let caps = self
            .ctx
            .fn_captures
            .get(&fn_ptr)
            .cloned()
            .unwrap_or_default();
        if caps.is_empty() {
            return Ok(());
        }
        let tys = self.capture_tys.get(&fn_ptr).cloned().unwrap_or_default();
        for cap in &caps {
            if let Some(ty) = tys.get(cap)
                && matches!(ty, Ty::Closure(_) | Ty::ClosureSet(_))
            {
                continue;
            }
            let mut sharers = 0;
            for (f, fcaps) in &self.ctx.fn_captures {
                if !fcaps.contains(cap) {
                    continue;
                }
                // Card F6b Stage 2b round 2 (the hardening): the climb
                // walks the WHOLE ancestor chain — an inner-inner
                // closure's env mints in the compiled frame through any
                // compiled ancestor, not just the immediate parent.
                let mut mints_compiled = self.ctx.compiled_fns.contains(f);
                if !mints_compiled {
                    let mut cursor = self.ctx.fn_parents.get(f).copied();
                    while let Some(ancestor) = cursor {
                        if self.ctx.compiled_fns.contains(&ancestor) {
                            mints_compiled = true;
                            break;
                        }
                        cursor = self.ctx.fn_parents.get(&ancestor).copied();
                    }
                }
                if mints_compiled {
                    sharers += 1;
                }
            }
            if sharers >= 2 {
                return Err(Diagnostic::ty(format!(
                    "the capture '{cap}' is shared by {sharers} \
                     compiled fns — each compiled env mints its own \
                     box for the binding, and the box's death law is \
                     per-inline-instance (F7's interprocedural \
                     ownership summaries)"
                )));
            }
        }
        Ok(())
    }

    pub(super) fn collect_nested_fn_defs(&mut self, lat: &mut UnknownStore, body: &[Stmt]) {
        for stmt in body {
            match stmt {
                Stmt::Assignment { expr, .. } => {
                    if let Expr::Function { params, body, .. } = expr {
                        self.register_collected_fn(lat, expr, params, body);
                    }
                }
                Stmt::LocalDecl { exprs, .. } => {
                    for expr in exprs {
                        if let Expr::Function { params, body, .. } = expr {
                            self.register_collected_fn(lat, expr, params, body);
                        }
                    }
                }
                Stmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    self.collect_nested_fn_defs(lat, then_body);
                    self.collect_nested_fn_defs(lat, else_body);
                }
                Stmt::While { body, .. } | Stmt::Do { body, .. } => {
                    self.collect_nested_fn_defs(lat, body);
                }
                Stmt::IndexAssign { .. }
                | Stmt::Print { .. }
                | Stmt::Expr { .. }
                | Stmt::Return { .. }
                | Stmt::Break { .. } => {}
            }
        }
    }

    fn register_collected_fn(
        &mut self,
        lat: &mut UnknownStore,
        expr: &Expr,
        params: &[String],
        body: &[Stmt],
    ) {
        let ptr = expr.id();
        if self.fn_defs.contains_key(&ptr) {
            return;
        }
        let ret = Ty::Unknown(lat.ensure_fn_ret(ptr));
        self.fn_defs.insert(
            ptr,
            FnDef {
                params: params.to_vec(),
                body: body.to_vec(),
                ret,
                signature: None,
            },
        );
        self.collect_nested_fn_defs(lat, body);
    }

    pub(super) fn push_return_ctx(&mut self, expected: Ty) {
        self.return_ctxs.push(ReturnCtx::Internal(expected));
    }

    pub(super) fn mint_instance(&mut self) -> InstanceId {
        InstanceId::mint_next(&mut self.instance_next)
    }

    pub(crate) fn finish(&mut self, lat: &mut UnknownStore) {
        self.finalize_boundary_elem(lat);
        self.replay_closure_elem_deferrals(lat);
        self.resolve_recorded_facts(lat);
        self.replay_len_deferrals(lat);
        // Card F6a (Ruling 5): table-carrying mutual-recursion cycles
        // refuse once every return lattice node has resolved.
        self.refuse_table_cycles(lat);
    }

    pub(crate) fn into_facts(mut self) -> CheckFacts {
        let Self {
            local_types,
            fn_defs,
            call_fns,
            divergent_calls,
            divergent_targets,
            divergent_home_joins,
            body_checked: compiled_body_checked,
            env_faces,
            env_face_depths,
            env_face_gens,
            closure_fields,
            ffi_verbs,
            builtin_verbs,
            ffi_mints,
            instances,
            boundary_elem,
            boundary_reads,
            site_names,
            eq_folds,
            diagnostics,
            ctx,
            ..
        } = self;
        CheckFacts {
            local_types,
            fn_defs,
            call_fns,
            compiled_calls: ctx.compiled_calls,
            divergent_calls,
            divergent_targets,
            divergent_home_joins,
            compiled_body_checked,
            env_faces,
            env_face_depths,
            env_face_gens,
            fn_capture_depths: ctx.fn_capture_depths,
            fn_capture_gens: ctx.fn_capture_gens,
            env_route_rebinds: std::mem::take(&mut self.env_route_rebinds),
            closure_fields,
            ffi_verbs,
            builtin_verbs,
            ffi_mints,
            instances,
            boundary_elem,
            boundary_reads,
            site_names,
            eq_folds,
            diagnostics,
        }
    }

    fn replay_len_deferrals(&mut self, lat: &mut UnknownStore) {
        for (ty, line) in std::mem::take(&mut self.len_deferrals) {
            match lat.resolve(&ty) {
                Ty::Tbl(_) | Ty::Str | Ty::Unknown(_) | Ty::Any => {}
                other => {
                    self.diagnostics.push(
                        Diagnostic::ty(format!(
                            "'#' requires a Table, String, or Any operand, got {}",
                            type_name(&other)
                        ))
                        .with_site(line),
                    );
                }
            }
        }
    }

    fn replay_closure_elem_deferrals(&mut self, lat: &mut UnknownStore) {
        for (elem, line) in std::mem::take(&mut self.closure_elem_deferrals) {
            match lat.resolve(&elem) {
                Ty::Int | Ty::Flt | Ty::Str | Ty::Any | Ty::Unknown(_) | Ty::Pending => {}
                other => {
                    self.diagnostics.push(
                        Diagnostic::ty(format!(
                            "a closure record's non-closure fields are 8-byte \
                             scalars (Int/Flt/Str) — its element type is {}",
                            type_name(&other)
                        ))
                        .with_site(line),
                    );
                }
            }
        }
    }

    fn finalize_boundary_elem(&mut self, lat: &mut UnknownStore) {
        let id = lat.boundary_seed();
        let elem = match lat.resolve(&Ty::Unknown(id)) {
            Ty::Unknown(head) => {
                if !self.seed_read {
                    return;
                }
                lat.bind(head, Ty::Any).ok();
                self.boundary_elem = Some(Ty::Any);
                self.resolve_fn_defs_through_subs(lat);
                return;
            }
            Ty::Tbl(_) => {
                self.diagnostics.push(Diagnostic::ty(
                    "the boundary 'arg' table's cells hold scalars — \
                     a table element cannot be inferred from 'arg[i]' usage",
                ));
                return;
            }
            Ty::Any => {
                self.boundary_elem = Some(Ty::Any);
                self.resolve_fn_defs_through_subs(lat);
                return;
            }
            concrete => concrete,
        };
        self.boundary_elem = Some(elem);
        self.resolve_fn_defs_through_subs(lat);
    }

    fn resolve_fn_defs_through_subs(&mut self, lat: &mut UnknownStore) {
        for def in self.fn_defs.values_mut() {
            def.ret = lat.resolve(&def.ret);
            if let Some(sig) = &mut def.signature {
                for ty in sig.iter_mut() {
                    *ty = lat.resolve(ty);
                }
            }
        }
        for rec in self.instances.values_mut() {
            if let Some(ret) = &mut rec.ret {
                *ret = lat.resolve(ret);
            }
            if let Some(face) = &mut rec.env_face {
                for ty in face.values_mut() {
                    *ty = lat.resolve(ty);
                }
            }
        }
        for face in self.env_faces.values_mut() {
            for ty in face.values_mut() {
                *ty = lat.resolve(ty);
            }
        }
    }

    fn resolve_recorded_facts(&mut self, lat: &mut UnknownStore) {
        for ((stmt, instance, name), id) in std::mem::take(&mut self.bare_sites) {
            let resolved = lat.resolve(&Ty::Unknown(id));
            self.local_types.insert((stmt, instance, name), resolved);
        }
        for rec in self.instances.values_mut() {
            let resolved: Vec<(NodeId, Ty)> = rec
                .access_elems
                .iter()
                .map(|(&k, v)| (k, lat.resolve(v)))
                .collect();
            for (k, v) in resolved {
                rec.access_elems.insert(k, v);
            }
        }
    }
}
