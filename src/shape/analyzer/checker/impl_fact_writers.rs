use super::super::BindingKey;
use super::super::constraints::UnknownStore;
use super::Checker;
use super::type_helpers::type_name;
use crate::ast::{Expr, NodeId};
use crate::diag::Diagnostic;
use crate::shape::facts::{FfiVerb, InstanceId, KeyLane};
use crate::shape::helpers::const_key_value;
use crate::shape::ty::Ty;
use std::collections::BTreeMap;

impl Checker {
    pub(super) fn shadow_pair(&mut self) -> &mut crate::shape::facts::InstanceInfo {
        let owner = self
            .instance_stack
            .first()
            .copied()
            .unwrap_or(InstanceId::ROOT);
        self.instances
            .get_mut(&owner)
            .expect("ROOT seeded at construction; every mint records itself")
    }

    pub(super) fn check_index_base(
        &mut self,
        lat: &mut UnknownStore,
        obj: &Expr,
    ) -> Result<(Ty, String), Diagnostic> {
        let ty = self.check_expr(lat, obj)?;
        match ty {
            Ty::Tbl(elem) => {
                let desc = type_name(&Ty::Tbl(elem.clone()));
                self.shadow_pair()
                    .access_elems
                    .insert(obj.id(), (*elem).clone());
                Ok((*elem, desc))
            }
            _ => Err(Diagnostic::ty(format!(
                "cannot index {} — only tables support '[]'",
                type_name(&ty)
            ))),
        }
    }

    pub(super) fn check_index_key(
        &mut self,
        lat: &mut UnknownStore,
        key: &Expr,
    ) -> Result<Ty, Diagnostic> {
        let key_ty = self.check_expr(lat, key)?;
        let key_ty = lat.resolve(&key_ty);
        let key_ty = if let Ty::Unknown(id) = key_ty {
            lat.bind(id, Ty::Int)?;
            Ty::Int
        } else {
            key_ty
        };
        if key_ty != Ty::Int && key_ty != Ty::Str {
            let note = self.any_provenance_note(lat, &key_ty, key);
            return Err(Diagnostic::ty(format!(
                "table index must be an Integer or a String, got {}{}",
                type_name(&key_ty),
                note.unwrap_or_default()
            )));
        }
        let lane = if key_ty == Ty::Str {
            KeyLane::Str
        } else {
            KeyLane::Int
        };
        self.shadow_pair().index_key_lanes.insert(key.id(), lane);
        Ok(key_ty)
    }

    pub(super) fn record_verb(&mut self, call: &Expr, verb: FfiVerb) {
        self.ffi_verbs.insert(call.id(), verb);
    }

    // Card 48: the analyzer's interleave hands the checker the
    // statement's recorded binding resolutions before check_stmt —
    // keyed by (stmt id, name) and expression id over the whole
    // subtree, so the recursive check_block faces resolve nested
    // statements from the same maps. The walk of the statement
    // completes before its check, so the records are whole.
    // Card 59: the (stmt id, name)-keyed records are ALSO merged
    // into a persistent map — keys are unique per decl/assign, so
    // an expansion's re-check of an earlier statement's body still
    // reads the recorded key of the decl it re-checks (the
    // displacement archive's authority).
    pub(crate) fn set_stmt_keys(
        &mut self,
        binds: BTreeMap<String, BindingKey>,
        refs: BTreeMap<NodeId, BindingKey>,
        all_keys: BTreeMap<(NodeId, String), BindingKey>,
    ) {
        self.binds = binds;
        self.refs = refs;
        self.bind_keys_all = all_keys;
    }

    pub(super) fn track_mint_binding(&mut self, name: &str, expr: &Expr) {
        let is_table = matches!(expr, Expr::TableCtor { .. })
            || matches!(self.ffi_verbs.get(&expr.id()), Some(FfiVerb::New { .. }));
        if is_table && let Some(&site) = self.ctx.sites.get(&expr.id()) {
            self.site_names.insert(site, name.to_string());
        }
        if matches!(self.ffi_verbs.get(&expr.id()), Some(FfiVerb::New { .. }))
            && let Some(mint) = self.ffi_mints.get_mut(&expr.id())
        {
            mint.name = name.to_string();
            // Card 48: the cap lands on the DECLARED binding's key.
            // An unrecorded target (a desync the corpus must never
            // show) installs no wall — the sound direction is fewer
            // refusals.
            if let Some(key) = self.binds.get(name) {
                self.mint_caps.insert(key.clone(), mint.capacity);
            }
        } else if let Some(key) = self.binds.get(name) {
            self.mint_caps.remove(key);
        }
    }

    pub(super) fn check_mint_bounds(&self, obj: &Expr, key: &Expr) -> Result<(), Diagnostic> {
        let Expr::Identifier { name, id, .. } = obj else {
            return Ok(());
        };
        // Card 48: the wall answers for the READING binding — the
        // walk's recorded key for this very reference. A same-named
        // binding in another scope is a different key and never
        // answers (the by-name lookup this replaced measured an
        // outer scope's plain table against an inner scope's mint —
        // the mint_caps_shadow false refusal). An unrecorded
        // reference skips the wall: the sound direction is fewer
        // refusals.
        let Some(cap_key) = self.refs.get(id) else {
            return Ok(());
        };
        let Some(&cap) = self.mint_caps.get(cap_key) else {
            return Ok(());
        };
        if let Some(phys) = const_key_value(key, self.index_base)
            && (phys < 0 || phys >= cap)
        {
            return Err(Diagnostic::bounds(format!(
                "'{name}' is a declared buffer of capacity {cap} — key {} is \
                 beyond it (ffi.new's capacity is a floor for dynamic keys, a \
                 wall for static ones)",
                phys + self.index_base
            )));
        }
        Ok(())
    }
}
