//! the return-origin classification (Stage 2b-2a).
//!
//! ONE lexical walk over the whole AST: every fn declaration classifies
//! its body inline at its declaration point (the scope state as of that
//! point — shadowing, sibling fns and params resolve lexically), and
//! anonymous fns classify at their expression positions. Branch and
//! loop merges join mutated outer bindings conservatively: any
//! disagreement across arms, or across the zero-iteration path, is
//! `Unknown`, which refuses at the return. The per-fn summaries close
//! to a fixpoint over forwarding/recursive calls.
//!
//! Sequence numbers separate store-before-read (`t[0] = {5};
//! local r = t[0]; return r` is `ParamRowAttached`) from
//! read-before-store (the swap idiom, `ParamRowDisplaced`). The
//! param's TABLE itself is `ParamTable` — returning it is always
//! attached, and stores through aliases of it record on the param.
//! (Patch 1: the fixpoint's internal currency carries the GROUNDING —
//! a forwarded param-row summary survives only when every param the
//! callee grounds its rows in is fed directly by the forwarder's own
//! parameter — and a contamination bit records param-derived rows
//! parked into fresh housings, which downgrades the `HousingVia` vouch
//! without touching the public FreshOwned death contract.)
//! Fn-local housings carry MONOTONIC taint ids (never rewound): a
//! housing that escapes (a store value, a ctor entry, a call argument)
//! poisons rows derived from it into `Mixed`; the RETURN of a housing
//! does not taint it (the fn exit's escape keep spares the returned
//! value, so the housing's content class forwards to the caller).
//!
//! Every `Stmt` variant is matched exhaustively in the walkers (no
//! catch-alls), and `visit_expr` matches every `Expr` variant,
//! descending all children (binary/unary operands, ctor entries, field
//! and index chains, nested fn bodies) so no call, fn literal, or
//! housing escape is skipped.

use crate::ast::{BinOp, Expr, NodeId, Stmt};
use crate::shape::facts::RetOrigin;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq)]
enum Origin {
    /// a fn-local housing: the MONOTONIC taint id + `Some(callee)` for
    /// call-result housings (the `HousingVia` resolution reads the
    /// callee's summary)
    LocalHousing(u32, Option<NodeId>),
    /// a row of a fn-local housing (the same id/callee pair)
    HousingRow(u32, Option<NodeId>),
    /// the param's TABLE itself, or an alias copy of it — the `usize`
    /// tags the OWNING fn's `fn_params.len()` at bind time, so a
    /// captured outer param can never be mistaken for an inner fn's
    /// same-named parameter (`param_index` refuses depth mismatches)
    ParamTable(usize, String),
    /// a row of param `p` at slot `key`, read at walk-sequence `seq` —
    /// depth-tagged like `ParamTable` (the tag propagates from the
    /// table the row was read through)
    ParamRow(usize, String, Option<i64>, u32),
    /// a function REFERENCE (a fn literal, decl, or alias like `m2 = mk`)
    FnRef(NodeId),
    /// a GUARANTEED-scalar value: the literal leaves (Integer, Float,
    /// Boolean, String, Nil), the sys counters, every `UnaryOp`, and
    /// every `BinaryOp` EXCEPT `And`/`Or` (Lua's `a or b` may hand back
    /// an operand — possibly a table — so the short-circuit ops stay
    /// `Unknown`). The contamination whitelist parks only `Scalar` (or
    /// a clean plain housing) into a housing without tainting it.
    Scalar,
    Unknown,
}

/// per callee-param position: `Some(caller param index)` iff the
/// argument resolves DIRECTLY to the caller's param table (the param
/// itself or an alias of it). Local housings, housing rows, param-row
/// aliases and merged-branch Unknowns never map, so a forwarded
/// param-row summary survives only when every param the callee grounds
/// its rows in is genuinely the forwarder's own parameter.
type ArgMap = Vec<Option<usize>>;

#[derive(Clone, Debug, PartialEq, Eq)]
enum RetClass {
    FreshOwned,
    /// a fresh ctor housing whose slots received param-derived rows:
    /// the PUBLIC summary stays FreshOwned (the walk's parking
    /// machinery owns the whole-housing death — measured clean on the
    /// direct and forwarded whole-housing faces), but `HousingVia`
    /// must never vouch for a row extracted from such a housing — the
    /// extracted row may still alias the caller's own argument slot,
    /// and the LocalHousingTransfer death contract would plain-free it
    /// while the housing's own death frees it again (the measured
    /// compiled-lane double free).
    FreshContaminated,
    LocalHousing,
    ParamAttached(usize),
    ParamDisplaced(usize),
    Forwarding(NodeId, ArgMap),
    HousingVia(NodeId),
    Mixed,
}

type SlotKey = Option<i64>;

/// the fixpoint's internal currency: the public `RetOrigin` pairs plus
/// the grounding the forwarding resolution needs — the param indices a
/// param-row summary is attached to, and whether a FreshOwned summary's
/// returned housings absorbed param-derived rows.
#[derive(Clone, Debug, PartialEq, Eq)]
enum RetSummary {
    FreshOwned {
        contaminated: bool,
    },
    LocalHousingTransfer,
    ParamRow {
        displaced: bool,
        params: BTreeSet<usize>,
    },
    Mixed,
}

/// the current fn's displaced-key sets (unconditional + conditional)
type DisplacedSets = (
    BTreeMap<String, BTreeSet<Option<i64>>>,
    BTreeMap<String, BTreeSet<Option<i64>>>,
);

/// the per-fn store-site records: (param, key) -> [(arm path, store seq)]
type DisplacedArms = BTreeMap<(String, SlotKey), Vec<(Vec<u32>, u32)>>;

pub fn classify(
    ast: &[Stmt],
    fn_displace_params: &BTreeMap<NodeId, BTreeMap<String, BTreeSet<Option<i64>>>>,
    fn_may_displace_params: &BTreeMap<NodeId, BTreeMap<String, BTreeSet<Option<i64>>>>,
) -> (BTreeMap<NodeId, RetOrigin>, BTreeMap<NodeId, RetOrigin>) {
    let mut w = Walker {
        fn_displace_params,
        fn_may_displace_params,
        scopes: vec![BTreeMap::new()],
        arm_path: Vec::new(),
        arm_seq: 0,
        seq: 0,
        housing_seq: 0,
        escaped: BTreeSet::new(),
        raw: BTreeMap::new(),
        call_vals: BTreeMap::new(),
        ret_stack: Vec::new(),
        fn_ctx: Vec::new(),
        displaced_arms: BTreeMap::new(),
        housing_maps: BTreeMap::new(),
        housing_holders: BTreeMap::new(),
        ctor_hids: BTreeMap::new(),
        param_tainted: BTreeSet::new(),
        fn_params: Vec::new(),
    };
    w.walk_stmts(ast);

    // the forwarding fixpoint: bounded by the fn count (a forwarding
    // chain resolves one link per round); an unresolvable forwarding
    // stays Unknown and lands Mixed at the final collect. The internal
    // currency carries the grounding the public enum cannot: a
    // forwarded param-row summary survives only when EVERY param the
    // callee grounds its rows in is fed directly by the forwarder's own
    // parameter (the arg-param map) — anything else lands Mixed, so
    // `ParamRowAttached`/`ParamRowDisplaced` can never again describe a
    // row whose argument lifecycle is a callee-local housing (the
    // measured Probe B double free).
    let raw = std::mem::take(&mut w.raw);
    let mut summaries: BTreeMap<NodeId, Option<RetSummary>> = BTreeMap::new();
    let rounds = raw.len() + 2;
    for _ in 0..rounds {
        let mut changed = false;
        for (fn_ptr, classes) in &raw {
            let mut joined: Option<RetSummary> = None;
            let mut saw_neutral = false;
            for class in classes {
                let resolved = match class {
                    RetClass::FreshOwned => Some(RetSummary::FreshOwned {
                        contaminated: false,
                    }),
                    RetClass::FreshContaminated => {
                        Some(RetSummary::FreshOwned { contaminated: true })
                    }
                    RetClass::LocalHousing => Some(RetSummary::LocalHousingTransfer),
                    RetClass::ParamAttached(idx) => Some(RetSummary::ParamRow {
                        displaced: false,
                        params: BTreeSet::from([*idx]),
                    }),
                    RetClass::ParamDisplaced(idx) => Some(RetSummary::ParamRow {
                        displaced: true,
                        params: BTreeSet::from([*idx]),
                    }),
                    RetClass::Mixed => Some(RetSummary::Mixed),
                    RetClass::Forwarding(f, map) => match summaries.get(f) {
                        Some(Some(RetSummary::FreshOwned { contaminated })) => {
                            Some(RetSummary::FreshOwned {
                                contaminated: *contaminated,
                            })
                        }
                        Some(Some(RetSummary::LocalHousingTransfer)) => {
                            Some(RetSummary::LocalHousingTransfer)
                        }
                        Some(Some(RetSummary::ParamRow { displaced, params })) => {
                            let mut mapped = BTreeSet::new();
                            let mut grounded = true;
                            for p in params {
                                match map.get(*p).copied().flatten() {
                                    Some(q) => {
                                        mapped.insert(q);
                                    }
                                    None => {
                                        grounded = false;
                                        break;
                                    }
                                }
                            }
                            if grounded && !mapped.is_empty() {
                                Some(RetSummary::ParamRow {
                                    displaced: *displaced,
                                    params: mapped,
                                })
                            } else {
                                Some(RetSummary::Mixed)
                            }
                        }
                        Some(Some(RetSummary::Mixed)) => Some(RetSummary::Mixed),
                        _ => {
                            saw_neutral = true;
                            None
                        }
                    },
                    // a row extracted from a call-result housing: the
                    // callee's FreshOwned summary vouches for the row's
                    // sole ownership ONLY while the callee's returned
                    // housings are clean (no param-derived rows parked
                    // into them — `mk`-style fresh ctors). A contaminated
                    // callee (or any non-FreshOwned summary) lands Mixed.
                    RetClass::HousingVia(f) => match summaries.get(f) {
                        Some(Some(RetSummary::FreshOwned {
                            contaminated: false,
                        })) => Some(RetSummary::LocalHousingTransfer),
                        Some(Some(_)) => Some(RetSummary::Mixed),
                        _ => {
                            saw_neutral = true;
                            None
                        }
                    },
                };
                joined = match resolved {
                    Some(o) => match joined {
                        None => Some(o),
                        Some(acc) => Some(join_summary(acc, o)),
                    },
                    None => joined,
                };
            }
            match joined {
                Some(o) => {
                    if summaries.get(fn_ptr).and_then(|s| s.as_ref()) != Some(&o) {
                        summaries.insert(*fn_ptr, Some(o));
                        changed = true;
                    }
                }
                None => {
                    if !saw_neutral && summaries.get(fn_ptr).and_then(|s| s.as_ref()).is_none() {
                        // a fn whose returns never classified (e.g. only
                        // non-table returns): Mixed is strictly safer for
                        // any table-returning fn — the non-table fns exit
                        // the death contract at the `Ty::Tbl` gate anyway
                        summaries.insert(*fn_ptr, Some(RetSummary::Mixed));
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    let ret_origin = summaries
        .iter()
        .map(|(f, o)| {
            (
                *f,
                o.clone().map(public_summary).unwrap_or(RetOrigin::Mixed),
            )
        })
        .collect();
    let call_origins = w
        .call_vals
        .iter()
        .filter_map(|(call_id, callee)| {
            summaries
                .get(callee)
                .cloned()
                .flatten()
                .map(public_summary)
                .map(|o| (*call_id, o))
        })
        .collect();
    (ret_origin, call_origins)
}

struct Walker<'a> {
    fn_displace_params: &'a BTreeMap<NodeId, BTreeMap<String, BTreeSet<Option<i64>>>>,
    fn_may_displace_params: &'a BTreeMap<NodeId, BTreeMap<String, BTreeSet<Option<i64>>>>,
    scopes: Vec<BTreeMap<String, Origin>>,
    arm_path: Vec<u32>,
    arm_seq: u32,
    seq: u32,
    housing_seq: u32,
    escaped: BTreeSet<u32>,
    raw: BTreeMap<NodeId, Vec<RetClass>>,
    call_vals: BTreeMap<NodeId, NodeId>,
    ret_stack: Vec<Vec<RetClass>>,
    /// the current fn's displaced-key sets (pushed at the fn-body entry)
    fn_ctx: Vec<DisplacedSets>,
    /// the per-fn store-site records: (param, key) -> [(arm path, store seq)]
    displaced_arms: DisplacedArms,
    /// call-minted housing id -> `(call_seq, arg_param_map)`: the
    /// let-bound forwarding face reads BOTH at `return r` — the map for
    /// the grounding, the seq to invalidate entries whose caller param
    /// was displaced AFTER the call
    housing_maps: BTreeMap<u32, (u32, ArgMap)>,
    /// held housing id -> the housings holding it (the taint
    /// propagation's reverse edges, recorded at ctor entries and
    /// stores)
    housing_holders: BTreeMap<u32, BTreeSet<u32>>,
    /// ctor expr id -> the minted housing id (the direct-ctor return
    /// face reads it at `return { ... }`)
    ctor_hids: BTreeMap<NodeId, u32>,
    /// housings whose slots received param-derived rows (the
    /// contamination bit's per-housing record; the ids are globally
    /// monotonic so sibling fns cannot collide)
    param_tainted: BTreeSet<u32>,
    /// the current fn's params in declaration order (the param-name ->
    /// index mapping for the grounding metadata)
    fn_params: Vec<Vec<String>>,
}

impl<'a> Walker<'a> {
    fn bind(&mut self, name: &str, origin: Origin) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), origin);
        }
    }

    /// assign to an EXISTING binding in its owning scope (innermost
    /// first) — the branch-assignment fix; a name no scope tracks binds
    /// fresh in the innermost
    fn assign(&mut self, name: &str, origin: Origin) {
        for scope in self.scopes.iter_mut().rev() {
            if scope.contains_key(name) {
                scope.insert(name.to_string(), origin);
                return;
            }
        }
        self.bind(name, origin);
    }

    fn lookup(&self, name: &str) -> Option<Origin> {
        for scope in self.scopes.iter().rev() {
            if let Some(o) = scope.get(name) {
                return Some(o.clone());
            }
        }
        None
    }

    /// the current fn's param index for `name` — refuses unless the
    /// origin's owning depth matches THIS fn's `fn_params.len()`, so a
    /// captured outer param alias can never be mistaken for an inner
    /// fn's same-named parameter
    fn param_index(&self, owner_depth: usize, name: &str) -> Option<usize> {
        if owner_depth != self.fn_params.len() {
            return None;
        }
        self.fn_params
            .last()
            .and_then(|params| params.iter().position(|p| p == name))
    }

    /// the contamination whitelist: a value parked into a housing slot
    /// keeps that housing clean ONLY if it is guaranteed scalar, or a
    /// PLAIN (non-call-result) local housing whose slots hold nothing
    /// param-derived. Everything else contaminates: param rows, the
    /// param table itself, call results (a forwarded param row is
    /// exactly the caller's argument slot — the callee's summary is the
    /// only place that knows, and the whitelist must not trust it),
    /// housing rows, fn references, and merged-branch Unknowns (scalar
    /// literals land Unknown too, so Unknown must contaminate).
    fn is_clean_parked_origin(&self, o: &Origin) -> bool {
        match o {
            Origin::Scalar => true,
            Origin::LocalHousing(vh, None) => !self.param_tainted.contains(vh),
            _ => false,
        }
    }

    /// peels index/field chains down to the root identifier so a nested
    /// store target (`out[0][0] = ...`) taints the ROOT housing
    fn root_identifier(obj: &Expr) -> Option<&String> {
        match obj {
            Expr::Identifier { name, .. } => Some(name),
            Expr::Index { obj, .. } | Expr::Field { obj, .. } => Self::root_identifier(obj),
            _ => None,
        }
    }

    /// did ANY slot of `param` get a store record strictly after
    /// `call_seq`? The per-statement `seq` increments at every statement
    /// head (`walk_stmt`'s LocalDecl / Assignment / IndexAssign /
    /// While / Do / If / Print / Expr / Return arms all open with
    /// `self.seq += 1`), and `record_param_store` pushes
    /// `(arm_path, self.seq)` at the store, so a store in a LATER
    /// statement carries a strictly larger seq than the call — the
    /// let-bound forwarding map's entry for that param is stale.
    fn param_displaced_after(&self, param: &str, call_seq: u32) -> bool {
        self.displaced_arms
            .iter()
            .any(|((p, _), records)| p == param && records.iter().any(|(_, seq)| *seq > call_seq))
    }

    /// taints a housing and transitively every housing that parked it
    /// (the holder edges recorded at ctor entries and stores): a
    /// housing parked BEFORE a later param-derived store into its
    /// holder would otherwise stay clean while holding the contaminated
    /// housing
    fn taint_housing(&mut self, hid: u32) {
        let mut work = vec![hid];
        while let Some(h) = work.pop() {
            if !self.param_tainted.insert(h) {
                continue;
            }
            if let Some(holders) = self.housing_holders.get(&h) {
                work.extend(holders.iter().copied());
            }
        }
    }

    /// the forwarding metadata for one call: per callee-param position,
    /// `Some(caller param index)` iff the argument resolves DIRECTLY to
    /// the caller's param table (the param itself or an alias of it) —
    /// local housings, housing rows, param-row aliases and
    /// merged-branch Unknowns never map
    fn arg_param_map(&self, args: &[Expr]) -> ArgMap {
        args.iter()
            .map(|a| match a {
                Expr::Identifier { name, .. } => match self.lookup(name) {
                    Some(Origin::ParamTable(depth, p)) => self.param_index(depth, &p),
                    _ => None,
                },
                _ => None,
            })
            .collect()
    }

    /// marks the store TARGET housing param-contaminated when the stored
    /// value is not provably clean (the whitelist): the PUBLIC summary
    /// of returning such a housing stays FreshOwned (the walk's parking
    /// machinery owns the whole-housing death), but `HousingVia` must
    /// never vouch for a row extracted from it — the extracted row may
    /// still alias the caller's own argument slot, and the
    /// LocalHousingTransfer death contract would plain-free it while the
    /// housing's own death frees it again (the measured compiled-lane
    /// double free). The target peels through index/field chains to the
    /// root identifier, and the stored housing records its holder edge
    /// for the taint propagation.
    fn taint_target_housing(&mut self, obj: &Expr, v_origin: &Origin) {
        let thid = match Self::root_identifier(obj) {
            Some(name) => match self.lookup(name) {
                Some(Origin::LocalHousing(hid, _)) | Some(Origin::HousingRow(hid, _)) => Some(hid),
                _ => None,
            },
            None => None,
        };
        let Some(thid) = thid else {
            return;
        };
        if let Some(vh) = Self::origin_housing_id(v_origin) {
            self.housing_holders.entry(vh).or_default().insert(thid);
        }
        if !self.is_clean_parked_origin(v_origin) {
            self.taint_housing(thid);
        }
    }

    fn record_param_store(&mut self, param: &str, key: SlotKey) {
        let Some((disp, may)) = self.fn_ctx.last() else {
            return;
        };
        let keys = disp.get(param).cloned().unwrap_or_default();
        let may_keys = may.get(param).cloned().unwrap_or_default();
        let matches_key = keys.contains(&key)
            || keys.contains(&None)
            || may_keys.contains(&key)
            || may_keys.contains(&None);
        if !matches_key {
            return;
        }
        let entry = (self.arm_path.clone(), self.seq);
        self.displaced_arms
            .entry((param.to_string(), key))
            .or_default()
            .push(entry);
    }

    /// the recorded store sites matching the origin's read: a const-key
    /// read matches the stores to that exact slot plus every dynamic-key
    /// store; a dynamic-key read matches ALL the param's stores (any
    /// slot could be the read's row)
    fn displaced_arms_all(&self, param: &str, key: SlotKey) -> Vec<(Vec<u32>, u32)> {
        let mut out = Vec::new();
        if let Some(k) = key
            && let Some(v) = self.displaced_arms.get(&(param.to_string(), Some(k)))
        {
            out.extend(v.iter().cloned());
        }
        if let Some(v) = self.displaced_arms.get(&(param.to_string(), None)) {
            out.extend(v.iter().cloned());
        }
        if key.is_none() {
            for ((p, _), v) in &self.displaced_arms {
                if p == param {
                    out.extend(v.iter().cloned());
                }
            }
        }
        out
    }

    fn walk_stmts(&mut self, stmts: &[Stmt]) {
        for stmt in stmts {
            self.walk_stmt(stmt);
        }
    }

    fn walk_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::LocalDecl { names, exprs, .. } => {
                self.seq += 1;
                // R5: iterate NAMES (an uninitialized `local out;` binds
                // Unknown in the enclosing scope, so the branch
                // assignments find it)
                for (i, name) in names.iter().enumerate() {
                    match exprs.get(i) {
                        Some(expr) => {
                            // a fn literal: classify the body inline, then
                            // the binding carries the fn reference. The
                            // name is PRE-BOUND first (the `local
                            // function` sugar: the name is in scope inside
                            // the body — the self-recursive spelling
                            // resolves)
                            if let Expr::Function { .. } = expr {
                                self.bind(name, Origin::FnRef(expr.id()));
                                self.classify_fn_inline(expr);
                                self.bind(name, Origin::FnRef(expr.id()));
                                continue;
                            }
                            let origin = self.visit_expr(expr);
                            self.bind(name, origin);
                        }
                        None => self.bind(name, Origin::Unknown),
                    }
                }
                // wip5 review fix 4a: the EXCESS initializers — a decl
                // whose expr list outgrows its name list still walks the
                // trailing exprs (their calls record ret-origins); the
                // binding loop above silently dropped them
                for expr in exprs.iter().skip(names.len()) {
                    self.visit_expr(expr);
                }
            }
            Stmt::Assignment { name, expr, .. } => {
                self.seq += 1;
                if let Expr::Function { .. } = expr {
                    // the assigned fn literal: the name IS in scope for
                    // the body (the assigned spelling) — PRE-BOUND first
                    // (wip5 review fix 4b: the self-recursive assigned
                    // spelling `f = function(n, t) ... return f(n - 1,
                    // t) end` resolves inside the body), then bound
                    // again after the body classification
                    self.assign(name, Origin::FnRef(expr.id()));
                    self.classify_fn_inline(expr);
                    self.assign(name, Origin::FnRef(expr.id()));
                    return;
                }
                // a rebind to a housing/call value: the housing escape
                // taint for the rebind? No — a plain rebind REPLACES the
                // origin (the old housing's ownership is unaffected); only
                // index stores and ctor entries move rows into containers.
                let origin = self.visit_expr(expr);
                self.assign(name, origin);
            }
            Stmt::IndexAssign {
                obj, key, value, ..
            } => {
                self.seq += 1;
                // R3: visit obj and key (the calls inside dynamic keys
                // and non-identifier objs record)
                self.visit_expr(obj);
                self.visit_expr(key);
                // the target's slot displacement record
                if let Expr::Identifier { name, .. } = obj
                    && let Some(Origin::ParamTable(depth, p)) = self.lookup(name)
                    && depth == self.fn_params.len()
                {
                    self.record_param_store(&p, const_key(key));
                }
                // D3.3: the escape taint from the VALUE's returned origin
                // (`out[0] = t`, `out[0] = t[0]`, `out[0] = m2()[0]` all
                // taint the tracked housing)
                let v_origin = self.visit_expr(value);
                if let Some(hid) = Self::origin_housing_id(&v_origin) {
                    self.escaped.insert(hid);
                }
                // the param-contamination taint: a param-derived value
                // parked into a housing poisons the HousingVia vouching
                // for rows extracted from it
                self.taint_target_housing(obj, &v_origin);
            }
            Stmt::While {
                condition, body, ..
            } => {
                self.seq += 1;
                self.visit_expr(condition);
                let pre = self.scopes.clone();
                self.arm_seq += 1;
                let loop_id = self.arm_seq;
                self.arm_path.push(loop_id);
                self.scopes.push(BTreeMap::new());
                self.walk_stmts(body);
                self.scopes.pop();
                self.arm_path.pop();
                // the loop may run 0 times (pre) or more (post): the
                // mutated outer bindings join conservatively
                self.merge_mutated(&pre);
            }
            Stmt::Do { body, .. } => {
                self.seq += 1;
                self.scopes.push(BTreeMap::new());
                self.walk_stmts(body);
                self.scopes.pop();
            }
            Stmt::If {
                condition,
                then_body,
                else_body,
                ..
            } => {
                self.seq += 1;
                self.visit_expr(condition);
                let pre = self.scopes.clone();
                self.arm_seq += 1;
                let then_id = self.arm_seq;
                self.arm_path.push(then_id);
                self.scopes.push(BTreeMap::new());
                self.walk_stmts(then_body);
                self.scopes.pop();
                self.arm_path.pop();
                let then_post = self.scopes.clone();
                self.scopes = pre.clone();
                self.arm_seq += 1;
                let else_id = self.arm_seq;
                self.arm_path.push(else_id);
                self.scopes.push(BTreeMap::new());
                self.walk_stmts(else_body);
                self.scopes.pop();
                self.arm_path.pop();
                let else_post = self.scopes.clone();
                // the arms join: the mutated outer bindings agree → keep;
                // disagree → Unknown (the mixed attached/detached split)
                self.merge_branch(&pre, &then_post, &else_post);
            }
            Stmt::Print { exprs, .. } => {
                self.seq += 1;
                for e in exprs {
                    self.visit_expr(e);
                }
            }
            Stmt::Expr { expr, .. } => {
                self.seq += 1;
                self.visit_expr(expr);
            }
            Stmt::Return { value, .. } => {
                self.seq += 1;
                // R3: visit the value FIRST — the sub-expressions record
                // their calls (the D5 guard's `return { swap(a) }` face),
                // anonymous fns classify, and housing escapes inside call
                // args taint. The returned housing/row itself is NOT
                // tainted here: the fn exit's escape keep spares the
                // returned value (the housing's content class forwards).
                if let Some(v) = value {
                    self.visit_expr(v);
                    let class = self.classify_return(v);
                    if let Some(returns) = self.ret_stack.last_mut() {
                        returns.push(class);
                    }
                }
            }
            Stmt::Break { .. } => {}
        }
    }

    /// the branch merge: the mutated outer bindings across the then/else
    /// arms — agreement keeps the origin (earliest seq), disagreement
    /// poisons to Unknown; an arm-local new binding does not escape
    fn merge_branch(
        &mut self,
        pre: &[BTreeMap<String, Origin>],
        then_post: &[BTreeMap<String, Origin>],
        else_post: &[BTreeMap<String, Origin>],
    ) {
        for (fi, pre_frame) in pre.iter().enumerate() {
            for (name, pre_origin) in pre_frame {
                let t = then_post.get(fi).and_then(|f| f.get(name));
                let e = else_post.get(fi).and_then(|f| f.get(name));
                // exact equality: a branch-mutated read (a different
                // read seq, or a different slot) merges to Unknown —
                // the mixed displaced+attached return refuses (the
                // min-seq merge would misclassify it as displaced)
                let merged = match (t, e) {
                    (Some(a), Some(b)) if a == b => Some(a.clone()),
                    (Some(_), Some(_)) => Some(Origin::Unknown),
                    _ => Some(pre_origin.clone()),
                };
                if let Some(m) = merged
                    && self.scopes[fi].get(name) != Some(&m)
                {
                    self.scopes[fi].insert(name.clone(), m);
                }
            }
        }
    }

    /// the loop merge: the mutated outer bindings join the pre-state
    /// (0 iterations) with the post-body state (≥1 iterations)
    fn merge_mutated(&mut self, pre: &[BTreeMap<String, Origin>]) {
        for (fi, pre_frame) in pre.iter().enumerate() {
            for (name, pre_origin) in pre_frame {
                let post = self.scopes.get(fi).and_then(|f| f.get(name));
                // exact equality (the 0-iteration pre path vs the
                // post-body state): a body-mutated read merges to Unknown
                let merged = match post {
                    Some(a) if a == pre_origin => Some(a.clone()),
                    Some(_) => Some(Origin::Unknown),
                    None => Some(pre_origin.clone()),
                };
                if let Some(m) = merged
                    && self.scopes[fi].get(name) != Some(&m)
                {
                    self.scopes[fi].insert(name.clone(), m);
                }
            }
        }
    }

    /// the housing taint id of an expression, when it names a tracked
    /// fn-local housing (fresh-ctor, call-result, or a row of either)
    /// the housing taint id of an ORIGIN (D3.3): the taint follows the
    /// classified origin, not the expression spelling — `out[0] = t[0]`
    /// (an Index origin = HousingRow) and `sink(m2()[0])` taint exactly
    /// like `out[0] = t` / `sink(t)`
    fn origin_housing_id(origin: &Origin) -> Option<u32> {
        match origin {
            Origin::LocalHousing(hid, _) => Some(*hid),
            Origin::HousingRow(hid, _) => Some(*hid),
            _ => None,
        }
    }

    /// classifies a fn literal's body inline: pushes the fn frames (the
    /// params frame, the displaced-key sets, the return sink, the
    /// per-fn store records), resets the arm path (a fn body is an
    /// unconditional context), walks, and pops into `raw`. The
    /// housing_seq is NEVER rewound (R4: the ids are globally unique so
    /// the global escaped set cannot be poisoned by sibling reuse).
    fn classify_fn_inline(&mut self, expr: &Expr) {
        let Expr::Function { params, body, id } = expr else {
            return;
        };
        let fn_id = *id;
        let displaced = self
            .fn_displace_params
            .get(&fn_id)
            .cloned()
            .unwrap_or_default();
        let may_displaced = self
            .fn_may_displace_params
            .get(&fn_id)
            .cloned()
            .unwrap_or_default();
        let saved_arm_path = std::mem::take(&mut self.arm_path);
        let saved_seq = self.seq;
        self.seq = 0;
        let saved_arms = std::mem::take(&mut self.displaced_arms);
        self.ret_stack.push(Vec::new());
        self.fn_ctx.push((displaced, may_displaced));
        self.fn_params.push(params.clone());
        let fn_depth = self.fn_params.len();
        self.scopes.push({
            let mut frame = BTreeMap::new();
            for p in params {
                frame.insert(p.clone(), Origin::ParamTable(fn_depth, p.clone()));
            }
            frame
        });
        self.walk_stmts(body);
        self.scopes.pop();
        self.fn_params.pop();
        self.fn_ctx.pop();
        let returns = self.ret_stack.pop().unwrap_or_default();
        self.raw.insert(fn_id, returns);
        self.displaced_arms = saved_arms;
        self.arm_path = saved_arm_path;
        self.seq = saved_seq;
    }

    fn classify_return(&mut self, value: &Expr) -> RetClass {
        match value {
            Expr::TableCtor { .. } => {
                // a fresh ctor returned DIRECTLY: the housing's own
                // contamination picks the internal Fresh flavor (the
                // PUBLIC summary stays FreshOwned either way)
                match self.ctor_hids.get(&value.id()).copied() {
                    Some(hid) if self.param_tainted.contains(&hid) => RetClass::FreshContaminated,
                    _ => RetClass::FreshOwned,
                }
            }
            Expr::Call { callee, args, .. } => match callee.as_ref() {
                Expr::Identifier { name, .. } => match self.lookup(name) {
                    Some(Origin::FnRef(f)) => RetClass::Forwarding(f, self.arg_param_map(args)),
                    _ => RetClass::Mixed,
                },
                _ => RetClass::Mixed,
            },
            Expr::Identifier { name, .. } => match self.lookup(name) {
                Some(Origin::ParamRow(depth, p, key, seq)) => match self.param_index(depth, &p) {
                    Some(idx) => self.param_row_class(&p, key, seq, idx),
                    None => RetClass::Mixed,
                },
                Some(Origin::LocalHousing(hid, callee)) => {
                    // the housing ITSELF is returned — the value MOVES to
                    // the caller: the fn's exit spares it (the return's
                    // escape keep), so the caller owns it and the death
                    // contract is the housing's CONTENT class (fresh ctor
                    // → FreshOwned; a call-result housing → the callee's
                    // summary, forwarded) — UNLESS the housing already
                    // ESCAPED into a container/call (the taint): the
                    // container and the caller would both own it. A
                    // call-result housing this body param-contaminated
                    // refuses outright; a plain ctor housing carries the
                    // contamination into its (publicly unchanged)
                    // FreshOwned summary for HousingVia to respect.
                    if self.escaped.contains(&hid) {
                        RetClass::Mixed
                    } else {
                        match callee {
                            Some(f) => {
                                if self.param_tainted.contains(&hid) {
                                    RetClass::Mixed
                                } else {
                                    match self.housing_maps.get(&hid).cloned() {
                                        Some((call_seq, mut map)) => {
                                            // the post-call displacement
                                            // invalidation (Patch 1 rev):
                                            // a caller param the map
                                            // grounds a row in is stale
                                            // if ANY of its slots got a
                                            // store strictly after the
                                            // call — erase the entry so
                                            // the ParamRow forward lands
                                            // Mixed (FreshOwned/
                                            // LocalHousingTransfer
                                            // forwards carry no grounding
                                            // and are untouched)
                                            for slot in map.iter_mut() {
                                                if let Some(q) = *slot {
                                                    let pname = self
                                                        .fn_params
                                                        .last()
                                                        .and_then(|ps| ps.get(q))
                                                        .cloned();
                                                    if let Some(pname) = pname
                                                        && self
                                                            .param_displaced_after(&pname, call_seq)
                                                    {
                                                        *slot = None;
                                                    }
                                                }
                                            }
                                            RetClass::Forwarding(f, map)
                                        }
                                        None => RetClass::Mixed,
                                    }
                                }
                            }
                            None => {
                                if self.param_tainted.contains(&hid) {
                                    RetClass::FreshContaminated
                                } else {
                                    RetClass::FreshOwned
                                }
                            }
                        }
                    }
                }
                Some(Origin::HousingRow(hid, callee)) => {
                    if self.escaped.contains(&hid) || self.param_tainted.contains(&hid) {
                        RetClass::Mixed
                    } else {
                        match callee {
                            Some(f) => RetClass::HousingVia(f),
                            None => RetClass::LocalHousing,
                        }
                    }
                }
                Some(Origin::ParamTable(depth, p)) => match self.param_index(depth, &p) {
                    Some(idx) => RetClass::ParamAttached(idx),
                    None => RetClass::Mixed,
                },
                Some(Origin::FnRef(_)) => RetClass::Mixed,
                Some(Origin::Scalar) | Some(Origin::Unknown) | None => RetClass::Mixed,
            },
            Expr::Index { obj, .. } => match obj.as_ref() {
                Expr::Identifier { name, .. } => match self.lookup(name) {
                    Some(Origin::ParamTable(depth, p)) => {
                        // the slot's CURRENT occupant — always attached
                        match self.param_index(depth, &p) {
                            Some(idx) => RetClass::ParamAttached(idx),
                            None => RetClass::Mixed,
                        }
                    }
                    // R6: a row-ALIAS binding indexed again (`return
                    // r[0]` where `local r = t[0]`) reads a NESTED
                    // sub-row of the param's row — outside the top-slot
                    // death contract (conservative Mixed)
                    Some(Origin::ParamRow(..)) => RetClass::Mixed,
                    Some(Origin::LocalHousing(hid, callee)) => {
                        if self.escaped.contains(&hid) || self.param_tainted.contains(&hid) {
                            RetClass::Mixed
                        } else {
                            match callee {
                                Some(f) => RetClass::HousingVia(f),
                                None => RetClass::LocalHousing,
                            }
                        }
                    }
                    Some(Origin::HousingRow(hid, callee)) => {
                        if self.escaped.contains(&hid) || self.param_tainted.contains(&hid) {
                            RetClass::Mixed
                        } else {
                            match callee {
                                Some(f) => RetClass::HousingVia(f),
                                None => RetClass::LocalHousing,
                            }
                        }
                    }
                    // R6: a NESTED sub-row of a param row (`return r[0]`
                    // where r = t[0]) is outside the top-slot death
                    // contract — conservative Mixed
                    _ => RetClass::Mixed,
                },
                _ => RetClass::Mixed,
            },
            _ => RetClass::Mixed,
        }
    }

    fn param_row_class(
        &mut self,
        param: &str,
        key: SlotKey,
        read_seq: u32,
        idx: usize,
    ) -> RetClass {
        // only stores STRICTLY AFTER the read detach the row the
        // binding holds (store-before-read leaves the current occupant
        // attached — the store displaced some earlier occupant)
        let paths: Vec<(Vec<u32>, u32)> = self
            .displaced_arms_all(param, key)
            .into_iter()
            .filter(|(_, store_seq)| *store_seq > read_seq)
            .collect();
        if paths.is_empty() {
            return RetClass::ParamAttached(idx);
        }
        let ret_path = self.arm_path.clone();
        let mut all_dominate = true;
        for (path, _) in &paths {
            if !dominates(path, &ret_path) {
                all_dominate = false;
            }
        }
        if all_dominate {
            RetClass::ParamDisplaced(idx)
        } else {
            RetClass::Mixed
        }
    }

    /// visits an expression: records every call's callee identity (for
    /// the D5 container guard's call_origins), applies the escape taint
    /// at the housing-escaping positions, and returns the origin.
    /// R1/R3: exhaustive over every Expr variant — Unknown NEVER
    /// promotes to a housing, and every child descends.
    fn visit_expr(&mut self, expr: &Expr) -> Origin {
        match expr {
            Expr::Call { callee, args, .. } => {
                // D3.2: visit the callee FIRST — anonymous IIFEs
                // (`(function() ... end)()`) classify inline, complex
                // callees (`tbl[swap(a)]()`) record their inner calls
                let callee_val = self.visit_expr(callee);
                let f = match callee_val {
                    Origin::FnRef(f) => Some(f),
                    _ => None,
                };
                if let Some(f) = f {
                    // R2: the CALL mints the call-result housing right
                    // here — the binding owns a REAL taint id, so
                    // `out[0] = t` / `sink(t)` escape-taint it and
                    // `local r = t[0]` inherits (hid, callee)
                    self.housing_seq += 1;
                    let hid = self.housing_seq;
                    self.call_vals.insert(expr.id(), f);
                    // the forwarding metadata rides the housing WITH the
                    // call's walk-seq (the let-bound face invalidates a
                    // mapped entry whose caller param was displaced
                    // after the call — a later statement's store seq is
                    // strictly greater)
                    self.housing_maps
                        .insert(hid, (self.seq, self.arg_param_map(args)));
                    for a in args {
                        // D3.3: the call-arg escape taint from the ARG's
                        // returned origin (`sink(m2()[0])` taints like
                        // `sink(t)`)
                        let a_origin = self.visit_expr(a);
                        if let Some(hid) = Self::origin_housing_id(&a_origin) {
                            self.escaped.insert(hid);
                        }
                    }
                    Origin::LocalHousing(hid, Some(f))
                } else {
                    // an unresolved callee: the args still walk (their
                    // calls and escapes record) but the origin is Unknown
                    for a in args {
                        let a_origin = self.visit_expr(a);
                        if let Some(hid) = Self::origin_housing_id(&a_origin) {
                            self.escaped.insert(hid);
                        }
                    }
                    Origin::Unknown
                }
            }
            Expr::Function { id, .. } => {
                // an anonymous fn literal: classify its body inline (at
                // this expression position, with the current scope) —
                // classify_fn_inline saves/restores the per-fn store
                // records (R4) and the housing_seq stays monotonic
                self.classify_fn_inline(expr);
                Origin::FnRef(*id)
            }
            Expr::Index { obj, key, .. } => {
                self.visit_expr(obj);
                self.visit_expr(key);
                match obj.as_ref() {
                    Expr::Identifier { name, .. } => match self.lookup(name) {
                        Some(Origin::ParamTable(depth, p)) => {
                            Origin::ParamRow(depth, p.clone(), const_key(key), self.seq)
                        }
                        // R6: a row-ALIAS binding indexed again targets a
                        // NESTED slot of the param's row — outside the
                        // top-slot death contract (conservative Unknown →
                        // the return refuses)
                        Some(Origin::ParamRow(..)) => Origin::Unknown,
                        Some(Origin::LocalHousing(hid, callee)) => Origin::HousingRow(hid, callee),
                        Some(Origin::HousingRow(hid, callee)) => Origin::HousingRow(hid, callee),
                        _ => Origin::Unknown,
                    },
                    _ => Origin::Unknown,
                }
            }
            Expr::Field { obj, .. } => {
                self.visit_expr(obj);
                Origin::Unknown
            }
            Expr::BinaryOp {
                op, left, right, ..
            } => {
                self.visit_expr(left);
                self.visit_expr(right);
                // Lua's `a and b` / `a or b` hand back an OPERAND —
                // possibly a table — so the short-circuit ops stay
                // Unknown; every other operator's result is a scalar
                // (arith → number, comparisons → Boolean, concat →
                // String)
                match op {
                    BinOp::And | BinOp::Or => Origin::Unknown,
                    _ => Origin::Scalar,
                }
            }
            Expr::UnaryOp { expr, .. } => {
                self.visit_expr(expr);
                Origin::Scalar
            }
            Expr::Identifier { name, .. } => self.lookup(name).unwrap_or(Origin::Unknown),
            Expr::TableCtor { entries, .. } => {
                // a fresh housing: mint its taint id; the ctor ENTRIES'
                // values escape INTO the housing — a tracked housing
                // entering a ctor taints the SOURCE (the rows derived
                // from it move into the new housing)
                self.housing_seq += 1;
                let hid = self.housing_seq;
                self.ctor_hids.insert(expr.id(), hid);
                for (_, v) in entries {
                    let v_origin = self.visit_expr(v);
                    if let Some(vhid) = Self::origin_housing_id(&v_origin) {
                        self.escaped.insert(vhid);
                        // the holder edge: a later contamination of the
                        // parked housing propagates into THIS one
                        self.housing_holders.entry(vhid).or_default().insert(hid);
                    }
                    // the param-contamination whitelist: an entry parks
                    // param-derived rows into THIS housing unless it is
                    // provably clean (Scalar, or a plain housing holding
                    // nothing param-derived)
                    if !self.is_clean_parked_origin(&v_origin) {
                        self.taint_housing(hid);
                    }
                }
                Origin::LocalHousing(hid, None)
            }
            Expr::Integer { .. }
            | Expr::Float { .. }
            | Expr::Boolean { .. }
            | Expr::String { .. }
            | Expr::Nil { .. }
            | Expr::SysAllocCount { .. }
            | Expr::SysExecCount { .. } => Origin::Scalar,
            _ => Origin::Unknown,
        }
    }
}

/// the monotone join over a fn's return paths (the internal currency of
/// the fixpoint; the public `RetOrigin::join` semantics on conversion):
/// FreshOwned joins LocalHousingTransfer to LocalHousingTransfer (the
/// same plain-free death contract, the stricter container guard),
/// param-row summaries join only across the SAME displaced flag (the
/// union of the grounding params), the contamination bit only grows,
/// and any join across the plain-free/detached/no-death boundary is
/// Mixed.
fn join_summary(a: RetSummary, b: RetSummary) -> RetSummary {
    if a == b {
        return a;
    }
    match (a, b) {
        (
            RetSummary::FreshOwned { contaminated: c1 },
            RetSummary::FreshOwned { contaminated: c2 },
        ) => RetSummary::FreshOwned {
            contaminated: c1 || c2,
        },
        (RetSummary::FreshOwned { .. }, RetSummary::LocalHousingTransfer)
        | (RetSummary::LocalHousingTransfer, RetSummary::FreshOwned { .. }) => {
            RetSummary::LocalHousingTransfer
        }
        (
            RetSummary::ParamRow {
                displaced: d1,
                params: p1,
            },
            RetSummary::ParamRow {
                displaced: d2,
                params: p2,
            },
        ) if d1 == d2 => {
            let mut params = p1;
            params.extend(p2);
            RetSummary::ParamRow {
                displaced: d1,
                params,
            }
        }
        _ => RetSummary::Mixed,
    }
}

/// the public death-contract form: the contamination bit rides only the
/// internal `HousingVia` resolution — the PUBLIC summary of a
/// contaminated fresh housing stays `FreshOwned` (the whole-housing
/// death is the walk's parking machinery's to plan), and the param
/// grounding collapses to the attached/displaced pair the lowerer's
/// `ret_death_contract` consumes.
fn public_summary(summary: RetSummary) -> RetOrigin {
    match summary {
        RetSummary::FreshOwned { .. } => RetOrigin::FreshOwned,
        RetSummary::LocalHousingTransfer => RetOrigin::LocalHousingTransfer,
        RetSummary::ParamRow {
            displaced: false, ..
        } => RetOrigin::ParamRowAttached,
        RetSummary::ParamRow {
            displaced: true, ..
        } => RetOrigin::ParamRowDisplaced,
        RetSummary::Mixed => RetOrigin::Mixed,
    }
}

fn dominates(store_path: &[u32], return_path: &[u32]) -> bool {
    store_path.len() <= return_path.len()
        && store_path
            .iter()
            .zip(return_path.iter())
            .all(|(a, b)| a == b)
}

fn const_key(key: &Expr) -> Option<i64> {
    match key {
        Expr::Integer { value, .. } => Some(*value),
        _ => None,
    }
}
