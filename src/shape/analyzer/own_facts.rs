// Card O1: the builder's transport — the typed `OwnFacts` that rides
// `Analyzed` beside `ShapeFacts` (Q-5's ruling: `ShapeFacts` may not
// host the pass's typed keys, so the verdicts travel in their own
// struct), plus the R8 source-anchored `--dump-own` renderer.
//
// The five transport fields Gemini ruled carry the lowerer-facing
// verdicts from O2 on; O1 fills the observation windows (the
// summaries, the exit states, the exit points-to) and leaves the
// reconciliation fields empty — the lowerer is untouched this card.
//
// R8: no raw id reaches the dump. Every key prints source-anchored:
// a binding as `bind(name, depth, gen)`, an allocation as
// `ctor@line N` (the line `ctor_lines` already carries), a point as
// its `PointKey` spelled at its node's line, an instance as `root`
// or `call@line N`. `line_of`'s invariant is respected by
// construction: every node the renderer names was collected from the
// AST the builder walked.

use super::BindingKey;
use super::own::{AllocId, PointKey, SlotLane};
use super::own_solve::{InstanceSummary, OwnState, SlotVal};
use crate::ast::{Expr, NodeId, Stmt};
use crate::diag::Diagnostic;
use crate::shape::facts::InstanceId;
use crate::visit::{Visitor, walk_stmts};
use std::collections::{BTreeMap, BTreeSet};
use std::convert::Infallible;
use std::fmt::Write as _;

/// The owner/borrower classification of a captured cell — the
/// verdict that replaces the lowerer's syntactic
/// `matches!(expr, TableCtor)` (Gemini Finding 3), derived from the
/// cell's actual ownership state at the capture point.
/// O7: the Step-4 deferral — the would-be `check_row_ownership`
/// refusal the walk recorded instead of rendering (the single-owner
/// pair, the statement anchor, and the two ghost identities). The
/// builder adjudicates: the solve's displacement evidence (a recorded
/// store displaced the owner's row before the re-read) retracts the
/// face — the re-read names the store's fresh occupant, a disjoint
/// row — and the upheld faces render the walk-era wording
/// byte-identically through reconcile.
#[derive(Clone, Debug)]
pub struct Step4Deferral {
    pub stmt: crate::ast::NodeId,
    pub line: usize,
    pub name: String,
    pub owner: String,
    pub new_ghost: usize,
    pub owner_ghost: usize,
}

/// The owner/borrower classification of a captured cell — the
/// verdict that replaces the lowerer's syntactic
/// `matches!(expr, TableCtor)` (Gemini Finding 3), derived from the
/// cell's actual ownership state at the capture point.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CellClass {
    /// The capture was never seen converged (an empty join).
    Unclassified,
    /// A body-local binding (no capture recorded).
    StackLocal,
    /// Captured while `Owned` — the closure's cell owns the row.
    BoxedOwner,
    /// Captured while `Borrowed` — the outer owner frees the row.
    BoxedBorrower,
    /// Both faces joined into one capture — fail loud from O2 on.
    Conflicted,
}

impl CellClass {
    /// The monotone join across re-solves and parallel captures.
    pub fn join(a: CellClass, b: CellClass) -> CellClass {
        use CellClass::*;
        match (a, b) {
            (Unclassified, x) => x,
            (x, Unclassified) => x,
            (x, y) if x == y => x,
            _ => Conflicted,
        }
    }

    /// The class a captured cell's own state names.
    pub fn of_own_state(own: &OwnState) -> CellClass {
        match own {
            OwnState::Uninit => CellClass::Unclassified,
            OwnState::Owned => CellClass::BoxedOwner,
            OwnState::Borrowed(_) => CellClass::BoxedBorrower,
            OwnState::Moved | OwnState::MaybeMoved => CellClass::Conflicted,
        }
    }
}

/// The keep shape a derived displacement would lower to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KeepShape {
    /// The boxed carrier's keep: the row sits in the env-box slot 0,
    /// and the lowerer unboxes it (`read_var_key` already loads the
    /// row register). The legacy `Keep::Slot` — the store's own-lane
    /// occupant keep — retired with the planner that minted it.
    Slot,
    /// `Keep::Name` — a named borrower's register is passed as the
    /// store's keep.
    Name(String),
    /// Card P3e: the escaped closure's env face — the borrower rides
    /// the CLOSURE binding's env box (the str-key face entry), not
    /// the storing frame's scope stack. `face` is the captured
    /// borrower's creator-side key: the same `(depth, name)`
    /// coordinate the env face entries and the deferred box registry
    /// key on, so the lowerer resolves the box without any new
    /// fact family (N3: `BindingKey` all the way down).
    EnvFace { face: BindingKey },
}

/// One derived keep: where it would lower and what it keeps.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KeepVerdict {
    /// The borrower's exact binding — the lowerer resolves it by
    /// `(decl_depth, name, generation)` across the active scope stack,
    /// so a callee's shadowing local cannot grab the wrong register.
    pub key: BindingKey,
    pub shape: KeepShape,
    /// Card P2c: the borrower held ONLY rows this store displaced —
    /// the kept row left its housing with this store, so (the
    /// compile-accepted language refusing a surviving second housing)
    /// the returning channel is its last claimant and its single free
    /// may ride the rematched death unconditionally. A borrower still
    /// holding a row the store did not displace keeps a living co-owner
    /// somewhere (the flow-joined mixed-housing faces) and stays on the
    /// conditional detached free.
    pub orphaned: bool,
    /// Card P2c: the allocs of those displaced rows — the lowerer's
    /// return-edge test (the row's origin must sit inside a dying
    /// housing's cell tree on THIS edge) converts them through
    /// `site_index()` there; a store the taken arm owns may not execute
    /// on the untaken path, so the origin's presence in a dying
    /// housing's sweep is what makes the orphan claim runtime-true.
    pub displaced_allocs: BTreeSet<AllocId>,
}

/// The builder's typed verdict transport.
#[derive(Debug, Default)]
pub struct OwnFacts {
    /// Authoritative owner/borrower classification per
    /// `(InstanceId, BindingKey)` — replaces the lowerer's syntactic
    /// classification from O2 on.
    pub cell_classes: BTreeMap<InstanceId, BTreeMap<BindingKey, CellClass>>,
    /// Per-instance exit frees explicitly suppressed (O2 lights this
    /// for the alias-of-upvalue class).
    pub suppressed_exit_frees: BTreeMap<InstanceId, BTreeMap<PointKey, BTreeSet<BindingKey>>>,
    /// Verified displacement keeps (O3 lights this).
    pub displace_keeps: BTreeMap<InstanceId, BTreeMap<NodeId, Vec<KeepVerdict>>>,
    /// Compile-time refusals the builder derived (O2+; O1 emits
    /// none — behavior stays byte-identical). Two classes land here:
    /// a captured cell whose lifetime join is `Conflicted`, and a
    /// scope exit where a binding's state is `MaybeMoved` with an
    /// upvalue alias on some reaching path — fail loud, forecloses
    /// both the silent double-free and the silent leak.
    pub refusals: Vec<Diagnostic>,
    /// The C-1 rebind-release suppressions: the rebind grant's
    /// displaced-carrier free is wrong exactly across the capture
    /// boundary (the walk inside the closure cannot see the creator's
    /// continued ownership). Per instance, per rebind statement, the
    /// carrier keys whose pre-rebind state borrows an upvalue. The
    /// lowerer consults this at the rebind sites; keyed apart from
    /// `suppressed_exit_frees` (a rebind point is not a scope exit).
    pub suppressed_rebind_releases: BTreeMap<InstanceId, BTreeMap<NodeId, BTreeSet<BindingKey>>>,
    // --- the O1 observation windows (the pins' surface; the
    // lowerer reads none of these this card) ---
    /// Per instance: the summary its body joins into.
    pub summaries: BTreeMap<InstanceId, InstanceSummary>,
    /// Per instance, per binding key: the own state at the exit.
    pub exit_states: BTreeMap<InstanceId, BTreeMap<BindingKey, OwnState>>,
    /// Per instance, per binding key: the rows the binding points to
    /// at the exit.
    pub exit_allocs: BTreeMap<InstanceId, BTreeMap<BindingKey, BTreeSet<AllocId>>>,
    /// O2's observation window for the still-housed predicate: the
    /// exit states' slot views (`displaced_by` and the slots' allocs
    /// at the instance's exit). Never rendered — no raw ids anywhere.
    pub exit_slots: BTreeMap<InstanceId, BTreeMap<(AllocId, SlotLane), SlotVal>>,
    /// O2 (C-6): per instance, every slot a store displaced — the
    /// durable displacement record (a later strong replace resets the
    /// slot's `displaced_by`; the routed entry seeds never set it).
    pub displaced_slots: BTreeMap<InstanceId, BTreeSet<(AllocId, SlotLane)>>,
    /// O2 (C-6): per instance, the rows a CAPTURED cell's overwrite
    /// displaced (routed home from the callee instances) — a borrower
    /// whose housing rode them is no longer housed.
    pub capture_displaced_allocs: BTreeMap<InstanceId, BTreeSet<AllocId>>,
    /// O5: the exit-edge frees — the derived verdicts the arbitration
    /// accepted, keyed by their edge statement (the merged map the
    /// lowerer renders; `mod.rs` copies it onto `ShapeFacts`).
    pub exit_edge_frees: BTreeMap<NodeId, Vec<crate::shape::DoExitFree>>,
}

impl OwnFacts {
    /// The empty facts — the gated-off path's answer (the builder
    /// never ran: no checker, no diagnostics-free walk).
    pub fn empty() -> OwnFacts {
        OwnFacts::default()
    }
}

// ---------------------------------------------------------------------------
// the --dump-own renderer (R8: source-anchored keys only)
// ---------------------------------------------------------------------------

/// The node → line index the renderer prints from — the same
/// collection rule `--dump-shape`'s `line_of` uses (statements their
/// own line; expressions the enclosing statement's; constructors
/// their own), so a builder dump can never name a node the AST does
/// not carry.
pub(crate) fn line_index(ast: &[Stmt]) -> BTreeMap<NodeId, u32> {
    struct Collector<'a> {
        lines: &'a mut BTreeMap<NodeId, u32>,
        current: u32,
    }
    impl Visitor for Collector<'_> {
        type Break = Infallible;
        fn enter_stmt(&mut self, stmt: &Stmt) -> Result<(), Infallible> {
            self.current = stmt.loc().line;
            self.lines.insert(stmt.id(), stmt.loc().line);
            Ok(())
        }
        fn enter_expr(&mut self, expr: &Expr) -> Result<(), Infallible> {
            let line = match expr {
                Expr::TableCtor { line, .. } => *line,
                _ => self.current,
            };
            self.lines.insert(expr.id(), line);
            Ok(())
        }
    }
    let mut lines = BTreeMap::new();
    let mut v = Collector {
        lines: &mut lines,
        current: 0,
    };
    let _ = walk_stmts(&mut v, ast);
    lines
}

/// Renders the builder's facts, source-anchored. Every instance is
/// `root` or `call@line N`; every binding `bind(name, depth, gen)`;
/// every allocation `ctor@line N`; no raw id appears anywhere.
pub fn render_own(
    facts: &OwnFacts,
    ast: &[Stmt],
    ctor_lines: &[usize],
    instances: &BTreeMap<InstanceId, crate::shape::facts::InstanceInfo>,
) -> String {
    let lines = line_index(ast);
    let line_of = |id: NodeId| -> u32 { lines.get(&id).copied().unwrap_or(0) };
    let mut out = String::new();
    let _ = writeln!(out, "own facts: {} instances", facts.summaries.len());

    let mut order: Vec<&InstanceId> = facts.summaries.keys().collect();
    order.sort();
    for instance in order {
        let head = match instances.get(instance).and_then(|info| info.call) {
            None => "instance root".to_string(),
            Some(call) => format!("instance call @line {}", line_of(call)),
        };
        let _ = writeln!(out, "{head}");

        if let Some(classes) = facts.cell_classes.get(instance) {
            let _ = writeln!(out, "  captures:");
            for (key, class) in classes {
                let _ = writeln!(out, "    {} {:?}", render_key(key), class);
            }
        }
        if let Some(summary) = facts.summaries.get(instance) {
            let _ = writeln!(out, "  summary:");
            for (i, effect) in summary.param_effects.iter().enumerate() {
                for moved in &effect.moved {
                    let into = match (moved.into_param, &moved.into_lane) {
                        (Some(p), Some(lane)) => {
                            format!("param {p} lane {}", render_lane(lane))
                        }
                        (Some(p), None) => format!("param {p} (dynamic lane)"),
                        (None, Some(lane)) => format!("local lane {}", render_lane(lane)),
                        (None, None) => "a local (dynamic lane)".to_string(),
                    };
                    let _ = writeln!(out, "    param {i} moved into {into}");
                }
                for site in &effect.displaced {
                    let _ = writeln!(
                        out,
                        "    param {i} displaced @line {} lane {}{}{}",
                        line_of(site.stmt),
                        render_lane(&site.lane),
                        if site.strong { " strong" } else { " weak" },
                        if site.includes_fresh_unborrowed {
                            " fresh-unborrowed"
                        } else {
                            ""
                        },
                    );
                }
            }
            for (key, sites) in &summary.upval_effects {
                for site in sites {
                    let _ = writeln!(
                        out,
                        "    upval {} displaced @line {} lane {}{}",
                        render_key(key),
                        line_of(site.stmt),
                        render_lane(&site.lane),
                        if site.strong { " strong" } else { " weak" },
                    );
                }
            }
            match &summary.ret {
                super::own_solve::RetEffect::NonTable => {}
                super::own_solve::RetEffect::Unknown => {
                    let _ = writeln!(out, "    ret unknown");
                }
                super::own_solve::RetEffect::Fresh(_) => {
                    let _ = writeln!(out, "    ret fresh");
                }
                super::own_solve::RetEffect::AliasOfParam(p) => {
                    let _ = writeln!(out, "    ret alias-of-param {p}");
                }
                super::own_solve::RetEffect::AliasOfUpval(key) => {
                    let _ = writeln!(out, "    ret alias-of-upval {}", render_key(key));
                }
                super::own_solve::RetEffect::BorrowOfParamSlot { param, lane } => {
                    let _ = writeln!(
                        out,
                        "    ret borrow-of-param {param} lane {}",
                        render_lane(lane)
                    );
                }
            }
        }
        if let Some(states) = facts.exit_states.get(instance) {
            let _ = writeln!(out, "  exit states:");
            for (key, own) in states {
                let _ = writeln!(
                    out,
                    "    {} {}",
                    render_key(key),
                    render_own_state(own, ctor_lines)
                );
            }
        }
        if let Some(allocs) = facts.exit_allocs.get(instance) {
            let _ = writeln!(out, "  exit allocs:");
            for (key, set) in allocs {
                let list = set
                    .iter()
                    .map(|a| format!("ctor@line {}", ctor_line(a, ctor_lines)))
                    .collect::<Vec<_>>()
                    .join(" ");
                let _ = writeln!(out, "    {} {list}", render_key(key));
            }
        }
        if let Some(suppressed) = facts.suppressed_exit_frees.get(instance)
            && !suppressed.is_empty()
        {
            let _ = writeln!(out, "  suppressed exit frees:");
            for (point, keys) in suppressed {
                let _ = writeln!(
                    out,
                    "    {} {}",
                    render_point(point, &line_of),
                    keys.iter().map(render_key).collect::<Vec<_>>().join(" ")
                );
            }
        }
        if let Some(rebinds) = facts.suppressed_rebind_releases.get(instance)
            && !rebinds.is_empty()
        {
            let _ = writeln!(out, "  suppressed rebind releases:");
            for (stmt, keys) in rebinds {
                let _ = writeln!(
                    out,
                    "    @line {} {}",
                    line_of(*stmt),
                    keys.iter().map(render_key).collect::<Vec<_>>().join(" ")
                );
            }
        }
        if let Some(keeps) = facts.displace_keeps.get(instance)
            && !keeps.is_empty()
        {
            let _ = writeln!(out, "  displace keeps:");
            for (stmt, verdicts) in keeps {
                for verdict in verdicts {
                    let shape = match &verdict.shape {
                        KeepShape::Slot => "slot".to_string(),
                        KeepShape::Name(_) => "name".to_string(),
                        // Card P3e: the escape-direction keep renders
                        // both ends source-anchored (R8: the closure
                        // binding rides `verdict.key`, the captured
                        // borrower rides the face key — zero raw ids).
                        KeepShape::EnvFace { face } => {
                            format!("env-face {}", render_key(face))
                        }
                    };
                    let _ = writeln!(
                        out,
                        "    @line {} keep {} {}",
                        line_of(*stmt),
                        render_key(&verdict.key),
                        shape
                    );
                }
            }
        }
        if !facts.refusals.is_empty() {
            let _ = writeln!(out, "  refusals: {}", facts.refusals.len());
        }
    }
    out
}

fn ctor_line(alloc: &AllocId, ctor_lines: &[usize]) -> usize {
    ctor_lines.get(alloc.site_index()).copied().unwrap_or(0)
}

fn render_key(key: &BindingKey) -> String {
    format!("bind({}, {}, {})", key.name, key.depth, key.generation)
}

fn render_lane(lane: &SlotLane) -> String {
    match lane {
        SlotLane::ConstInt(v) => format!("int {v}"),
        SlotLane::ConstStr(s) => format!("str {s:?}"),
        SlotLane::Dyn(crate::shape::facts::KeyLane::Int) => "dyn int".to_string(),
        SlotLane::Dyn(crate::shape::facts::KeyLane::Str) => "dyn str".to_string(),
    }
}

fn render_own_state(own: &OwnState, ctor_lines: &[usize]) -> String {
    match own {
        OwnState::Uninit => "uninit".to_string(),
        OwnState::Owned => "owned".to_string(),
        OwnState::Moved => "moved".to_string(),
        OwnState::MaybeMoved => "maybe-moved".to_string(),
        OwnState::Borrowed(sources) => {
            let list = sources
                .iter()
                .map(|s| match s {
                    super::own_solve::BorrowSource::Slot { alloc, lane } => format!(
                        "slot ctor@line {} lane {}",
                        ctor_line(alloc, ctor_lines),
                        render_lane(lane)
                    ),
                    super::own_solve::BorrowSource::Upval { key, .. } => {
                        format!("upval {}", render_key(key))
                    }
                    super::own_solve::BorrowSource::Param(p) => format!("param {p}"),
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!("borrowed [{list}]")
        }
    }
}

fn render_point(point: &PointKey, line_of: &impl Fn(NodeId) -> u32) -> String {
    match point {
        PointKey::RootEntry => "root-entry".to_string(),
        PointKey::RootExit => "root-exit".to_string(),
        PointKey::FnEntry(f) => format!("fn-entry @line {}", line_of(*f)),
        PointKey::FnExit(f) => format!("fn-exit @line {}", line_of(*f)),
        PointKey::Before(s) => format!("before @line {}", line_of(*s)),
        PointKey::After(s) => format!("after @line {}", line_of(*s)),
        PointKey::CondExit(s) => format!("cond-exit @line {}", line_of(*s)),
        PointKey::ArmExit { node, arm } => {
            format!("arm-exit @line {} {:?}", line_of(*node), arm)
        }
    }
}
