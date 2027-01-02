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

#[derive(Clone, Debug)]
pub struct Step4Deferral {
    pub stmt: crate::ast::NodeId,
    pub line: usize,
    pub name: String,
    pub owner: String,
    pub new_ghost: usize,
    pub owner_ghost: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CellClass {
    Unclassified,
    StackLocal,
    BoxedOwner,
    BoxedBorrower,
    Conflicted,
}

impl CellClass {
    pub fn join(a: CellClass, b: CellClass) -> CellClass {
        use CellClass::*;
        match (a, b) {
            (Unclassified, x) => x,
            (x, Unclassified) => x,
            (x, y) if x == y => x,
            _ => Conflicted,
        }
    }

    pub fn of_own_state(own: &OwnState) -> CellClass {
        match own {
            OwnState::Uninit => CellClass::Unclassified,
            OwnState::Owned => CellClass::BoxedOwner,
            OwnState::Borrowed(_) => CellClass::BoxedBorrower,
            OwnState::Moved | OwnState::MaybeMoved => CellClass::Conflicted,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KeepShape {
    Slot,
    Name(String),
    EnvFace { face: BindingKey },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KeepVerdict {
    pub key: BindingKey,
    pub shape: KeepShape,
    pub orphaned: bool,
    pub displaced_allocs: BTreeSet<AllocId>,
}

#[derive(Debug, Default)]
pub struct OwnFacts {
    pub cell_classes: BTreeMap<InstanceId, BTreeMap<BindingKey, CellClass>>,
    pub suppressed_exit_frees: BTreeMap<InstanceId, BTreeMap<PointKey, BTreeSet<BindingKey>>>,
    pub displace_keeps: BTreeMap<InstanceId, BTreeMap<NodeId, Vec<KeepVerdict>>>,
    pub refusals: Vec<Diagnostic>,
    pub suppressed_rebind_releases: BTreeMap<InstanceId, BTreeMap<NodeId, BTreeSet<BindingKey>>>,
    pub summaries: BTreeMap<InstanceId, InstanceSummary>,
    pub exit_states: BTreeMap<InstanceId, BTreeMap<BindingKey, OwnState>>,
    pub exit_allocs: BTreeMap<InstanceId, BTreeMap<BindingKey, BTreeSet<AllocId>>>,
    pub exit_slots: BTreeMap<InstanceId, BTreeMap<(AllocId, SlotLane), SlotVal>>,
    pub displaced_slots: BTreeMap<InstanceId, BTreeSet<(AllocId, SlotLane)>>,
    pub capture_displaced_allocs: BTreeMap<InstanceId, BTreeSet<AllocId>>,
    pub exit_edge_frees: BTreeMap<NodeId, Vec<crate::shape::DoExitFree>>,
}

impl OwnFacts {
    pub fn empty() -> OwnFacts {
        OwnFacts::default()
    }
}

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
                super::own_solve::RetEffect::BorrowOfParamPath { param, lanes } => {
                    let _ = writeln!(
                        out,
                        "    ret borrow-of-param {param} lanes [{}]",
                        lanes.iter().map(render_lane).collect::<Vec<_>>().join(", ")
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
                    super::own_solve::BorrowSource::SlotPath { alloc, lanes } => format!(
                        "slot-path ctor@line {} lanes [{}]",
                        ctor_line(alloc, ctor_lines),
                        lanes.iter().map(render_lane).collect::<Vec<_>>().join(", ")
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
