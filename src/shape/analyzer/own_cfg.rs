// `break`/`return` diversions, and the desugared tuple's store order

use super::own::{ArmTag, OwnArena, OwnUniverse, PointId, PointKey};
use crate::ast::{NodeId, Stmt};
use crate::shape::facts::{InstanceId, InstanceInfo};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone)]
pub struct OwnCfg {
    entry: PointId,
    exit: PointId,
    edges: BTreeMap<PointId, BTreeSet<PointId>>,
    preds: BTreeMap<PointId, BTreeSet<PointId>>,
    rpo: Vec<PointId>,
    loop_headers: BTreeSet<PointId>,
}

impl OwnCfg {
    pub fn entry(&self) -> PointId {
        self.entry
    }

    pub fn exit(&self) -> PointId {
        self.exit
    }

    pub fn successors(&self, point: PointId) -> impl Iterator<Item = PointId> + '_ {
        self.edges.get(&point).into_iter().flatten().copied()
    }

    pub fn predecessors(&self, point: PointId) -> impl Iterator<Item = PointId> + '_ {
        self.preds.get(&point).into_iter().flatten().copied()
    }

    pub fn rpo(&self) -> &[PointId] {
        &self.rpo
    }

    pub fn loop_headers(&self) -> &BTreeSet<PointId> {
        &self.loop_headers
    }

    pub fn edge_count(&self) -> usize {
        self.edges.values().map(BTreeSet::len).sum()
    }
}

fn derive_solver_view(
    entry: PointId,
    edges: &BTreeMap<PointId, BTreeSet<PointId>>,
) -> (
    BTreeMap<PointId, BTreeSet<PointId>>,
    Vec<PointId>,
    BTreeSet<PointId>,
) {
    let mut preds: BTreeMap<PointId, BTreeSet<PointId>> = BTreeMap::new();
    for (from, tos) in edges {
        for to in tos {
            preds.entry(*to).or_default().insert(*from);
        }
    }

    struct Frame {
        node: PointId,
        succs: Vec<PointId>,
        at: usize,
    }
    let mut postorder: Vec<PointId> = Vec::new();
    let mut seen: BTreeSet<PointId> = BTreeSet::new();
    let mut gray: BTreeSet<PointId> = BTreeSet::new();
    let mut loop_headers: BTreeSet<PointId> = BTreeSet::new();
    let mut stack: Vec<Frame> = Vec::new();
    seen.insert(entry);
    gray.insert(entry);
    let entry_succs: Vec<PointId> = edges
        .get(&entry)
        .map(|s| s.iter().copied().collect())
        .unwrap_or_default();
    stack.push(Frame {
        node: entry,
        succs: entry_succs,
        at: 0,
    });
    while let Some(frame) = stack.last_mut() {
        let next = frame.succs.get(frame.at).copied();
        frame.at += 1;
        match next {
            Some(next) => {
                if gray.contains(&next) {
                    loop_headers.insert(next);
                } else if !seen.contains(&next) {
                    seen.insert(next);
                    gray.insert(next);
                    let succs: Vec<PointId> = edges
                        .get(&next)
                        .map(|s| s.iter().copied().collect())
                        .unwrap_or_default();
                    stack.push(Frame {
                        node: next,
                        succs,
                        at: 0,
                    });
                }
            }
            None => {
                let done = stack.pop().expect("the frame being finished");
                gray.remove(&done.node);
                postorder.push(done.node);
            }
        }
    }
    postorder.reverse();
    (preds, postorder, loop_headers)
}

pub fn build_cfg(arena: &mut OwnArena, fn_node: Option<NodeId>, body: &[Stmt]) -> OwnCfg {
    let (entry_key, exit_key) = match fn_node {
        None => (PointKey::RootEntry, PointKey::RootExit),
        Some(f) => (PointKey::FnEntry(f), PointKey::FnExit(f)),
    };
    let entry = arena.intern_point(entry_key);
    let exit = arena.intern_point(exit_key);
    let mut b = Builder {
        arena,
        edges: BTreeMap::new(),
    };
    let flow = Flow {
        exit,
        loop_exit: None,
    };
    if let Some(end) = b.chain(body, entry, &flow) {
        b.link(end, exit);
    }
    let (preds, rpo, loop_headers) = derive_solver_view(entry, &b.edges);
    OwnCfg {
        entry,
        exit,
        edges: b.edges,
        preds,
        rpo,
        loop_headers,
    }
}

pub fn build_cfgs(
    universe: &mut OwnUniverse,
    instances: &BTreeMap<InstanceId, InstanceInfo>,
    root_body: &[Stmt],
) -> BTreeMap<InstanceId, OwnCfg> {
    let mut cfgs = BTreeMap::new();
    for (id, info) in instances {
        let Some(arena) = universe.arena_mut(*id) else {
            panic!(
                "build_cfgs: instance {} has no arena — the universe must \
                 come from OwnUniverse::for_instances over this same map",
                id.raw()
            );
        };
        let body = match info.fn_node {
            None => root_body,
            Some(_) => &info.body,
        };
        let cfg = build_cfg(arena, info.fn_node, body);
        cfgs.insert(*id, cfg);
    }
    cfgs
}

#[derive(Clone, Copy)]
struct Flow {
    exit: PointId,
    loop_exit: Option<PointId>,
}

struct Builder<'a> {
    arena: &'a mut OwnArena,
    edges: BTreeMap<PointId, BTreeSet<PointId>>,
}

impl Builder<'_> {
    fn point(&mut self, key: PointKey) -> PointId {
        self.arena.intern_point(key)
    }

    fn link(&mut self, from: PointId, to: PointId) {
        self.edges.entry(from).or_default().insert(to);
    }

    fn chain(&mut self, stmts: &[Stmt], entry: PointId, flow: &Flow) -> Option<PointId> {
        let mut cur = Some(entry);
        for stmt in stmts {
            cur = self.stmt(stmt, cur, flow);
        }
        cur
    }

    fn stmt(&mut self, stmt: &Stmt, from: Option<PointId>, flow: &Flow) -> Option<PointId> {
        let before = self.point(PointKey::Before(stmt.id()));
        if let Some(f) = from {
            self.link(f, before);
        }
        match stmt {
            Stmt::LocalDecl { .. }
            | Stmt::Assignment { .. }
            | Stmt::IndexAssign { .. }
            | Stmt::Print { .. }
            | Stmt::Expr { .. } => {
                let after = self.point(PointKey::After(stmt.id()));
                self.link(before, after);
                Some(after)
            }
            Stmt::Return { .. } => {
                let after = self.point(PointKey::After(stmt.id()));
                self.link(before, after);
                self.link(after, flow.exit);
                None
            }
            Stmt::Break { .. } => {
                let after = self.point(PointKey::After(stmt.id()));
                self.link(before, after);
                if let Some(exit) = flow.loop_exit {
                    self.link(after, exit);
                }
                None
            }
            Stmt::While { body, id, .. } => {
                let cond = self.point(PointKey::CondExit(*id));
                self.link(before, cond);
                let body_exit = self.point(PointKey::ArmExit {
                    node: *id,
                    arm: ArmTag::LoopBody,
                });
                let after = self.point(PointKey::After(*id));
                self.link(cond, after);
                let inner = Flow {
                    exit: flow.exit,
                    loop_exit: Some(after),
                };
                if let Some(end) = self.chain(body, cond, &inner) {
                    self.link(end, body_exit);
                }
                self.link(body_exit, before);
                Some(after)
            }
            Stmt::If {
                then_body,
                else_body,
                id,
                ..
            } => {
                let cond = self.point(PointKey::CondExit(*id));
                self.link(before, cond);
                let after = self.point(PointKey::After(*id));
                let then_exit = self.point(PointKey::ArmExit {
                    node: *id,
                    arm: ArmTag::Then,
                });
                let else_exit = self.point(PointKey::ArmExit {
                    node: *id,
                    arm: ArmTag::Else,
                });
                if let Some(end) = self.chain(then_body, cond, flow) {
                    self.link(end, then_exit);
                }
                if let Some(end) = self.chain(else_body, cond, flow) {
                    self.link(end, else_exit);
                }
                self.link(then_exit, after);
                self.link(else_exit, after);
                Some(after)
            }
            Stmt::Do { body, id, .. } => {
                let block_exit = self.point(PointKey::ArmExit {
                    node: *id,
                    arm: ArmTag::DoBlock,
                });
                let after = self.point(PointKey::After(*id));
                if let Some(end) = self.chain(body, before, flow) {
                    self.link(end, block_exit);
                }
                self.link(block_exit, after);
                Some(after)
            }
        }
    }
}
