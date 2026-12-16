// Card N4: the structured `PointKey` CFG builder — the program-order
// layer the node identity's law points to ("program order is the
// CFG's, not the counter's"). Every edge here is derived from the
// statement walk of one instance's body — branch arms, loop backedges,
// `break`/`return` diversions, and the desugared tuple's store order
// ride the AST's own statement sequence: explicit edges, never id
// order (F2 — mint order is deterministic parse order, and the
// desugar's store wrappers, its value temps and its reverse target
// order all conspire to make id order a lie about execution).
//
// The builder interns the points in the instance's `OwnArena` (N3's
// substrate) and hands back the immutable edge map — fixpoint hygiene:
// ids and edges are frozen at construction, the later fixpoint's
// mutable lattice states live in `Vec`s indexed by `PointId`.
//
// Scope discipline: the builder walks ONLY the instance's own body
// statements. A nested `Expr::Function` is another instance's
// territory (one instance per call-site expansion — `expand_call`
// clones the body into every minted instance), so the walk treats
// function expressions as atoms and never descends into them. ROOT's
// `InstanceInfo::body` is empty by construction, so the caller
// supplies the main chunk's statements for it.
//
// Diversion edges match the death sweep's keying: a `break` jumps
// straight to the innermost loop's exit and a `return` straight to the
// enclosing body's exit, exactly because the facts key those paths'
// frees at the diverting statement itself (`break_path_frees` /
// `ret_path_frees`), not at the skipped arm exits. The structured
// arm exits stay on the FALL-THROUGH paths, where
// `do_exit_frees`/`arm_do_exit_frees` key their frees.

use super::own::{ArmTag, OwnArena, OwnUniverse, PointId, PointKey};
use crate::ast::{NodeId, Stmt};
use crate::shape::facts::{InstanceId, InstanceInfo};
use std::collections::{BTreeMap, BTreeSet};

/// One instance's structured CFG: the entry and exit `PointId`s plus
/// the explicit edge map. Immutable once built (the fixpoint-hygiene
/// note on `OwnArena`).
///
/// Card O1 adds the solver's view beside the same edges — zero edge
/// changes, so the N4 pins keep their word: `preds` is the exact
/// inverse of `edges`, `rpo` is the reverse postorder of the points
/// REACHABLE from the entry (an `ArmExit` whose arm always diverted
/// has zero inbound edges and is absent from it — the phantom join
/// never enters a fixpoint), and `loop_headers` names the targets of
/// the DFS spanning tree's backedges. All three are derived once here
/// and frozen with the edges.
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
    /// The point control enters at (`RootEntry` or `FnEntry`).
    pub fn entry(&self) -> PointId {
        self.entry
    }

    /// The point every fall-through and every diversion ends at
    /// (`RootExit` or `FnExit`).
    pub fn exit(&self) -> PointId {
        self.exit
    }

    /// The point's explicit successors, in ascending `PointId` order —
    /// deterministic by construction. Empty for the exit and for a
    /// `break` outside any loop.
    pub fn successors(&self, point: PointId) -> impl Iterator<Item = PointId> + '_ {
        self.edges.get(&point).into_iter().flatten().copied()
    }

    /// The point's explicit predecessors, in ascending `PointId` order —
    /// the exact inverse of `edges` (Card O1). The backward pass walks
    /// this over the reachable order `rpo()` answers, never blindly:
    /// a zero-inbound phantom `ArmExit` stays out of `rpo()`.
    pub fn predecessors(&self, point: PointId) -> impl Iterator<Item = PointId> + '_ {
        self.preds.get(&point).into_iter().flatten().copied()
    }

    /// The reverse postorder of the points reachable from the entry —
    /// the forward pass's iteration order (and, reversed, the backward
    /// pass's). Deterministic: the DFS follows the ascending successor
    /// order the edge sets already answer.
    pub fn rpo(&self) -> &[PointId] {
        &self.rpo
    }

    /// The loop headers — the targets of backedges in the DFS spanning
    /// tree. An allocation minted inside a loop's extent is a summary
    /// allocation: strong updates never apply to it.
    pub fn loop_headers(&self) -> &BTreeSet<PointId> {
        &self.loop_headers
    }

    /// How many explicit edges the CFG carries.
    pub fn edge_count(&self) -> usize {
        self.edges.values().map(BTreeSet::len).sum()
    }
}

/// Derives the solver's view of a finished edge map: the inverse
/// predecessor map, the reachable-only reverse postorder, and the
/// backedge targets. Pure graph work over the frozen edges — no
/// `NodeId` is compared for program order here (program order is the
/// CFG's own).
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

    // Iterative DFS from the entry: postorder for the RPO, the gray
    // set for backedge detection. Successors walk in ascending
    // `PointId` order (the BTreeSet's own), so the order — and with it
    // the whole pass's visit order — is deterministic.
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
                    // A backedge: its target heads a loop.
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

/// Builds ONE instance's CFG: interns the instance's points in
/// `arena`, derives every edge from `body`'s statement walk, and
/// returns the immutable graph. `fn_node` names the body's fn
/// expression — `None` for ROOT, whose entry and exit are the root's.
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

/// Builds every instance's CFG over a prepared universe — the
/// counterpart of `OwnUniverse::for_instances`: the same `instances`
/// map must have seeded the universe, or the build fails loud. ROOT's
/// body is `root_body` (the main chunk's statements); every fn
/// instance walks its own cloned `InstanceInfo::body`. Instance-id
/// order (`BTreeMap`) is the build order — deterministic by
/// construction.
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

/// Where diverted control lands: `exit` is the body's exit point
/// (every `return`'s target), `loop_exit` the innermost enclosing
/// loop's exit point (every `break`'s target, when one is in scope).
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

    /// Walks a linear block from `entry`, linking each statement's
    /// edges in AST order; answers the fall-through point, or `None`
    /// when every path has diverted — later statements of the block
    /// stay interned but unreachable, exactly as the AST wrote them.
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
            // The linear statements: effects between `Before` and
            // `After`, control falls through.
            Stmt::LocalDecl { .. }
            | Stmt::Assignment { .. }
            | Stmt::IndexAssign { .. }
            | Stmt::Print { .. }
            | Stmt::Expr { .. } => {
                let after = self.point(PointKey::After(stmt.id()));
                self.link(before, after);
                Some(after)
            }
            // The diversions: the diverting statement's edge goes
            // straight to the target the facts key its frees at — no
            // arm-exit traversal on the diverted path.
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
            // The loop: `Before` is the head (the condition's first
            // and every re-evaluation), `CondExit` the dispatch. The
            // body's fall-through passes the body's scope exit into
            // the backedge; the false edge leaves; a `break` inside
            // lands on `After`.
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
            // The branch: dispatch at `CondExit`, each arm falls
            // through its typed `ArmExit`, both arm exits join. An
            // arm that diverted contributes no inbound edge to its
            // exit — the exit still joins, as the structure says.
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
            // The block — the desugared for and the desugared tuple
            // both arrive as `Do`: the inner chain's fall-through
            // passes the block's scope exit. The inner statements'
            // sequence IS the execution order (the desugared tuple's
            // store wrappers store in the desugar's own order — the
            // reverse of the target order), so the edges follow the
            // body, never the ids.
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
