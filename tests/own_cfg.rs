//! Card N4's pins: the structured `PointKey` CFG builder
//! (`alm::shape::own_cfg`). Every edge is derived from the statement
//! walk of the instance's own body — the ROOT chain follows the AST's
//! statement sequence (and the desugared tuple's stores execute in
//! the desugar's own order, the reverse of the target order: F2's
//! explicit-edges law), branches dispatch through `CondExit` and join
//! through the typed `ArmExit`s, loops carry the backedge through the
//! body's scope exit while a `break` diverts straight to the loop
//! exit (the death sweep's keying), returns divert straight to the
//! body's exit, and the `ArmTag::to_u8` converter carries N1 Ruling
//! A's recorded encoding for the `(NodeId, u8)` fact families. One
//! body expanded at two call sites builds two instances whose CFGs
//! are identical at the key level.

use alm::ast::{NodeId, Stmt};
use alm::pipeline;
use alm::shape::InstanceId;
use alm::shape::own::{ArmTag, OwnArena, OwnUniverse, PointId, PointKey};
use alm::shape::own_cfg::{OwnCfg, build_cfgs};
use alm::source::SourceFile;
use alm::surface::Surface;
use std::collections::{BTreeSet, VecDeque};

/// The statement ids of `stmts` in AST order, descending into the
/// structured bodies (the order the builder's chain must reproduce).
fn stmt_order(stmts: &[Stmt], out: &mut Vec<NodeId>) {
    for s in stmts {
        out.push(s.id());
        match s {
            Stmt::Do { body, .. } | Stmt::While { body, .. } => stmt_order(body, out),
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                stmt_order(then_body, out);
                stmt_order(else_body, out);
            }
            _ => {}
        }
    }
}

/// Walks a straight-line CFG from the entry, asserting exactly one
/// successor at every step, and answers the point keys in order.
fn linear_chain(cfg: &OwnCfg, arena: &OwnArena) -> Vec<PointKey> {
    let mut keys = Vec::new();
    let mut cur = cfg.entry();
    for _step in 0..10_000 {
        keys.push(*arena.point_key(cur));
        if cur == cfg.exit() {
            return keys;
        }
        let mut succ = cfg.successors(cur);
        let next = succ.next().expect("the straight-line chain continues");
        assert!(
            succ.next().is_none(),
            "the straight-line chain branches at {:?}",
            arena.point_key(cur)
        );
        cur = next;
    }
    panic!("the chain never reached its exit");
}

/// Collects the CFG's edges as KEY-level pairs (reachable from the
/// entry) — the per-instance shape, independent of each arena's own
/// numbering.
fn key_edges(cfg: &OwnCfg, arena: &OwnArena) -> BTreeSet<(PointKey, PointKey)> {
    let mut seen = BTreeSet::new();
    let mut out = BTreeSet::new();
    let mut queue = VecDeque::new();
    queue.push_back(cfg.entry());
    seen.insert(cfg.entry());
    while let Some(p) = queue.pop_front() {
        for s in cfg.successors(p) {
            out.insert((*arena.point_key(p), *arena.point_key(s)));
            if seen.insert(s) {
                queue.push_back(s);
            }
        }
    }
    out
}

#[test]
fn root_chain_follows_the_statement_walk() {
    // The swap: targets x then y, but the desugar's store wrappers
    // store y first — the chain must follow the BODY (the execution
    // order), never the target order and never the ids.
    let src = SourceFile::new(
        "swap.lua",
        "local x = 1\nlocal y = 2\nx, y = y, x\nprint(x, y)\n",
    );
    let out = pipeline::analyze_stage(&src, &Surface::default(), None, true, true)
        .expect("the program analyzes clean");
    let mut universe = OwnUniverse::for_instances(&out.facts.instances);
    let cfgs = build_cfgs(&mut universe, &out.facts.instances, &out.ast);
    let root_cfg = cfgs.get(&InstanceId::ROOT).expect("ROOT has its CFG");
    let arena = universe
        .arena(InstanceId::ROOT)
        .expect("ROOT has its arena");

    // The entry and exit are the root's, and the fall-through chain
    // from the entry reaches the exit.
    let chain = linear_chain(root_cfg, arena);
    assert!(
        matches!(chain[0], PointKey::RootEntry),
        "ROOT enters at RootEntry"
    );
    assert!(
        matches!(*chain.last().expect("non-empty"), PointKey::RootExit),
        "ROOT exits at RootExit"
    );

    // The chain's Before points are the AST's statements in AST order
    // — the Do's inner statements included, in the body's own
    // sequence.
    let mut ast_ids = Vec::new();
    stmt_order(&out.ast, &mut ast_ids);
    let chain_befores: Vec<NodeId> = chain
        .iter()
        .filter_map(|k| match k {
            PointKey::Before(id) => Some(*id),
            _ => None,
        })
        .collect();
    assert_eq!(
        chain_befores, ast_ids,
        "the chain's Before points follow the statement walk"
    );

    // F2's punchline: the desugared tuple's stores execute in the
    // desugar's own order — the SECOND target's store first.
    let tuple_do = out
        .ast
        .iter()
        .find_map(|s| match s {
            Stmt::Do { body, .. } => match &body[0] {
                Stmt::LocalDecl { names, .. } if names.iter().any(|n| n.starts_with("tuple$t")) => {
                    Some(body)
                }
                _ => None,
            },
            _ => None,
        })
        .expect("the swap desugars to the tuple Do");
    let (first_store, second_store) = match (&tuple_do[1], &tuple_do[2]) {
        (Stmt::Assignment { name, .. }, Stmt::Assignment { name: n2, .. }) => (name, n2),
        _ => panic!("the tuple Do's stores are the desugar's two assignments"),
    };
    assert_eq!(
        first_store, "y",
        "the desugar emits the second target's store first"
    );
    assert_eq!(second_store, "x", "the first target's store trails");
    let pos = |id: NodeId| {
        chain_befores
            .iter()
            .position(|b| *b == id)
            .expect("both stores ride the chain")
    };
    assert!(
        pos(tuple_do[1].id()) < pos(tuple_do[2].id()),
        "the chain stores in the desugar's order: y before x"
    );
}

#[test]
fn branch_cfg_dispatches_through_typed_arm_exits() {
    let src = SourceFile::new(
        "branch.lua",
        "local c = 1\nif c == 1 then\nprint(\"a\")\nelse\nprint(\"b\")\nend\nprint(\"c\")\n",
    );
    let out = pipeline::analyze_stage(&src, &Surface::default(), None, true, true)
        .expect("the program analyzes clean");
    let mut universe = OwnUniverse::for_instances(&out.facts.instances);
    let cfgs = build_cfgs(&mut universe, &out.facts.instances, &out.ast);
    let cfg = cfgs.get(&InstanceId::ROOT).expect("ROOT has its CFG");

    let mut ast_ids = Vec::new();
    stmt_order(&out.ast, &mut ast_ids);
    let (decl, if_stmt, then_print, else_print, tail_print) =
        (ast_ids[0], ast_ids[1], ast_ids[2], ast_ids[3], ast_ids[4]);

    // Every point the assertions name, interned up front (idempotent
    // — the builder already interned them).
    let arena = universe.arena_mut(InstanceId::ROOT).expect("ROOT's arena");
    let before_if = arena.intern_point(PointKey::Before(if_stmt));
    let cond_if = arena.intern_point(PointKey::CondExit(if_stmt));
    let after_then_print = arena.intern_point(PointKey::After(then_print));
    let after_else_print = arena.intern_point(PointKey::After(else_print));
    let then_exit = arena.intern_point(PointKey::ArmExit {
        node: if_stmt,
        arm: ArmTag::Then,
    });
    let else_exit = arena.intern_point(PointKey::ArmExit {
        node: if_stmt,
        arm: ArmTag::Else,
    });
    let after_if = arena.intern_point(PointKey::After(if_stmt));
    let after_decl = arena.intern_point(PointKey::After(decl));
    let arena = &*arena;
    let succ = |p: PointId| -> BTreeSet<PointKey> {
        cfg.successors(p).map(|s| *arena.point_key(s)).collect()
    };

    // The dispatch: Before → CondExit, then both arms hang off the
    // CondExit (explicit edges both ways, never id order).
    assert_eq!(
        succ(before_if),
        BTreeSet::from([PointKey::CondExit(if_stmt)]),
        "the condition evaluates between Before and the dispatch"
    );
    assert_eq!(
        succ(cond_if),
        BTreeSet::from([PointKey::Before(then_print), PointKey::Before(else_print)]),
        "both arms are the dispatch's explicit successors"
    );

    // Each arm falls through its own typed ArmExit, and both join.
    assert_eq!(
        succ(after_then_print),
        BTreeSet::from([PointKey::ArmExit {
            node: if_stmt,
            arm: ArmTag::Then
        }]),
        "the then arm exits through Then"
    );
    assert_eq!(
        succ(after_else_print),
        BTreeSet::from([PointKey::ArmExit {
            node: if_stmt,
            arm: ArmTag::Else
        }]),
        "the else arm exits through Else"
    );
    assert_eq!(
        succ(then_exit),
        succ(else_exit),
        "both arm exits join at the same point"
    );
    assert_eq!(
        succ(then_exit),
        BTreeSet::from([PointKey::After(if_stmt)]),
        "the join is the If's After"
    );
    assert_eq!(
        succ(after_if),
        BTreeSet::from([PointKey::Before(tail_print)]),
        "control leaves the If into the tail"
    );

    // The decl before the If still chains linearly.
    assert_eq!(
        succ(after_decl),
        BTreeSet::from([PointKey::Before(if_stmt)]),
        "the block chains into the If"
    );
}

#[test]
fn loop_cfg_backedges_and_break_exits() {
    let src = SourceFile::new(
        "loop.lua",
        "local i = 0\nwhile i < 3 do\nif i == 1 then\nbreak\nend\ni = i + 1\nend\nprint(i)\n",
    );
    let out = pipeline::analyze_stage(&src, &Surface::default(), None, true, true)
        .expect("the program analyzes clean");
    let mut universe = OwnUniverse::for_instances(&out.facts.instances);
    let cfgs = build_cfgs(&mut universe, &out.facts.instances, &out.ast);
    let cfg = cfgs.get(&InstanceId::ROOT).expect("ROOT has its CFG");

    let mut ast_ids = Vec::new();
    stmt_order(&out.ast, &mut ast_ids);
    let (while_stmt, if_stmt, break_stmt, incr_stmt) =
        (ast_ids[1], ast_ids[2], ast_ids[3], ast_ids[4]);

    let arena = universe.arena_mut(InstanceId::ROOT).expect("ROOT's arena");
    let before_while = arena.intern_point(PointKey::Before(while_stmt));
    let cond_while = arena.intern_point(PointKey::CondExit(while_stmt));
    let body_exit = arena.intern_point(PointKey::ArmExit {
        node: while_stmt,
        arm: ArmTag::LoopBody,
    });
    let after_incr = arena.intern_point(PointKey::After(incr_stmt));
    let cond_if = arena.intern_point(PointKey::CondExit(if_stmt));
    let after_break = arena.intern_point(PointKey::After(break_stmt));
    let then_exit = arena.intern_point(PointKey::ArmExit {
        node: if_stmt,
        arm: ArmTag::Then,
    });
    let else_exit = arena.intern_point(PointKey::ArmExit {
        node: if_stmt,
        arm: ArmTag::Else,
    });
    let after_if = arena.intern_point(PointKey::After(if_stmt));
    let arena = &*arena;
    let succ = |p: PointId| -> BTreeSet<PointKey> {
        cfg.successors(p).map(|s| *arena.point_key(s)).collect()
    };

    // The head dispatches; the false edge leaves the loop.
    assert_eq!(
        succ(before_while),
        BTreeSet::from([PointKey::CondExit(while_stmt)]),
        "the loop head evaluates the condition"
    );
    assert!(
        succ(cond_while).contains(&PointKey::After(while_stmt)),
        "the false edge leaves the loop"
    );

    // The backedge runs through the body's typed scope exit.
    assert_eq!(
        succ(after_incr),
        BTreeSet::from([PointKey::ArmExit {
            node: while_stmt,
            arm: ArmTag::LoopBody
        }]),
        "the body's fall-through passes the body's scope exit"
    );
    assert_eq!(
        succ(body_exit),
        BTreeSet::from([PointKey::Before(while_stmt)]),
        "the backedge returns to the head"
    );

    // The break diverts STRAIGHT to the loop exit — the death sweep's
    // keying (break_path_frees key at the break, not the skipped arm
    // exits). The then arm ends in the break, so its own ArmExit has
    // no inbound fall-through; it still joins, as the structure says.
    assert_eq!(
        succ(after_break),
        BTreeSet::from([PointKey::After(while_stmt)]),
        "the break lands on the loop exit directly"
    );
    assert_eq!(
        succ(cond_if),
        BTreeSet::from([
            PointKey::Before(break_stmt),
            PointKey::ArmExit {
                node: if_stmt,
                arm: ArmTag::Else
            }
        ]),
        "the then arm holds the break; the empty else exits directly"
    );
    assert_eq!(
        succ(then_exit),
        BTreeSet::from([PointKey::After(if_stmt)]),
        "the diverted arm's exit still joins"
    );
    assert_eq!(
        succ(else_exit),
        BTreeSet::from([PointKey::After(if_stmt)]),
        "the empty else's exit joins too"
    );
    assert_eq!(
        succ(after_if),
        BTreeSet::from([PointKey::Before(incr_stmt)]),
        "the non-break path continues the body"
    );
}

#[test]
fn return_diverts_to_the_body_exit() {
    let src = SourceFile::new(
        "ret.lua",
        "function f(a)\nif a == 0 then\nreturn 1\nend\nreturn 2\nend\nlocal r = f(0)\nprint(r)\n",
    );
    let out = pipeline::analyze_stage(&src, &Surface::default(), None, true, true)
        .expect("the program analyzes clean");
    let mut universe = OwnUniverse::for_instances(&out.facts.instances);
    let cfgs = build_cfgs(&mut universe, &out.facts.instances, &out.ast);

    let (inst_id, inst) = out
        .facts
        .instances
        .iter()
        .find(|(_, info)| info.params == vec!["a".to_string()])
        .expect("the callee instance is recorded");
    let fn_node = inst.fn_node.expect("the callee records its fn");
    let cfg = cfgs.get(inst_id).expect("the callee has its CFG");

    let arena = universe.arena_mut(*inst_id).expect("the callee's arena");
    let fn_entry = arena.intern_point(PointKey::FnEntry(fn_node));
    let fn_exit = arena.intern_point(PointKey::FnExit(fn_node));
    let then_ret = match &inst.body[0] {
        Stmt::If { then_body, .. } => {
            assert!(
                matches!(then_body[0], Stmt::Return { .. }),
                "the guarded return rides the then arm"
            );
            then_body[0].id()
        }
        _ => panic!("the fn body opens with the guarded return's If"),
    };
    let tail_ret = inst.body[1].id();
    assert!(matches!(inst.body[1], Stmt::Return { .. }));
    let after_ret1 = arena.intern_point(PointKey::After(then_ret));
    let after_ret2 = arena.intern_point(PointKey::After(tail_ret));
    let arena = &*arena;
    let succ = |p: PointId| -> BTreeSet<PointKey> {
        cfg.successors(p).map(|s| *arena.point_key(s)).collect()
    };

    // The entry and exit are the fn's own points.
    assert_eq!(cfg.entry(), fn_entry);
    assert_eq!(cfg.exit(), fn_exit);

    // Both returns divert straight to FnExit — the death sweep keys
    // their frees at the return statements themselves.
    assert_eq!(
        succ(after_ret1),
        BTreeSet::from([PointKey::FnExit(fn_node)]),
        "the guarded return diverts to the fn exit"
    );
    assert_eq!(
        succ(after_ret2),
        BTreeSet::from([PointKey::FnExit(fn_node)]),
        "the trailing return diverts to the fn exit"
    );

    // The ROOT side: a root-level return diverts to RootExit.
    let root_src = SourceFile::new("root_ret.lua", "print(\"a\")\nreturn\n");
    let root_out = pipeline::analyze_stage(&root_src, &Surface::default(), None, true, true)
        .expect("the program analyzes clean");
    let mut root_universe = OwnUniverse::for_instances(&root_out.facts.instances);
    let root_cfgs = build_cfgs(&mut root_universe, &root_out.facts.instances, &root_out.ast);
    let root_cfg = root_cfgs.get(&InstanceId::ROOT).expect("ROOT has its CFG");
    let ret_stmt = root_out.ast[1].id();
    let root_arena = root_universe
        .arena_mut(InstanceId::ROOT)
        .expect("ROOT's arena");
    let after_ret = root_arena.intern_point(PointKey::After(ret_stmt));
    let root_arena = &*root_arena;
    let succs: BTreeSet<PointKey> = root_cfg
        .successors(after_ret)
        .map(|s| *root_arena.point_key(s))
        .collect();
    assert_eq!(
        succs,
        BTreeSet::from([PointKey::RootExit]),
        "the root's return diverts to RootExit"
    );
}

#[test]
fn arm_tag_to_u8_is_the_recorded_tag_space() {
    // N1 Ruling A's recorded meanings, now carried by ONE converter:
    // 0 = while-body/then/do, 1 = else, 2 = fn, 2 + idx = the
    // multi-fn LocalDecl bodies.
    assert_eq!(ArmTag::Then.to_u8(), 0);
    assert_eq!(ArmTag::LoopBody.to_u8(), 0);
    assert_eq!(ArmTag::DoBlock.to_u8(), 0);
    assert_eq!(ArmTag::Else.to_u8(), 1);
    assert_eq!(ArmTag::FnBody(0).to_u8(), 2);
    assert_eq!(ArmTag::FnBody(3).to_u8(), 5);
}

#[test]
fn one_body_two_instances_share_the_cfg_shape() {
    let src = SourceFile::new(
        "twice.lua",
        "function g(v)\nreturn v + 1\nend\nlocal a = g(1)\nlocal b = g(2)\nprint(a, b)\n",
    );
    let out = pipeline::analyze_stage(&src, &Surface::default(), None, true, true)
        .expect("the program analyzes clean");
    let mut universe = OwnUniverse::for_instances(&out.facts.instances);
    let cfgs = build_cfgs(&mut universe, &out.facts.instances, &out.ast);

    // Two call sites of one body: two instances, both carrying the
    // same fn_node, each with its own arena-local CFG.
    let g_node = out
        .facts
        .instances
        .values()
        .find(|info| info.params == vec!["v".to_string()])
        .and_then(|info| info.fn_node)
        .expect("the program defines one fn");
    let per_fn: Vec<_> = out
        .facts
        .instances
        .iter()
        .filter(|(_, info)| info.fn_node == Some(g_node))
        .collect();
    assert_eq!(per_fn.len(), 2, "two call sites mint two instances");

    let shapes: Vec<BTreeSet<(PointKey, PointKey)>> = per_fn
        .iter()
        .map(|(id, _)| {
            let cfg = cfgs.get(id).expect("every instance has its CFG");
            let arena = universe.arena_mut(**id).expect("every instance's arena");
            let entry = arena.intern_point(PointKey::FnEntry(g_node));
            let exit = arena.intern_point(PointKey::FnExit(g_node));
            assert_eq!(cfg.entry(), entry, "the entry is the fn's own");
            assert_eq!(cfg.exit(), exit, "the exit is the fn's own");
            let arena = &*arena;
            key_edges(cfg, arena)
        })
        .collect();
    assert_eq!(
        shapes[0], shapes[1],
        "one body's two instances build the same CFG at the key level"
    );
    assert!(
        shapes[0].contains(&(
            PointKey::FnEntry(g_node),
            PointKey::Before(per_fn[0].1.body[0].id())
        )),
        "the fn's entry chains into its body"
    );
    assert!(
        !shapes[0]
            .iter()
            .any(|(f, _)| matches!(f, PointKey::FnExit(_))),
        "the exit has no outbound edges"
    );
}
