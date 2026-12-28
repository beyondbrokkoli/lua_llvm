//! The builder's pins (Card O1): the CFG's solver view — `rpo()`
//! skips the phantom `ArmExit`s a diverted arm leaves behind and
//! `predecessors()` mirrors the frozen edges — the capture
//! classifications (`BoxedOwner` on the owner-cell spelling,
//! `BoxedBorrower` on the borrower capture, the closure's alias read
//! `Borrowed`), the summaries (`id` returns `AliasOfParam(0)`,
//! `park_it` moves param 1 into param 0's slot 100), the strong vs
//! weak slot updates (a fresh store replaces a singleton slot; a
//! loop's dyn stores accumulate), and the `--dump-own` renderer's R8
//! masking (source-anchored keys only, zero raw ids).
//!
//! Card O1.5 adds the soundness pins: the upvalue seed route actually
//! routes (`u`'s exit allocs are the creator's row; the factory
//! instances see the conservative cross-instance join), the
//! `Moved ⊔ Moved` idempotence arm, and the call mapping's
//! monotonicity (`Unknown` is the top, never the bottom).

mod common;

use alm::pipeline;
use alm::shape::own::{ArmTag, OwnUniverse, PointKey, SlotLane};
use alm::shape::own_cfg::build_cfgs;
use alm::shape::own_facts::CellClass;
use alm::shape::own_solve::{MovedEffect, OwnState, RetEffect};
use alm::shape::{BindingKey, InstanceId};
use alm::source::SourceFile;
use alm::surface::Surface;
use common::lowered;
use std::collections::BTreeSet;

fn analyzed(source: &str) -> alm::pipeline::Analyzed {
    let src = SourceFile::new("pin.lua", source.to_string());
    pipeline::analyze_stage(&src, &Surface::default(), None, true, true)
        .expect("the program analyzes clean")
}

/// The one `Stmt::If` (or `While`) node of a pin program — the pins'
/// programs carry exactly one of the shape they exercise.
fn find_stmt_id(ast: &[alm::ast::Stmt], want: &str) -> alm::ast::NodeId {
    fn walk(stmts: &[alm::ast::Stmt], want: &str) -> Option<alm::ast::NodeId> {
        for stmt in stmts {
            let hit = match (stmt, want) {
                (alm::ast::Stmt::If { .. }, "if") => Some(stmt.id()),
                (alm::ast::Stmt::While { .. }, "while") => Some(stmt.id()),
                _ => None,
            };
            if hit.is_some() {
                return hit;
            }
            let bodies: &[&[alm::ast::Stmt]] = match stmt {
                alm::ast::Stmt::While { body, .. } => &[body],
                alm::ast::Stmt::Do { body, .. } => &[body],
                alm::ast::Stmt::If {
                    then_body,
                    else_body,
                    ..
                } => &[then_body, else_body],
                _ => &[],
            };
            for body in bodies {
                if let Some(id) = walk(body, want) {
                    return Some(id);
                }
            }
        }
        None
    }
    walk(ast, want).expect("the pin's statement is in the program")
}

/// The `TableCtor` nodes keyed by source line (the pins name their
/// allocations by the line they were written at).
fn ctor_lines(ast: &[alm::ast::Stmt]) -> Vec<(u32, alm::ast::NodeId)> {
    fn walk_expr(expr: &alm::ast::Expr, out: &mut Vec<(u32, alm::ast::NodeId)>) {
        if let alm::ast::Expr::TableCtor { line, id, .. } = expr {
            out.push((*line, *id));
        }
        let children: Vec<&alm::ast::Expr> = match expr {
            alm::ast::Expr::TableCtor { entries, .. } => entries.iter().map(|(_, e)| e).collect(),
            alm::ast::Expr::Index { obj, key, .. } => vec![obj, key],
            alm::ast::Expr::Field { obj, .. } => vec![obj],
            alm::ast::Expr::UnaryOp { expr, .. } => vec![expr],
            alm::ast::Expr::BinaryOp { left, right, .. } => vec![left, right],
            alm::ast::Expr::Call { callee, args, .. } => {
                let mut v = vec![callee.as_ref()];
                v.extend(args.iter());
                v
            }
            _ => Vec::new(),
        };
        for child in children {
            walk_expr(child, out);
        }
    }
    fn walk_stmt(stmt: &alm::ast::Stmt, out: &mut Vec<(u32, alm::ast::NodeId)>) {
        match stmt {
            alm::ast::Stmt::LocalDecl { exprs, .. } => {
                for e in exprs {
                    walk_expr(e, out);
                }
            }
            alm::ast::Stmt::Assignment { expr, .. } => walk_expr(expr, out),
            alm::ast::Stmt::IndexAssign {
                obj, key, value, ..
            } => {
                walk_expr(obj, out);
                walk_expr(key, out);
                walk_expr(value, out);
            }
            alm::ast::Stmt::While {
                condition, body, ..
            } => {
                walk_expr(condition, out);
                for s in body {
                    walk_stmt(s, out);
                }
            }
            alm::ast::Stmt::Do { body, .. } => {
                for s in body {
                    walk_stmt(s, out);
                }
            }
            alm::ast::Stmt::If {
                condition,
                then_body,
                else_body,
                ..
            } => {
                walk_expr(condition, out);
                for s in then_body {
                    walk_stmt(s, out);
                }
                for s in else_body {
                    walk_stmt(s, out);
                }
            }
            alm::ast::Stmt::Print { exprs, .. } => {
                for e in exprs {
                    walk_expr(e, out);
                }
            }
            alm::ast::Stmt::Expr { expr, .. } => walk_expr(expr, out),
            alm::ast::Stmt::Return { value, .. } => {
                if let Some(e) = value {
                    walk_expr(e, out);
                }
            }
            alm::ast::Stmt::Break { .. } => {}
        }
    }
    let mut out = Vec::new();
    for stmt in ast {
        walk_stmt(stmt, &mut out);
    }
    out
}

#[test]
fn own_cfg_rpo_skips_unreachable_and_phantom_arm_exits() {
    // The then-arm always diverts: its `ArmExit` has zero inbound
    // edges and must stay out of `rpo()` — the phantom join never
    // enters a fixpoint. The else arm falls through: its exit is in.
    let out = analyzed(
        "local i = 0\nwhile i < 3 do\n  i = i + 1\n  if i > 1 then\n    break\n  end\nend\nprint(i)\n",
    );
    let mut universe = OwnUniverse::for_instances(&out.facts.instances);
    let cfgs = build_cfgs(&mut universe, &out.facts.instances, &out.ast);
    let cfg = cfgs.get(&InstanceId::ROOT).expect("ROOT has its CFG");
    let if_id = find_stmt_id(&out.ast, "if");
    let while_id = find_stmt_id(&out.ast, "while");

    let root_arena = universe.arena(InstanceId::ROOT).expect("ROOT's arena");
    let keys: BTreeSet<PointKey> = cfg
        .rpo()
        .iter()
        .map(|p| *root_arena.point_key(*p))
        .collect();
    assert!(
        !keys.contains(&PointKey::ArmExit {
            node: if_id,
            arm: ArmTag::Then,
        }),
        "the diverted then-arm's exit is a phantom join — rpo skips it"
    );
    assert!(
        keys.contains(&PointKey::ArmExit {
            node: if_id,
            arm: ArmTag::Else,
        }),
        "the fall-through else arm's exit is reachable"
    );
    assert!(
        keys.contains(&PointKey::Before(while_id)),
        "the loop head is reachable (the backedge joins there)"
    );
    let head = root_arena
        .point_id(&PointKey::Before(while_id))
        .expect("the head is interned");
    assert!(
        cfg.loop_headers().contains(&head),
        "the loop head is a backedge target"
    );

    // The predecessors mirror the frozen edges: the root exit has
    // inbound edges (the print's fall-through and the break's
    // diversion) and every predecessor's successor set answers back.
    let exit = cfg.exit();
    let preds: Vec<_> = cfg.predecessors(exit).collect();
    assert!(!preds.is_empty(), "the exit has predecessors");
    for pred in preds {
        assert!(
            cfg.successors(pred).any(|s| s == exit),
            "every predecessor edge is a real successor edge"
        );
    }
}

#[test]
fn own_build_classifies_owner_vs_borrower_captured_cells() {
    // The owner-cell spelling (the corpus's alias case): `t` is
    // `Owned` at the capture — the closure's cell would own the row.
    let out = analyzed(
        "local t = { {1} }\nlocal r = t[0]\nlocal f = function()\n  local u = t\n  u[0] = {0, 7}\nend\nf()\nprint(r[0])\n",
    );
    let t_key = BindingKey {
        depth: 0,
        name: "t".into(),
        generation: 0,
    };
    assert_eq!(
        out.own_facts
            .cell_classes
            .get(&InstanceId::ROOT)
            .and_then(|m| m.get(&t_key))
            .copied(),
        Some(CellClass::BoxedOwner),
        "the captured cell was Owned at the creation — BoxedOwner"
    );
    // `u` inside the closure reads the upvalue as a borrow — never a
    // move (Gemini's Identifier rule).
    let callee = out
        .facts
        .instances
        .iter()
        .find(|(_, info)| info.call.is_some())
        .map(|(id, _)| *id)
        .expect("the closure's instance");
    let u_state = out
        .own_facts
        .exit_states
        .get(&callee)
        .expect("the closure's exit states")
        .iter()
        .find(|(key, _)| key.name.as_ref() == "u")
        .map(|(_, state)| state.clone())
        .expect("u is a binding of the closure's body");
    assert!(
        matches!(u_state, OwnState::Borrowed(_)),
        "the alias-of-upvalue read is a Borrowed cell, got {u_state:?}"
    );

    // The borrower-cell spelling: `r` is `Borrowed` (a row read) at
    // the capture — the outer owner frees the row, the closure's
    // cell must not.
    let out = analyzed(
        "local a = { {1} }\nlocal r = a[0]\nlocal g = function()\n  return r\nend\nprint(1)\n",
    );
    let r_key = BindingKey {
        depth: 0,
        name: "r".into(),
        generation: 0,
    };
    assert_eq!(
        out.own_facts
            .cell_classes
            .get(&InstanceId::ROOT)
            .and_then(|m| m.get(&r_key))
            .copied(),
        Some(CellClass::BoxedBorrower),
        "the captured cell was Borrowed at the creation — BoxedBorrower"
    );
}

#[test]
fn own_build_propagates_id_return_and_param_move_summaries() {
    // `f1_id_arg_repro`'s identity chain: `id` returns its parameter.
    let out = analyzed(
        "local a = { {1} }\nlocal r = a[0]\nlocal id = function(t) return t end\nlocal f = function(t) t[0] = {0, 7} end\nf(id(a))\nlocal z = {9}\nprint(r[0])\n",
    );
    let aliases = out
        .own_facts
        .summaries
        .values()
        .filter(|s| matches!(s.ret, RetEffect::AliasOfParam(0)))
        .count();
    assert_eq!(
        aliases, 1,
        "exactly one instance returns an alias of its parameter 0"
    );

    // `park_it` parks its second parameter into its first's slot 100
    // — the p5 dual-housing summary. (The exact p5 spelling refuses
    // at the post-call read since Card 80; the pin freezes the
    // summary on the clean consumer variant.)
    let out = analyzed(
        "local function park_it(t, u)\n  t[100] = u\nend\nlocal u = {v = 1}\nlocal t = {}\npark_it(t, u)\nprint(#t)\n",
    );
    let parking = out.own_facts.summaries.values().any(|s| {
        s.param_effects.iter().any(|effect| {
            effect.moved.contains(&MovedEffect {
                into_param: Some(0),
                into_lane: Some(SlotLane::ConstInt(100)),
            })
        })
    });
    assert!(
        parking,
        "park_it's summary moves a parameter into param 0's slot 100"
    );
}

#[test]
fn own_build_strong_vs_weak_slot_update() {
    // Strong: a fresh store over a singleton non-summary slot
    // replaces it — the re-read sees only the NEW row (the displaced
    // row is gone from the slot).
    let out = analyzed("local a = { {1} }\na[0] = {2}\nlocal s = a[0]\nprint(s[0])\n");
    let ctors = ctor_lines(&out.ast);
    assert_eq!(
        ctors.len(),
        3,
        "the outer row, the displaced row, the fresh row"
    );
    let fresh = ctors
        .iter()
        .find(|(line, _)| *line == 2)
        .map(|(_, id)| *id)
        .expect("the line-2 ctor");
    let site = out
        .facts
        .sites
        .get(&fresh)
        .copied()
        .expect("the ctor's site");
    let s_key = BindingKey {
        depth: 0,
        name: "s".into(),
        generation: 0,
    };
    let allocs = out
        .own_facts
        .exit_allocs
        .get(&InstanceId::ROOT)
        .and_then(|m| m.get(&s_key))
        .expect("s's points-to at the exit");
    assert_eq!(
        allocs,
        &BTreeSet::from([alm::shape::own::AllocId::from_site(site)]),
        "the strong update replaced the slot: s reads exactly the fresh row"
    );

    // Weak: a loop's dyn-lane stores accumulate — the read after the
    // loop sees every row the loop may have housed. (The three rows
    // are three distinct ctor sites inside the loop's arms: a
    // wrongly-strong update would leave only the last arm's row.)
    let out = analyzed(
        "local t = {}\nlocal i = 0\nwhile i < 3 do\n  if i == 0 then t[i] = {0} end\n  if i == 1 then t[i] = {1} end\n  if i == 2 then t[i] = {2} end\n  i = i + 1\nend\nlocal r = t[1]\n",
    );
    let r_key = BindingKey {
        depth: 0,
        name: "r".into(),
        generation: 0,
    };
    let allocs = out
        .own_facts
        .exit_allocs
        .get(&InstanceId::ROOT)
        .and_then(|m| m.get(&r_key))
        .expect("r's points-to at the exit");
    assert_eq!(
        allocs.len(),
        3,
        "the loop's dyn stores stayed weak: r may read any of the three rows"
    );
}

#[test]
fn own_dump_masks_all_raw_ids() {
    let out = analyzed(
        "local t = { {1} }\nlocal r = t[0]\nlocal f = function()\n  local u = t\n  u[0] = {0, 7}\nend\nf()\nprint(r[0])\n",
    );
    let text = alm::shape::own_facts::render_own(
        &out.own_facts,
        &out.ast,
        &out.facts.ctor_lines,
        &out.facts.instances,
    );
    assert!(text.contains("@line"), "the dump anchors to source lines");
    assert!(text.contains("bind("), "the dump names bindings by key");
    for raw in [
        "instance #",
        "cell #",
        "point #",
        "loan #",
        "alloc #",
        "site #",
    ] {
        assert!(
            !text.contains(raw),
            "R8: the dump never prints a raw id ({raw} leaked)"
        );
    }
}

#[test]
fn own_route_populates_callee_upval_allocs() {
    // A1 (O1.5): the creator's snapshot routes into the closure's
    // entry — the alias `u` points at the upvalue's row at the exit.
    // (The route used to look the fn node up in `creation_envs`,
    // which is keyed by the *identifier* node, so every lookup missed
    // and every closure solved with `Uninit` upvalue cells: empty
    // `exit allocs` in P1/P2/P6c.)
    let out = analyzed(
        "local t = { {1} }\nlocal r = t[0]\nlocal f = function()\n  local u = t\n  u[0] = {0, 7}\nend\nf()\nprint(r[0])\n",
    );
    let t_key = BindingKey {
        depth: 0,
        name: "t".into(),
        generation: 0,
    };
    let root_t = out
        .own_facts
        .exit_allocs
        .get(&InstanceId::ROOT)
        .and_then(|m| m.get(&t_key))
        .cloned()
        .expect("t's points-to at the root exit");
    assert!(!root_t.is_empty(), "the creator's row is tracked");
    let callee = out
        .facts
        .instances
        .iter()
        .find(|(_, info)| info.call.is_some())
        .map(|(id, _)| *id)
        .expect("the closure's instance");
    // The seeded cell rides the callee's exit: the upvalue's state is
    // the creator's snapshot (`Owned`), not the `Uninit` default.
    let seeded = out
        .own_facts
        .exit_states
        .get(&callee)
        .and_then(|m| m.get(&t_key))
        .cloned()
        .expect("the routed upvalue cell is tracked in the callee");
    assert!(
        matches!(seeded, OwnState::Owned),
        "the seeded upvalue cell carries the creator's state, got {seeded:?}"
    );
    let u_allocs = out
        .own_facts
        .exit_allocs
        .get(&callee)
        .map(|m| {
            m.iter()
                .find(|(key, _)| key.name.as_ref() == "u")
                .map(|(_, allocs)| allocs.clone())
        })
        .flatten()
        .expect("u is a binding of the closure's body");
    assert!(
        !u_allocs.is_empty(),
        "the routed seed gives u a non-empty points-to (H-1 fixed)"
    );
    assert_eq!(
        u_allocs, root_t,
        "u's points-to is the upvalue's row — the creator's snapshot"
    );
}

#[test]
fn own_route_factory_upval_allocs() {
    // P6c: two factory calls, two closure calls. The snapshot routes
    // to every `fn_node`-matching instance — the conservative
    // cross-instance join (PF-O1.5-1: no creator link exists on an
    // instance; the O3 precision item), so BOTH closures see BOTH
    // factories' rows at O1.5.
    let out = analyzed(
        "local function make(x)\n  local f = function()\n    local u = x\n    print(u[0][0])\n  end\n  return f\nend\nlocal a = { {1} }\nlocal b = { {2} }\nlocal f1 = make(a)\nlocal f2 = make(b)\nf1()\nf2()\n",
    );
    // The factories' rows are the FIRST ctor at line 8 and line 9 —
    // the outer ctor (the walk pushes the ctor before its entries),
    // which is the row the parameter's cell holds.
    let ctors = ctor_lines(&out.ast);
    let mut want = BTreeSet::new();
    for line in [8, 9] {
        let id = ctors
            .iter()
            .find(|(l, _)| *l == line)
            .map(|(_, id)| *id)
            .expect("the factory's row ctor");
        let site = out.facts.sites.get(&id).copied().expect("the ctor's site");
        want.insert(alm::shape::own::AllocId::from_site(site));
    }
    assert_eq!(want.len(), 2, "two factory rows");
    let closures: Vec<_> = out
        .own_facts
        .exit_allocs
        .iter()
        .filter(|(id, m)| {
            **id != InstanceId::ROOT && m.iter().any(|(key, _)| key.name.as_ref() == "u")
        })
        .collect();
    assert_eq!(closures.len(), 2, "f1 and f2 are two solved instances");
    for (_, m) in closures {
        let allocs = m
            .iter()
            .find(|(key, _)| key.name.as_ref() == "u")
            .map(|(_, allocs)| allocs)
            .expect("u's points-to");
        assert_eq!(
            allocs, &want,
            "the joined snapshot reaches every expansion of the body"
        );
    }
}

#[test]
fn own_state_join_moved_idempotent() {
    // A2 (O1.5): `Moved ⊔ Moved` is `Moved` — the join's idempotence.
    // The missing arm widened the identical pair to the top, spinning
    // spurious worklist rounds through untouched loops and destroying
    // the definite-moved precision O4's keep derivation needs.
    assert_eq!(
        OwnState::join(&OwnState::Moved, &OwnState::Moved),
        OwnState::Moved
    );
    // The mixing arms keep their ruled faces: a definite move joined
    // with any other live value stays the top; joined with the bottom
    // it stays `Moved`.
    assert_eq!(
        OwnState::join(&OwnState::Moved, &OwnState::Owned),
        OwnState::MaybeMoved
    );
    assert_eq!(
        OwnState::join(&OwnState::Moved, &OwnState::Borrowed(BTreeSet::new())),
        OwnState::MaybeMoved
    );
    assert_eq!(
        OwnState::join(&OwnState::Moved, &OwnState::MaybeMoved),
        OwnState::MaybeMoved
    );
    assert_eq!(
        OwnState::join(&OwnState::Moved, &OwnState::Uninit),
        OwnState::Moved
    );
    // Idempotence across the whole lattice: join(x, x) == x.
    for x in [
        OwnState::Uninit,
        OwnState::Owned,
        OwnState::Borrowed(BTreeSet::new()),
        OwnState::Moved,
        OwnState::MaybeMoved,
    ] {
        assert_eq!(OwnState::join(&x, &x), x, "join is idempotent on {x:?}");
    }
}

#[test]
fn own_ret_effect_mixed_monotone() {
    // A3 (O1.5): the call mapping is monotone. `Unknown` — a widened
    // or mixed table return — lands on the TOP (MaybeMoved), never on
    // the bottom: mapping it to `Uninit` let a callee's summary
    // widening SHRINK the caller's state from `Owned` down to
    // `Uninit`, silently dropping mixed-ownership returns.
    assert_eq!(
        RetEffect::Unknown.own_state(),
        OwnState::MaybeMoved,
        "the widened summary maps to the top, not the bottom"
    );
    // The separation the fix names: a scalar return owns nothing.
    assert_eq!(RetEffect::NonTable.own_state(), OwnState::Uninit);
    assert_eq!(
        RetEffect::Fresh(BTreeSet::new()).own_state(),
        OwnState::Owned
    );
    assert_eq!(
        RetEffect::AliasOfParam(0).own_state(),
        OwnState::Borrowed(BTreeSet::new())
    );
    // The widening face: `Fresh ⊔ Alias` joins to `Unknown`, and the
    // joined mapping never sits BELOW either branch's mapping.
    let mixed = RetEffect::join(
        &RetEffect::Fresh(BTreeSet::new()),
        &RetEffect::AliasOfUpval(BindingKey {
            depth: 0,
            name: "t".into(),
            generation: 0,
        }),
    );
    assert_eq!(
        mixed,
        RetEffect::Unknown,
        "mixed table returns widen to Unknown"
    );
    assert_eq!(
        OwnState::join(&OwnState::Owned, &mixed.own_state()),
        OwnState::MaybeMoved,
        "a widened summary cannot lower an Owned caller"
    );
    assert_eq!(
        OwnState::join(&OwnState::Borrowed(BTreeSet::new()), &mixed.own_state()),
        OwnState::MaybeMoved,
        "a widened summary cannot lower a Borrowed caller"
    );
}

// --- Card O2: the owner-cell classification and the alias-of-upvalue
// discharge (the rulings: O2-Q2/Q3 + the C-1..C-6 corrections). ---

fn find_callee(out: &alm::pipeline::Analyzed) -> alm::shape::InstanceId {
    out.facts
        .instances
        .iter()
        .find(|(_, info)| info.call.is_some())
        .map(|(id, _)| *id)
        .expect("the closure's instance")
}

#[test]
fn own_o2_suppresses_alias_of_upval_and_preserves_rebound_local() {
    // The discharge: the alias's fn-exit free is suppressed (its exit
    // state borrows the upvalue); the rebound local (owned at exit)
    // keeps its own death free. P1's routed displacement also rides
    // the durable record (C-6's displaced_slots — the in-state mark
    // is reset by a strong replace and never set by the entry seeds).
    let out = analyzed(
        "local t = { {1} }\nlocal r = t[0]\nlocal f = function()\n  local u = t\n  u[0] = {0, 7}\nend\nf()\nprint(r[0])\n",
    );
    let callee = find_callee(&out);
    let root_pt = out
        .own_facts
        .suppressed_exit_frees
        .get(&alm::shape::InstanceId::ROOT);
    assert!(
        root_pt.is_none_or(|m| !m
            .values()
            .any(|keys| keys.iter().any(|k| k.name.as_ref() == "r"))),
        "the DISPLACED borrower keeps its root free (its detached row's only free)"
    );
    assert!(
        !out.own_facts.displaced_slots.is_empty(),
        "the routed displacement is recorded durably"
    );

    // The still-housed borrower (no store: the row stays housed in the
    // owner's tree, whose env-sweep frees it once) — the C-6 root
    // discharge suppresses the borrower's own root free.
    let out = analyzed(
        "local t = { {1} }\nlocal r = t[0]\nlocal f = function()\n  local u = t\n  print(u[0][0])\nend\nf()\nprint(r[0])\n",
    );
    let root_pt = out
        .own_facts
        .suppressed_exit_frees
        .get(&alm::shape::InstanceId::ROOT)
        .expect("the still-housed borrower's root suppression");
    assert!(
        root_pt
            .values()
            .any(|keys| keys.iter().any(|k| k.name.as_ref() == "r")),
        "the still-housed borrower's root free is discharged (C-6)"
    );

    let out = analyzed(
        "local t = { {1} }\nlocal r = t[0]\nlocal f = function()\n  local u = t\n  u = { {9} }\n  print(u[0][0])\nend\nf()\nprint(r[0])\n",
    );
    let callee = find_callee(&out);
    let sup = out.own_facts.suppressed_exit_frees.get(&callee);
    assert!(
        sup.is_none_or(|m| !m
            .values()
            .any(|keys| keys.iter().any(|k| k.name.as_ref() == "u"))),
        "the rebound alias owns its row at exit — no suppression"
    );
    assert!(
        out.own_facts
            .suppressed_rebind_releases
            .get(&callee)
            .is_some_and(|m| m
                .values()
                .any(|keys| keys.iter().any(|k| k.name.as_ref() == "u"))),
        "the rebind grant's release of the upvalue row is suppressed (C-1)"
    );
}

#[test]
fn own_o2_classifies_nonliteral_mk_as_boxed_owner() {
    // The mk() result is a Fresh return the cell owns — BoxedOwner
    // (the legacy syntactic classification left it unclassified).
    let out = analyzed(
        "local function mk() return { {1} } end\nlocal t = mk()\nlocal r = t[0]\nlocal f = function()\n  local u = t\n  u[0] = {0, 7}\nend\nf()\nprint(r[0])\n",
    );
    let t_key = alm::shape::BindingKey {
        depth: 0,
        name: "t".into(),
        generation: 0,
    };
    assert_eq!(
        out.own_facts
            .cell_classes
            .get(&alm::shape::InstanceId::ROOT)
            .and_then(|m| m.get(&t_key))
            .copied(),
        Some(alm::shape::own_facts::CellClass::BoxedOwner),
        "the call-initialized captured cell owns its Fresh row"
    );
    assert!(
        out.own_facts.refusals.is_empty(),
        "no refusal for the live spelling"
    );
}

#[test]
fn own_o2_cell_class_joins_decl_and_rebind_writes() {
    // A4/H-2: the lifetime join covers the declaration and the rebind
    // writes — the captured_owner_rebound shape's cell joins
    // Owned (decl) with Borrowed (the rebind). The CONFLICT is a
    // rebind epoch, not a simultaneous capture: the refusal is
    // A4-scoped to snapshot-driven conflicts only, so the compile
    // still accepts and the lowerer's `!rebound` guard keeps the
    // boxed cell on the legacy path.
    let out = analyzed(
        "local x = { {1}, {2} }\nlocal y = {3, 4}\nlocal g = function() return y end\ny = x[0]\nprint(g()[0])\n",
    );
    let y_key = alm::shape::BindingKey {
        depth: 0,
        name: "y".into(),
        generation: 0,
    };
    assert_eq!(
        out.own_facts
            .cell_classes
            .get(&alm::shape::InstanceId::ROOT)
            .and_then(|m| m.get(&y_key))
            .copied(),
        Some(alm::shape::own_facts::CellClass::Conflicted),
        "the lifetime join covers the decl and the rebind write"
    );
    assert!(
        out.own_facts.refusals.is_empty(),
        "a rebind-epoch conflict does not refuse (the legacy rebind path owns it until O4)"
    );
}

#[test]
fn own_o2_refuses_mixed_upval_fresh_exit() {
    // The mixed exit: on one path the alias borrows the upvalue, on
    // another it owns a fresh row — no static decision is sound at
    // the scope exit; the builder refuses loud (P5-mixed).
    let src = SourceFile::new(
        "pin.lua",
        "local t = { {1} }\nlocal c = true\nlocal f = function()\n  local u = t\n  if c then u = { {9} } end\nend\nf()\n".to_string(),
    );
    let diags = match pipeline::analyze_stage(&src, &Surface::default(), None, true, true) {
        Err((_, diags)) => diags,
        Ok(_) => panic!("the mixed exit refuses"),
    };
    assert!(
        diags
            .iter()
            .any(|d| d.text.contains("cannot statically decide ownership of 'u'")),
        "the mixed exit's diagnostic names the binding: {:?}",
        diags.iter().map(|d| d.text.clone()).collect::<Vec<_>>()
    );
}

#[test]
fn own_o2_suppresses_rebind_release_of_upval_alias() {
    // C-1/PF-O2-6: the nil spelling rides the same rebind machinery —
    // the suppressed release is keyed at the rebind statement for the
    // carrier whose pre-overwrite state borrowed an upvalue.
    for src in [
        "local t = { {1} }\nlocal r = t[0]\nlocal f = function()\n  local u = t\n  u = { {9} }\n  print(u[0][0])\nend\nf()\nprint(r[0])\n",
        "local t = { {1} }\nlocal r = t[0]\nlocal f = function()\n  local u = t\n  u = nil\nend\nf()\nprint(r[0])\n",
    ] {
        let out = analyzed(src);
        let callee = find_callee(&out);
        assert!(
            out.own_facts
                .suppressed_rebind_releases
                .get(&callee)
                .is_some_and(|m| m
                    .values()
                    .any(|keys| keys.iter().any(|k| k.name.as_ref() == "u"))),
            "the rebind release of the upvalue alias is suppressed"
        );
    }
}

// --- Card O2.5 (the review's Part III.A.4 unit pins) -------------------
#[test]
fn own_o25_nested_scope_records_key_the_declaring_depth() {
    // F1's guard half: the OWN side keyed the nested rebinds and the
    // nested early return at the DECLARING binding's depth all along
    // (the walk's find-map) — the miss was the LOWERER's lookup
    // (impl_core's suppressed_key_of reconstituting the key at the
    // current nesting). These pins freeze the record shape the
    // lowerer must match: bind(u, 1, 0) — the fn body's top-level
    // depth — on every nested-scope spelling. The RED->GREEN proof
    // lives in the case pins (nested_rebind_nil_arm/do/while,
    // nested_return_alias — all rc 134 pre-fix).
    let spellings = [
        // S4b: the if-arm rebind
        "local t = { {1} }\nlocal r = t[0]\nlocal c = true\nlocal f = function()\n  local u = t\n  if c then u = nil end\nend\nf()\nprint(r[0])\n",
        // S4c: the do-block rebind
        "local t = { {1} }\nlocal r = t[0]\nlocal f = function()\n  local u = t\n  do u = nil end\nend\nf()\nprint(r[0])\n",
        // S4d: the while-body rebind
        "local t = { {1} }\nlocal r = t[0]\nlocal c = true\nlocal f = function()\n  local u = t\n  while c do u = nil c = false end\nend\nf()\nprint(r[0])\n",
        // the nested early return (the valued form — the bare/nil
        // returns are the host boundary, R15)
        "local t = { {1} }\nlocal r = t[0]\nlocal c = true\nlocal f = function()\n  local u = t\n  if c then return 0 end\nend\nf()\nprint(r[0])\n",
    ];
    for src in spellings {
        let out = analyzed(src);
        let callee = find_callee(&out);
        let declares = |keys: &BTreeSet<BindingKey>| {
            keys.iter()
                .any(|k| k.name.as_ref() == "u" && k.depth == 1 && k.generation == 0)
        };
        let rebind_hits = out
            .own_facts
            .suppressed_rebind_releases
            .get(&callee)
            .is_some_and(|m| m.values().any(declares));
        let exit_hits = out
            .own_facts
            .suppressed_exit_frees
            .get(&callee)
            .is_some_and(|m| m.values().any(declares));
        assert!(
            rebind_hits || exit_hits,
            "the nested-scope suppression is keyed at the declaring depth \
             (bind(u, 1, 0)) on: {src}"
        );
    }
}

#[test]
fn own_o25_discharges_depth2_descendant_root_free() {
    // S1d's facts face (A1): the depth-2 still-housed descendant — s
    // borrows a[0][0]'s row through slot (a[0], 0), two hops deep in
    // the captured owner's tree. The G_live reachability (from the
    // BoxedOwner roots through the undisplaced live slot edges)
    // discharges s's root free; the 1-hop coverage test could not see
    // the descendant (the measured rc 134). The case pin
    // (descendant_still_housed) carries the runtime RED->GREEN.
    let out = analyzed(
        "local a = { { {1} } }\nlocal s = a[0][0]\nlocal f = function()\n  local u = a\n  print(u[0][0][0])\nend\nf()\nprint(s[0])\n",
    );
    let root = out
        .own_facts
        .suppressed_exit_frees
        .get(&alm::shape::InstanceId::ROOT)
        .expect("the depth-2 descendant's root discharge");
    assert!(
        root.values()
            .any(|keys| keys.iter().any(|k| k.name.as_ref() == "s")),
        "the depth-2 still-housed descendant's root free is discharged \
         (the G_live reachability)"
    );
}

#[test]
fn own_o25_records_transitive_caller_displaced() {
    // A3's facts face: a displacement recorded at the callee must
    // reach the caller's durable record whenever the displaced slot's
    // alloc is reachable from the call's arguments through the
    // caller's current slot map — the top-level arg filter dropped
    // exactly these. Measured ground (this session): the callee's
    // durable record only names a descendant slot the callee's ENTRY
    // STATE knows, and the entry seeding is one level deep (the
    // args' own slots), so the review's original spellings (the
    // direct descendant-arg store and the 2-hop chain through the
    // intermediate) record NOTHING at the callee and their full faces
    // complete at O3a, when A6's transitive seeding feeds the
    // descendant slot tree into the callee's entry. The O2.5-
    // observable face of the transitive filter is the callee's OWN
    // prior store on the descendant lane: the second store's record
    // (A1, 0) is dropped by the top-level arg filter and must survive
    // the caller-reachable closure. The case pin
    // (descendant_arg_store) carries the runtime witness for the
    // direct spelling.
    let src = "local a = { { {1} } }\nlocal s = a[0][0]\nlocal function mutate(t)\n  local inner = t[0]\n  inner[0] = {5}\n  inner[0] = {9}\nend\nmutate(a)\nprint(s[0])\n";
    let out = analyzed(src);
    let s_key = BindingKey {
        depth: 0,
        name: "s".into(),
        generation: 0,
    };
    let housing = out
        .own_facts
        .exit_states
        .get(&alm::shape::InstanceId::ROOT)
        .and_then(|m| m.get(&s_key))
        .and_then(|state| match state {
            OwnState::Borrowed(sources) => sources.iter().find_map(|s| match s {
                alm::shape::own_solve::BorrowSource::Slot { alloc, lane } => {
                    Some((*alloc, lane.clone()))
                }
                _ => None,
            }),
            _ => None,
        })
        .expect("s borrows through a slot");
    assert!(
        out.own_facts
            .displaced_slots
            .get(&alm::shape::InstanceId::ROOT)
            .is_some_and(|d| d.contains(&housing)),
        "the descendant displacement reaches the caller's durable record \
         (the transitive caller_displaced)"
    );
}

#[test]
fn own_o25_class_of_mixed_join_rises_to_conflicted() {
    // B2's monotonicity face: the captured cell's lifetime join grows
    // from an ownable row (its own ctor) to ownable+foreign (the param
    // seed's row, minted at the caller) — the classification RISES to
    // `Conflicted` (the write-driven conflict riding the legacy path
    // via the rebound set), never sideways to `BoxedBorrower`. The
    // compile stays accepted (A4's refusal scope is the snapshot-driven
    // conflict only).
    let out = analyzed(
        "local a = { {1} }\nlocal function make(p)\n  local x = { {1} }\n  local g = function()\n    print(x[0][0])\n  end\n  x = p\n  return g\nend\nlocal f1 = make(a)\nf1()\n",
    );
    let callee = find_callee(&out);
    let x_key = BindingKey {
        depth: 1,
        name: "x".into(),
        generation: 0,
    };
    assert_eq!(
        out.own_facts
            .cell_classes
            .get(&callee)
            .and_then(|m| m.get(&x_key))
            .copied(),
        Some(CellClass::Conflicted),
        "the mixed ownable+foreign join rises to Conflicted"
    );
    assert!(
        out.own_facts.refusals.is_empty(),
        "the write-driven conflict rides the legacy path — no refusal"
    );
}

// --- Card O3a (the review's Part III.B unit pins) -----------------------

/// The `Assignment` statement ids in program order (the A8 pins name
/// their kill/self-read sites by their assignment).
fn assignment_ids(ast: &[alm::ast::Stmt]) -> Vec<alm::ast::NodeId> {
    fn walk(stmts: &[alm::ast::Stmt], out: &mut Vec<alm::ast::NodeId>) {
        for stmt in stmts {
            if let alm::ast::Stmt::Assignment { id, .. } = stmt {
                out.push(*id);
            }
            let bodies: &[&[alm::ast::Stmt]] = match stmt {
                alm::ast::Stmt::While { body, .. } => &[body],
                alm::ast::Stmt::Do { body, .. } => &[body],
                alm::ast::Stmt::If {
                    then_body,
                    else_body,
                    ..
                } => &[then_body, else_body],
                _ => &[],
            };
            for body in bodies {
                walk(body, out);
            }
        }
    }
    let mut out = Vec::new();
    walk(ast, &mut out);
    out
}

#[test]
fn own_o3a_seeds_the_descendant_slot_tree_into_the_callee() {
    // A6's invariant: the callee's entry sees the caller's CURRENT
    // slot states over the transitive closure of the captured keys'
    // allocs — a deep read through the upvalue alias yields the row
    // the slot tree actually holds. Pre-fix the entry seeding was one
    // level deep (the args' own slots only) and the callee's deep
    // read borrowed NOTHING (the stale-snapshot blind spot the O3b
    // keep derivation would have kept the wrong generation through).
    let out = analyzed(
        "local t = { { {1} } }\nlocal f = function()\n  local u = t\n  local v = u[0][0]\n  print(v[0])\nend\nf()\nf()\n",
    );
    let callee = find_callee(&out);
    let v_key = BindingKey {
        depth: 1,
        name: "v".into(),
        generation: 0,
    };
    let allocs = out
        .own_facts
        .exit_allocs
        .get(&callee)
        .and_then(|m| m.get(&v_key))
        .expect("the callee's v exit allocs");
    assert!(
        !allocs.is_empty(),
        "the callee's deep read borrows the descendant slot tree's row \
         (A6's transitive seeding): {allocs:?}"
    );
}

// --- Card O3a completion: the A3 record assertions the A6 seeding ----
// --- materializes (deferred from O2.5 with the measured ground) ------

#[test]
fn own_o3a_records_the_descendant_arg_displacement() {
    // The review's A3 direct descendant-arg face, now observable: A6's
    // transitive seeding feeds the callee's entry the descendant slot
    // tree, the callee's store displaces (a[0], 0) for real, and the
    // caller-reachable closure records it at ROOT. The displaced
    // slot's alloc is s's borrow source (the housing row the borrower
    // hangs through), read off s's exit state — never a raw id.
    let out = analyzed(
        "local a = { { {1} } }\nlocal s = a[0][0]\nlocal function mutate(t)\n  local inner = t[0]\n  inner[0] = {9}\nend\nmutate(a)\nprint(s[0])\n",
    );
    let s_key = BindingKey {
        depth: 0,
        name: "s".into(),
        generation: 0,
    };
    let housing = out
        .own_facts
        .exit_states
        .get(&alm::shape::InstanceId::ROOT)
        .and_then(|m| m.get(&s_key))
        .and_then(|state| match state {
            OwnState::Borrowed(sources) => sources.iter().find_map(|s| match s {
                alm::shape::own_solve::BorrowSource::Slot { alloc, lane } => {
                    Some((*alloc, lane.clone()))
                }
                _ => None,
            }),
            _ => None,
        })
        .expect("s borrows through a slot");
    assert!(
        out.own_facts
            .displaced_slots
            .get(&alm::shape::InstanceId::ROOT)
            .is_some_and(|d| d.contains(&housing)),
        "the descendant-arg displacement reaches the caller's durable record"
    );
}

// The review's S1e reconcile face (A2's O_all half) — the measured
// disposition (this session): the poisoned_cell_frees entries require
// the walk's MOVED_ROOT alias (exits.rs inserts only bindings whose
// shape aliases the moved root AND are captured), and the call-channel
// descendant displacement does not produce that alias — so the
// reconcile-prune face is unreachable for the descendant-arg spelling
// (asserting NOT-pruned there would pin a vacuous premise). The
// routed-channel variant (the alias store inside the closure) is
// already safe: the routed seed grows the ancestor slot's alloc set,
// the re-derived borrow sources name the new row's slot, and the
// still-housed predicate fails on it (measured on the S1e probe
// pre-fix). The G_live O_all predicate stands as the general guard;
// the A3 record face above is the observable half of this finding.

// --- Card O3b (the derived displace_keeps; the lowerer cutover) ----

/// The `Stmt::IndexAssign` statement ids of one statement list, in
/// program order (the O3b pins name their store sites by statement).
/// The nested fn bodies are other instances' territory — the callee
/// stores are read from the instance's own body.
fn store_ids(stmts: &[alm::ast::Stmt]) -> Vec<alm::ast::NodeId> {
    fn walk(stmts: &[alm::ast::Stmt], out: &mut Vec<alm::ast::NodeId>) {
        for stmt in stmts {
            if matches!(stmt, alm::ast::Stmt::IndexAssign { .. }) {
                out.push(stmt.id());
            }
            let bodies: &[&[alm::ast::Stmt]] = match stmt {
                alm::ast::Stmt::While { body, .. } => &[body],
                alm::ast::Stmt::Do { body, .. } => &[body],
                alm::ast::Stmt::If {
                    then_body,
                    else_body,
                    ..
                } => &[then_body, else_body],
                _ => &[],
            };
            for body in bodies {
                walk(body, out);
            }
        }
    }
    let mut out = Vec::new();
    walk(stmts, &mut out);
    out
}

fn keeps_at(
    out: &alm::pipeline::Analyzed,
    inst: alm::shape::InstanceId,
    stmt: alm::ast::NodeId,
) -> &[alm::shape::own_facts::KeepVerdict] {
    out.own_facts
        .displace_keeps
        .get(&inst)
        .and_then(|m| m.get(&stmt))
        .map(|v| v.as_slice())
        .unwrap_or(&[])
}

fn assert_one_keep(keeps: &[alm::shape::own_facts::KeepVerdict], name: &str, depth: usize) {
    assert_eq!(keeps.len(), 1, "exactly one keep for '{name}'");
    assert_eq!(keeps[0].key.name.as_ref(), name, "the borrower's name");
    assert_eq!(keeps[0].key.depth, depth, "the borrower's declaring depth");
}

#[test]
fn own_o3b_derives_direct_single_hop_keep() {
    // The direct store's borrower: the pre-store slot state knows the
    // housing (the ctor), the store's doomed closure carries r's row,
    // and the verdict names r by its exact BindingKey — the lowerer
    // resolves it across the active scope stack. Measured ground: the
    // legacy planner planned the same keep by name (displace_keep).
    let out = analyzed("local a = { {1} }\nlocal r = a[0]\na[0] = {7, 8}\nprint(r[0])\n");
    let store = store_ids(&out.ast)[0];
    let keeps = keeps_at(&out, alm::shape::InstanceId::ROOT, store);
    assert_one_keep(keeps, "r", 0);
    assert!(
        matches!(keeps[0].shape, alm::shape::own_facts::KeepShape::Name(_)),
        "an unboxed borrower lowers as its own register"
    );
}

#[test]
fn own_o3b_derives_descendant_subtree_keep() {
    // S1's face: the store displaces (u's row, 0) and the doomed
    // closure walks the pre-store slots down to s's row — the
    // descendant borrower is kept even though the store's own slot
    // never named it. Measured ground: the legacy's cell_borrowers
    // found s through the ghost chain (the direct descendant store).
    let out = analyzed(
        "local a = { { {1} } }\nlocal s = a[0][0]\nlocal u = a[0]\nu[0] = {2}\nprint(s[0])\n",
    );
    let store = store_ids(&out.ast)[0];
    let keeps = keeps_at(&out, alm::shape::InstanceId::ROOT, store);
    assert_one_keep(keeps, "s", 0);
}

#[test]
fn own_o3b_derives_ancestor_keeps_at_the_callee_store() {
    // The descendant-arg face: the store rides the CALLEE's instance;
    // the ancestor walk climbs to ROOT, expands the doomed set through
    // the caller's pre-call slot map, and keeps the caller's borrower
    // AT the callee's store. Measured ground: the catalogued
    // descendant_arg_store fatal — the legacy planner's alias chain
    // never reached through the slot-alias of the param.
    let out = analyzed(
        "local a = { { {1} } }\nlocal s = a[0][0]\nlocal function mutate(t)\n  local inner = t[0]\n  inner[0] = {9}\nend\nmutate(a)\nprint(s[0])\n",
    );
    let callee = find_callee(&out);
    let body = out
        .facts
        .instances
        .get(&callee)
        .map(|info| info.body.clone())
        .expect("the callee's body");
    let store = store_ids(&body)[0];
    let keeps = keeps_at(&out, callee, store);
    assert_one_keep(keeps, "s", 0);
}

#[test]
fn own_o3b_derives_call_through_keep_from_the_blind_slot() {
    // S3's face: the call-through return's housing rides no
    // RetEffect, so the model's slot map never saw the displaced
    // occupant — the store's BLIND face names the slot, and the
    // ancestor borrower whose borrow SOURCE names it is kept. The
    // runtime's mark_detached makes the keep exact (a kept row that
    // was never the occupant detaches nothing). Measured ground: the
    // catalogued call_through_factory fatal (rc 134, the presence
    // test on the released row).
    let out = analyzed(
        "local function mk() return { {1} } end\nlocal m2 = mk\nlocal t = m2()\nlocal r = t[0]\nlocal f = function()\n  local u = t\n  u[0] = {0, 7}\nend\nf()\nprint(r[0])\n",
    );
    // two callee instances mint here (mk's body and f's); the store
    // rides f's — pick the instance whose body carries an IndexAssign.
    let (callee, store) = out
        .facts
        .instances
        .iter()
        .filter(|(_, info)| info.call.is_some())
        .find_map(|(id, info)| {
            let stores = store_ids(&info.body);
            stores
                .is_empty()
                .then_some(())
                .is_none()
                .then(|| (*id, stores[0]))
        })
        .expect("the storing callee instance");
    let keeps = keeps_at(&out, callee, store);
    assert_one_keep(keeps, "r", 0);
}

#[test]
fn own_o3b_derives_boxed_borrower_slot_keep() {
    // The boxed borrower: the carrier is a capture cell, so the keep's
    // shape is Slot — the lowerer unboxes the cell's slot-0 row (the
    // row register read_var_key already loads) and the box's own
    // teardown sweeps the row at the cell's death.
    let out = analyzed(
        "local a = { {1} }\nlocal r = a[0]\nlocal g = function() print(r[0]) end\nlocal f = function(t) t[0] = {0, 7} end\nf(a)\ng()\n",
    );
    let callee = find_callee(&out);
    let body = out
        .facts
        .instances
        .get(&callee)
        .map(|info| info.body.clone())
        .expect("the callee's body");
    let store = store_ids(&body)[0];
    let keeps = keeps_at(&out, callee, store);
    assert_one_keep(keeps, "r", 0);
    assert!(
        matches!(keeps[0].shape, alm::shape::own_facts::KeepShape::Slot),
        "a captured carrier's keep lowers as the box's slot-0 row"
    );
}

#[test]
fn own_o3b_shadowed_name_keeps_the_caller_key() {
    // The callee declares its own `r`; the keep's verdict must name
    // the CALLER's binding (depth 0), and the lowerer's
    // (decl_depth, name, generation) resolution cannot grab the
    // callee's shadowing local.
    let out = analyzed(
        "local a = { {1} }\nlocal r = a[0]\nlocal f = function()\n  local r = {5}\n  a[0] = {0, 7}\n  print(r[0])\nend\nf()\nprint(r[0])\n",
    );
    let callee = find_callee(&out);
    let body = out
        .facts
        .instances
        .get(&callee)
        .map(|info| info.body.clone())
        .expect("the callee's body");
    let store = store_ids(&body)[0];
    let keeps = keeps_at(&out, callee, store);
    assert_one_keep(keeps, "r", 0);
}

#[test]
fn own_o3b_def_kill_prunes_the_rebound_borrower() {
    // A8's precision face at the keep derivation: the borrower rebinds
    // BEFORE the store, so its pre-store rows are the new value's —
    // never the doomed ones — and no keep is planned for it. The
    // legacy planner kept it (flow-blind); the derivation's allocs
    // test is the precision the liveness window was meant to buy.
    let out = analyzed("local a = { {1} }\nlocal r = a[0]\nr = {9}\na[0] = {8}\nprint(r[0])\n");
    let store = store_ids(&out.ast)[0];
    assert!(
        keeps_at(&out, alm::shape::InstanceId::ROOT, store).is_empty(),
        "the rebound borrower's stale rows are not the doomed ones"
    );
}

#[test]
fn own_o3b_self_store_refuses_at_compile() {
    // PF-O3-SELF's measured ground: the direct self-store spelling
    // (`a[0] = r` where r holds a[0]'s occupant) never reaches the
    // lowerer — the checker refuses the cyclic row store at compile
    // time. The runtime's own guard (reclaim_displaced_child's
    // old == new early return) stands as the backstop for the
    // spellings the checker cannot see.
    let src = SourceFile::new(
        "pin.lua",
        "local a = { {1} }\nlocal r = a[0]\na[0] = r\nprint(r[0])\n".to_string(),
    );
    let err = match pipeline::analyze_stage(&src, &Surface::default(), None, true, true) {
        Err(err) => err,
        Ok(_) => panic!("the cyclic row store refuses"),
    };
    let text = format!("{err:?}");
    assert!(
        text.contains("cyclic row store"),
        "the refusal names the cyclic row store: {text}"
    );
}

// --- Card O3.5 (the pending-death seam hardening) --------------------

/// Builds the source standalone and runs the exe: (code, stdout,
/// stderr) — the pending-death faces' runtime witness (the unit twin
/// of the cases/ pins; `cases/` is gitignored at lua_llvm, so the
/// counts live here too).
fn exe_run(name: &str, source: &str) -> (i32, String, String) {
    let dir = std::env::temp_dir().join(format!("alm_o35_{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join(format!("{name}.lua"));
    std::fs::write(&src, source).unwrap();
    let built = std::process::Command::new(common::alm_bin_beside_tests())
        .arg("--exe")
        .arg("-o")
        .arg(dir.join("pin.bin"))
        .arg(&src)
        .output()
        .expect("the alm binary runs");
    assert!(
        built.status.success(),
        "{name}: the build failed: {:?}",
        String::from_utf8_lossy(&built.stderr)
    );
    let run = std::process::Command::new(dir.join("pin.bin"))
        .output()
        .expect("the exe runs");
    (
        run.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&run.stdout).to_string(),
        String::from_utf8_lossy(&run.stderr).to_string(),
    )
}

/// The exit census's leak count (the `alm leak error: N allocation(s)`
/// line the atexit hook prints; 0 when the line is absent).
fn leak_of(stderr: &str) -> u32 {
    stderr
        .lines()
        .find_map(|l| {
            let rest = l.strip_prefix("alm leak error: ")?;
            rest.split_whitespace().next()?.parse().ok()
        })
        .unwrap_or(0)
}

#[test]
fn own_o35_leak_heals_hold_the_measured_counts() {
    // The five leak-heal faces, each: the derived keep exists (the
    // solve's own verdict), the exe runs clean, and the exit census
    // holds the healed count. Card P2b (the LocalDecl fn_ptr
    // propagation) healed all five to LEAK 0: the alias call now lands
    // the returned row's site, so the scope-exit planners free the
    // rows the pre-P2b plans left to the nostore-family residuals
    // (the old counts 2/2/2/2/2 were those residuals — A3b's +1 was
    // the store's own {9} row riding the suppressed `t` teardown).
    // A3b (pd_escape_tbl): the housing store drops the death; the row
    // is `out`'s sole charge.
    let out = analyzed(
        "local function mk() return { {1} } end\nlocal m2 = mk\nlocal out = { {} }\ndo\n  local t = m2()\n  local r = t[0]\n  t[0] = {9}\n  out[0] = r\nend\nprint(out[0][0])\n",
    );
    let store = store_ids(&out.ast)[0];
    assert_one_keep(keeps_at(&out, alm::shape::InstanceId::ROOT, store), "r", 1);
    let (code, stdout, stderr) = exe_run(
        "o35_a3b",
        "local function mk() return { {1} } end\nlocal m2 = mk\nlocal out = { {} }\ndo\n  local t = m2()\n  local r = t[0]\n  t[0] = {9}\n  out[0] = r\nend\nprint(out[0][0])\n",
    );
    assert_eq!(code, 0, "no presence-test fatal");
    assert_eq!(stdout, "1\n");
    assert_eq!(
        leak_of(&stderr),
        0,
        "A3b healed by P2b: every row frees exactly once"
    );

    // A6c3 (pd_outer_assign_remap): the assignment remap re-keys the
    // death onto y; the row's single free fires at y's scope exit.
    let out = analyzed(
        "local function mk() return { {1} } end\nlocal m2 = mk\nlocal y\ndo\n  local t = m2()\n  local r = t[0]\n  t[0] = {9}\n  y = r\nend\nprint(y[0])\n",
    );
    let store = store_ids(&out.ast)[0];
    assert_one_keep(keeps_at(&out, alm::shape::InstanceId::ROOT, store), "r", 1);
    let (code, stdout, stderr) = exe_run(
        "o35_a6c3",
        "local function mk() return { {1} } end\nlocal m2 = mk\nlocal y\ndo\n  local t = m2()\n  local r = t[0]\n  t[0] = {9}\n  y = r\nend\nprint(y[0])\n",
    );
    assert_eq!(code, 0, "no presence-test fatal");
    assert_eq!(stdout, "1\n");
    assert_eq!(
        leak_of(&stderr),
        0,
        "A6c3 healed by P2b: the family baseline is gone"
    );

    // A7b true (pd_cond_rebind_true): the rebind fires the death at
    // the rebind site; the taken arm no longer leaks the extra row.
    let out = analyzed(
        "local c = true\nlocal function mk() return { {1} } end\nlocal m2 = mk\nlocal t = m2()\nlocal r = t[0]\nif c then\n  t[0] = {9}\nend\nr = {8}\nprint(r[0])\nprint(t[0][0])\n",
    );
    let store = store_ids(&out.ast)[0];
    assert_one_keep(keeps_at(&out, alm::shape::InstanceId::ROOT, store), "r", 0);
    let (code, stdout, stderr) = exe_run(
        "o35_a7b_true",
        "local c = true\nlocal function mk() return { {1} } end\nlocal m2 = mk\nlocal t = m2()\nlocal r = t[0]\nif c then\n  t[0] = {9}\nend\nr = {8}\nprint(r[0])\nprint(t[0][0])\n",
    );
    assert_eq!(code, 0);
    assert_eq!(stdout, "8\n9\n");
    assert_eq!(leak_of(&stderr), 0, "A7b(true) healed by P2b: 3 -> 2 -> 0");

    // P3_shadow (pd_shadow_name_dedup): the exact dedup keys the
    // coverage to the binding's own identity, so the outer r's root
    // free no longer silences the inner r's death.
    let out = analyzed(
        "local r = {1}\nlocal function mk() return { {1} } end\nlocal m2 = mk\ndo\n  local t = m2()\n  local r = t[0]\n  t[0] = {9}\n  print(r[0])\nend\nprint(r[0])\n",
    );
    let store = store_ids(&out.ast)[0];
    assert_one_keep(keeps_at(&out, alm::shape::InstanceId::ROOT, store), "r", 1);
    let (code, stdout, stderr) = exe_run(
        "o35_p3_shadow",
        "local r = {1}\nlocal function mk() return { {1} } end\nlocal m2 = mk\ndo\n  local t = m2()\n  local r = t[0]\n  t[0] = {9}\n  print(r[0])\nend\nprint(r[0])\n",
    );
    assert_eq!(code, 0);
    assert_eq!(stdout, "1\n1\n");
    assert_eq!(leak_of(&stderr), 0, "P3_shadow healed by P2b: 3 -> 2 -> 0");

    // A8 (pd_slot_borrower_nonescape): the Slot-shaped death registers
    // (the unpoisoned BoxedBorrower box covers nothing) and fires at
    // r's scope exit.
    let out = analyzed(
        "local function mk() return { {1} } end\nlocal m2 = mk\nlocal t = m2()\nlocal r = t[0]\nlocal g = function() print(r[0]) end\nt[0] = {9}\ng()\n",
    );
    let store = store_ids(&out.ast)[0];
    let keeps = keeps_at(&out, alm::shape::InstanceId::ROOT, store);
    assert_one_keep(keeps, "r", 0);
    assert!(
        keeps
            .iter()
            .all(|v| matches!(v.shape, alm::shape::own_facts::KeepShape::Slot)),
        "A8's borrower is boxed: the verdict is Slot-shaped"
    );
    let (code, stdout, stderr) = exe_run(
        "o35_a8",
        "local function mk() return { {1} } end\nlocal m2 = mk\nlocal t = m2()\nlocal r = t[0]\nlocal g = function() print(r[0]) end\nt[0] = {9}\ng()\n",
    );
    assert_eq!(code, 0);
    assert_eq!(stdout, "1\n");
    assert_eq!(leak_of(&stderr), 0, "A8 healed by P2b: 3 -> 2 -> 0");
}

#[test]
fn own_o35_closure_escape_drops_the_slot_death() {
    // A5 (pd_slot_box_escape, the catalogued O6 residual): the
    // returned closure takes r's row along; the closure-escape guard
    // drops the Slot-shaped death (conservative — a non-escaping
    // closure of the same name loses its death too), so the row leaks
    // the residual and NO free fires on the escaped row: the drop's
    // evidence is the clean run (a fired death would free the row
    // under g and the reads would die the release fatal).
    let out = analyzed(
        "local function mk() return { {1} } end\nlocal m2 = mk\nlocal function h()\n  local t = m2()\n  local r = t[0]\n  local g = function() print(r[0]) end\n  t[0] = {9}\n  return g\nend\nlocal g = h()\ng()\ng()\n",
    );
    let slot_keeps: Vec<&alm::shape::own_facts::KeepVerdict> = out
        .own_facts
        .displace_keeps
        .values()
        .flat_map(|m| m.values().flatten())
        .filter(|v| v.key.name.as_ref() == "r")
        .collect();
    assert!(
        !slot_keeps.is_empty(),
        "h's store keeps r (the walk's slot verdict exists)"
    );
    assert!(
        slot_keeps
            .iter()
            .all(|v| matches!(v.shape, alm::shape::own_facts::KeepShape::Slot)),
        "r's keep is Slot-shaped (the boxed carrier)"
    );
    let (code, stdout, stderr) = exe_run(
        "o35_a5",
        "local function mk() return { {1} } end\nlocal m2 = mk\nlocal function h()\n  local t = m2()\n  local r = t[0]\n  local g = function() print(r[0]) end\n  t[0] = {9}\n  return g\nend\nlocal g = h()\ng()\ng()\n",
    );
    assert_eq!(code, 0, "no UAF, no double free — the death was dropped");
    assert_eq!(stdout, "1\n1\n");
    // O6 HEAL: the alias-call un-blinding landed the caller's slot
    // evidence, and the derived-only edge lane frees the housing +
    // its displaced content exactly at the return edge (the escaped
    // row was detached-with-keep at the store). The leak matrix's
    // row moved 3 → 1 there.
    // P2D HEAL: the dropped death defers onto the borrower box and
    // the exit emits `alm_tbl_free_detached` over its occupant — the
    // closure-escaped row's death is finally owned, leak 1 → 0.
    assert_eq!(
        leak_of(&stderr),
        0,
        "A5 healed by P2d: the deferred detached free reclaims the escaped row"
    );
}

// --- Card O4a (the interproc move policy) -----------------------------

/// Analyzes and expects the compile to refuse: returns the refusal
/// diagnostics (the pipeline's `Stage::Analyze` halt — the face never
/// reaches the lowerer).
fn refused(source: &str) -> Vec<alm::diag::Diagnostic> {
    let src = SourceFile::new("pin.lua", source.to_string());
    match pipeline::analyze_stage(&src, &Surface::default(), None, true, true) {
        Err((_, diags)) => diags,
        Ok(_) => panic!("the program refuses"),
    }
}

#[test]
fn own_o4a_interproc_move_policy_refuses_the_moved_reads() {
    // p5c (the moved-then-read face): the callee's param store moves
    // the caller's argument exactly as the inline store moves the
    // local; the later `u.v` read names the moved binding with the
    // local law's exact wording. The O3.5 runtime was correct only by
    // the keep machinery's luck (rc 0, out `100 1`); the policy
    // refuses the unprovable class.
    let diags = refused(
        "local function park_it(t, u)\n  t[100] = u\nend\nlocal u = {v = 1}\nlocal t = {}\npark_it(t, u)\nlocal i = 0\nwhile i < 200 do\n  t[i] = {w = i}\n  i = i + 1\nend\nprint(t[100].w, u.v)\n",
    );
    assert!(!diags.is_empty(), "p5c: the moved-then-read face refuses");
    assert!(
        diags
            .iter()
            .any(|d| d.text.contains("'u' may be moved here")),
        "the refusal names the moved binding: {:?}",
        diags.iter().map(|d| d.text.as_str()).collect::<Vec<_>>()
    );

    // p5c_u_nil (the released-housing face): the park's housing rides
    // the call — the caller's shape never sees it — so the caller's
    // `u = nil` releases a row the caller's own table still houses,
    // and the read through the housing refuses at compile time (the
    // rc-134 fatal's class never reaches the runtime).
    let diags = refused(
        "local function park_it(t, u)\n  t[100] = u\nend\nlocal u = {v = 1}\nlocal t = {}\npark_it(t, u)\nu = nil\nprint(t[100].v)\n",
    );
    assert!(
        !diags.is_empty(),
        "p5c_u_nil: the released-housing read refuses"
    );
    assert!(
        diags
            .iter()
            .any(|d| d.text.contains("load through a released row")),
        "the refusal names the released row: {:?}",
        diags.iter().map(|d| d.text.as_str()).collect::<Vec<_>>()
    );
    assert!(
        diags.iter().any(|d| d.text.contains("'u' is released")),
        "the released-housing refusal names the owning binding"
    );
}

#[test]
fn own_o4a_interproc_parity_with_the_local_twin() {
    // The local twin (p5_local_double_park) and the interproc twin
    // (p5c_double_park) refuse with the SAME text — the callee
    // boundary moves the argument exactly as the inline store moves
    // the local. Parity is the pin.
    let local = refused(
        "local u = {v = 1}\nlocal t = {}\nlocal t2 = {}\nt[100] = u\nt2[100] = u\nprint(t[100].v, t2[100].v)\n",
    );
    let inter = refused(
        "local function park_it(t, u)\n  t[100] = u\nend\nlocal u = {v = 1}\nlocal t = {}\nlocal t2 = {}\npark_it(t, u)\npark_it(t2, u)\nprint(t[100].v, t2[100].v)\n",
    );
    let local_texts: BTreeSet<&str> = local.iter().map(|d| d.text.as_str()).collect();
    let inter_texts: BTreeSet<&str> = inter.iter().map(|d| d.text.as_str()).collect();
    assert!(
        local_texts.contains("'u' may be moved here — reads through a possibly-moved name are rejected at compile time"),
        "the local twin's moved-read wording: {:?}",
        local_texts
    );
    assert_eq!(
        local_texts, inter_texts,
        "the interproc refusal text is the local twin's, verbatim"
    );
}

#[test]
fn own_o4a_the_accept_faces_stay_accepting_and_clean() {
    // p5c_valid_transfer: the park with no later read of `u` — the
    // move is recorded, no read fires, and the run is clean.
    let (code, stdout, stderr) = exe_run(
        "o4a_valid_transfer",
        "local function park_it(t, u)\n  t[100] = u\nend\nlocal u = {v = 1}\nlocal t = {}\npark_it(t, u)\nprint(t[100].v)\n",
    );
    assert_eq!(code, 0);
    assert_eq!(stdout, "1\n");
    assert_eq!(leak_of(&stderr), 0, "valid_transfer: no leak");

    // p5c_noread: the displacing loop with no later read of `u`.
    let (code, stdout, stderr) = exe_run(
        "o4a_noread",
        "local function park_it(t, u)\n  t[100] = u\nend\nlocal u = {v = 1}\nlocal t = {}\npark_it(t, u)\nlocal i = 0\nwhile i < 200 do\n  t[i] = {w = i}\n  i = i + 1\nend\nprint(t[100].w)\n",
    );
    assert_eq!(code, 0);
    assert_eq!(stdout, "100\n");
    assert_eq!(leak_of(&stderr), 0, "noread: no leak");
}

#[test]
fn own_o4a_the_sever_relaxation_un_severs_the_safe_capture() {
    // The relaxation's witness: a fn read into a local severs its
    // captured table's poison only when the binding is never rebound
    // and its cell is own-initialized — this spelling's later read
    // accepts (it refused at O3.5), and the run is correct.
    let src = SourceFile::new(
        "pin.lua",
        "local t = {v = 1}\nlocal function get() return t end\nlocal h = get\nprint(t.v)\n"
            .to_string(),
    );
    let out = pipeline::analyze_stage(&src, &Surface::default(), None, true, true)
        .expect("the relaxed capture compiles");
    assert!(
        out.own_facts.refusals.is_empty(),
        "the safe capture carries no refusal"
    );
    let (code, stdout, stderr) = exe_run(
        "o4a_sev_relax",
        "local t = {v = 1}\nlocal function get() return t end\nlocal h = get\nprint(t.v)\n",
    );
    assert_eq!(code, 0);
    assert_eq!(stdout, "1\n");
    assert_eq!(leak_of(&stderr), 0);

    // The load-bearing faces keep their sever: the rebind spelling
    // (the fn read poisons the capture, the rebind walks it) still
    // compiles, runs clean, and answers 2 — the poison's leak lanes
    // (the rebind grant's env-drain free) ride the kept sever. The
    // gate's cap_rebind_root_two_readers pin grades the same face's
    // leak lane on every lane.
    let (code, stdout, stderr) = exe_run(
        "o4a_sev_kept_rebind",
        "local t = {1}\nlocal g = function() print(t[0]) end\nlocal h = g\nt = {2}\nh()\ng()\n",
    );
    assert_eq!(code, 0);
    assert_eq!(stdout, "2\n2\n");
    assert_eq!(leak_of(&stderr), 0, "the rebind face's leak lane holds");
}

#[test]
fn own_o4b_the_lift_renders_the_boxed_owner_rebind_through_the_cell() {
    // PF-O4B-GUARD: the lifted guard renders the solve's BoxedOwner
    // verdict for the closure-side rebind spelling — the box is built
    // OWNING (flags 0x80), the rebind's grant lane emits no free (the
    // store's runtime reclaim is the displaced row's one free), and
    // the env-drain's content free never fires (an owning cell never
    // enters cell_contents). RED at c9766d0: the box built 0x00 and
    // the grant's unbox-free fired inside Step (measured: the
    // view's hard `cell_owns: false` raced the reclaim — the double
    // free this pin forbids).
    let text = "local function Make()\n  local u = { [0] = 1 }\n  local function Step() u = { [0] = 2 } end\n  local function Peek() return u[0] end\n  return { Step = Step, Peek = Peek }\nend\nlocal s = Make()\ns.Step()\nprint(s.Peek())\n".to_string();
    let ll = lowered("cap_rebind_closure_cell.lua".into(), text.clone(), true)
        .expect("the closure-side rebind spelling compiles")
        .render();
    assert!(
        ll.contains("table-new elem Tbl Int esize 8 flags 0x80"),
        "the lifted guard builds the box owning: {:?}",
        ll.lines()
            .filter(|l| l.contains("table-new"))
            .collect::<Vec<_>>()
    );
    assert_eq!(
        ll.matches("table-free").count(),
        2,
        "the grant's unbox-free is gone — the reclaim owns the displaced row's free"
    );
    // The load-bearing leak lane holds: the run is correct and clean.
    let (code, stdout, stderr) = exe_run("o4b_cap_rebind_cell", &text);
    assert_eq!(code, 0);
    assert_eq!(stdout, "2\n");
    assert_eq!(leak_of(&stderr), 0, "the healed leak count holds");
}

#[test]
fn own_o4b_the_grant_keeps_ride_the_owning_store() {
    // PF-O4B-GUARD, the keep half: a rebind whose grant carried keeps
    // (a live borrower of the displaced row) moves the keeps onto the
    // keep-aware store (`table-set ... keep`) — the owning box's
    // reclaim spares exactly the borrowers the grant spared, and the
    // legacy `table-free ... keep` never fires. RED at c9766d0: the
    // keep rode the grant's explicit free while a borrower stamp under
    // the owning box freed the row under the reader.
    let text = "local a = { {5} }\nlocal r = a[0]\nlocal g = function() a = { {6} } end\ng()\nprint(r[0])\n".to_string();
    let ll = lowered("nil_through_closure_rebind.lua".into(), text.clone(), true)
        .expect("the borrower-keep rebind spelling compiles")
        .render();
    assert!(
        ll.contains("face row keep"),
        "the keep-aware store carries the grant's keeps"
    );
    let grant_free = ll
        .lines()
        .filter(|l| l.contains("table-free") && l.contains("keep"))
        .count();
    assert_eq!(
        grant_free,
        0,
        "the grant's keep-aware free retired — the store's keep-aware reclaim is the displaced row's free; got {:?}",
        ll.lines()
            .filter(|l| l.contains("table-free"))
            .collect::<Vec<_>>()
    );
    let (code, stdout, stderr) = exe_run("o4b_keep_on_store", &text);
    assert_eq!(code, 0);
    assert_eq!(stdout, "5\n");
    assert_eq!(leak_of(&stderr), 0, "the borrower's row dies once, at exit");
}

#[test]
fn own_o4b_the_conflicted_cell_never_owns_and_the_grant_renders() {
    // PF-O4B-CONFLICT: the write-driven conflict's ruling — a cell
    // whose lifetime join is Conflicted (own across the rebind epoch,
    // borrow after) renders owns=false as the SOLVE's verdict (the
    // lifted arm), and the grant lane stays the displaced row's one
    // free: the box never owns, so the store's runtime reclaim never
    // races it. The refusals stay empty (A4's scope: only the
    // snapshot-simultaneous conflict refuses).
    let src = SourceFile::new(
        "pin.lua",
        "local x = { {1}, {2} }\nlocal y = {3, 4}\nlocal g = function() return y end\ny = x[0]\nprint(g()[0])\n".to_string(),
    );
    let out = pipeline::analyze_stage(&src, &Surface::default(), None, true, true)
        .expect("the conflicted rebind accepts");
    let y_key = alm::shape::BindingKey {
        depth: 0,
        name: "y".into(),
        generation: 0,
    };
    assert_eq!(
        out.own_facts
            .cell_classes
            .get(&alm::shape::InstanceId::ROOT)
            .and_then(|m| m.get(&y_key))
            .copied(),
        Some(alm::shape::own_facts::CellClass::Conflicted),
        "the write-driven conflict stays the join's verdict"
    );
    assert!(
        out.own_facts.refusals.is_empty(),
        "a rebind-epoch conflict does not refuse"
    );
    let text = "local x = { {1}, {2} }\nlocal y = {3, 4}\nlocal g = function() return y end\ny = x[0]\nprint(g()[0])\n".to_string();
    let ll = lowered("captured_owner_rebound.lua".into(), text.clone(), true)
        .expect("the conflicted face compiles")
        .render();
    assert_eq!(
        ll.matches("face row keep").count(),
        0,
        "the conflicted cell's rebind store never carries the reclaim's keeps — the grant stays the displaced row's free"
    );
    assert_eq!(
        ll.matches("table-free").count(),
        3,
        "the grant's unbox-free fires (mid-function), plus the two exit frees"
    );
    let (code, stdout, stderr) = exe_run("o4b_conflicted_grant", &text);
    assert_eq!(code, 0);
    assert_eq!(stdout, "1\n");
    assert_eq!(leak_of(&stderr), 0);
}

// O6 · the derived-only edge lane (the pd trio's heal). The walk
// planned no rows at the helper's return — the escape design: the
// kept row's death rides the pending-death seam. The solve's
// derived rows render under the two-gate escape-detach evidence:
// the alias-call un-blinding lands the callee's Fresh exit slots
// in the caller's map (the housing gap's heal — the store's
// displacement is recorded where the model had never seen the
// slot's contents), and the housing free renders exactly where
// the escaped content was detached-with-keep and the return's row
// does not ride the housing's swept set. The gated-store face
// (the joined paths) stays conservative: the untaken arm's row
// still rides the housing, so no render.
const O6_PD_RETURN: &str = "local function mk() return { {1} } end
local m2 = mk
local function h()
  local t = m2()
  local r = t[0]
  t[0] = {9}
  return r
end
local res = h()
print(res[0])
";

const O6_PD_BOX: &str = "local function mk() return { {1} } end
local m2 = mk
local function h()
  local t = m2()
  local r = t[0]
  local g = function() print(r[0]) end
  t[0] = {9}
  return g
end
local g = h()
g()
g()
";

const O6_PD_COND: &str = "local function mk() return { {1} } end
local m2 = mk
local function h(c)
  local t = m2()
  local r = t[0]
  if c then
    t[0] = {9}
  end
  return r
end
print(h(true)[0])
print(h(false)[0])
";

/// The helper's return statement id and mk's outer ctor site — the
/// three pd pins' shared navigation (the programs are the same
/// three-statement shape).
fn o6_pd_navigation(
    ast: &[alm::ast::Stmt],
    facts: &alm::shape::ShapeFacts,
) -> (alm::ast::NodeId, usize) {
    let alm::ast::Stmt::LocalDecl { exprs, .. } = &ast[0] else {
        panic!("mk is a function literal")
    };
    let alm::ast::Expr::Function { body, .. } = &exprs[0] else {
        panic!("mk's body")
    };
    let [alm::ast::Stmt::Return { value: Some(v), .. }] = body.as_slice() else {
        panic!("mk returns one value")
    };
    let outer_site = facts
        .sites
        .get(&v.id())
        .copied()
        .expect("the outer ctor has a site");
    let h_index = ast
        .iter()
        .enumerate()
        .filter(|(i, s)| {
            *i > 0
                && matches!(s, alm::ast::Stmt::LocalDecl { exprs, .. } if matches!(&exprs[0], alm::ast::Expr::Function { .. }))
        })
        .map(|(i, _)| i)
        .next()
        .expect("h is the second function literal");
    let alm::ast::Stmt::LocalDecl { exprs: hexprs, .. } = &ast[h_index] else {
        panic!("h is a function literal")
    };
    let alm::ast::Expr::Function { body: hbody, .. } = &hexprs[0] else {
        panic!("h's body")
    };
    let alm::ast::Stmt::Return { id: ret_id, .. } = &hbody[hbody.len() - 1] else {
        panic!("h's body ends in a return")
    };
    (*ret_id, outer_site)
}

#[test]
fn own_o6_derived_only_edge_lane_renders_the_return_escape_housing() {
    let out = analyzed(O6_PD_RETURN);
    let (ret_id, outer_site) = o6_pd_navigation(&out.ast, &out.facts);
    let rows = out
        .facts
        .exit_edge_frees
        .get(&ret_id)
        .expect("the derived-only housing row renders at the return edge");
    // Card P2b healed the alias-call face: the returned row's site now
    // lands on the receiver, so the edge renders TWO rows — t's
    // housing AND the escaped carrier's detached face.
    assert_eq!(rows.len(), 2, "t's housing + the escaped carrier: {rows:?}");
    let f = &rows[0];
    assert_eq!(f.site, outer_site, "the freed row is mk's outer ctor");
    assert_eq!(f.carrier, "t");
    // This face's rows ride the KEEP lane (the return edge's escape
    // keeps) — the plain lane is the box-escape twin's.
    assert!(!f.detached && f.keep_lane, "the keep lane renders");
    assert!(f.keeps.is_empty(), "no survivor rides the swept set");
    let g = &rows[1];
    assert_eq!(g.carrier, "r", "the escaped carrier rides its own row");
    assert!(
        g.detached,
        "the escaped carrier's face is the detached seam"
    );
    // The escaped row's single free stays the pending-death seam's
    // (the rematch fires at the call) — the run is the receipt.
    let text = O6_PD_RETURN.to_string();
    let (code, stdout, stderr) = exe_run("o6_pd_return_remap", &text);
    assert_eq!(code, 0);
    assert_eq!(stdout, "1\n");
    assert_eq!(
        leak_of(&stderr),
        0,
        "the leak is gone: the housing and its displaced content free at the edge, the escaped row at the call"
    );
}

#[test]
fn own_o6_derived_only_edge_lane_heals_the_box_escape_residual() {
    let out = analyzed(O6_PD_BOX);
    let (ret_id, outer_site) = o6_pd_navigation(&out.ast, &out.facts);
    let rows = out
        .facts
        .exit_edge_frees
        .get(&ret_id)
        .expect("the derived-only housing row renders at the closure-escape return edge");
    // Card P2b healed the alias-call face: the render grows the escaped
    // carrier's detached row beside t's housing — and Card P2a's
    // return_escape guard is what keeps that detached face from firing
    // on the rows the returned closure reads.
    assert_eq!(rows.len(), 2, "t's housing + the escaped carrier: {rows:?}");
    let f = &rows[0];
    assert_eq!(f.site, outer_site, "the freed row is mk's outer ctor");
    assert_eq!(f.carrier, "t");
    assert!(!f.detached && !f.keep_lane);
    assert!(f.keeps.is_empty());
    let g = &rows[1];
    assert_eq!(g.carrier, "r");
    assert!(g.detached);
    // The A5 heal: the leak matrix's row moved 3 → 1 there — and
    // Card P2d heals the last row: the dropped death defers onto the
    // borrower box and the exit emits the detached free.
    let text = O6_PD_BOX.to_string();
    let (code, stdout, stderr) = exe_run("o6_pd_slot_box_escape", &text);
    assert_eq!(code, 0);
    assert_eq!(stdout, "1\n1\n");
    assert_eq!(
        leak_of(&stderr),
        0,
        "healed by P2d: the deferred detached free reclaims the closure-escaped row"
    );
}

#[test]
fn own_o6_derived_only_edge_lane_stays_gated_conservative() {
    let out = analyzed(O6_PD_COND);
    let (ret_id, _outer_site) = o6_pd_navigation(&out.ast, &out.facts);
    // Card P2b healed the alias-call face here too: the edge renders
    // t's housing AND the escaped carrier's detached face. The
    // untaken-arm (c = false) soundness rides the lowerer's
    // return-channel escape keep — the emitted free is
    // `table-free t keep <inner row>` (the facts-level keeps field is
    // the walk's plan; the escape keep extends it at emission), and
    // the rematched detached death fires only after the caller's last
    // read. Churn receipt: h(true) and h(false) under 200-row churn —
    // rc 0, out 1 1, leak 0, no fatal (measured at the P2b gate).
    let rows = out
        .facts
        .exit_edge_frees
        .get(&ret_id)
        .expect("the healed render: the housing and the escaped carrier");
    assert_eq!(rows.len(), 2, "t's housing + the escaped carrier: {rows:?}");
    assert_eq!(rows[0].carrier, "t");
    assert!(!rows[0].detached);
    assert_eq!(rows[1].carrier, "r");
    assert!(rows[1].detached);
    // The conservative face's run: healed by P2b (leak 4 -> 1 — the
    // escaped rows' residual), then by P2c (leak 1 -> 0 — the
    // untaken arm's keep-spared row is orphaned at the return edge:
    // the store displaced every row its borrower held and the dying
    // housing's sweep is where the row lived, so the rematched death
    // frees it unconditionally after the caller's last read).
    let text = O6_PD_COND.to_string();
    let (code, stdout, stderr) = exe_run("o6_pd_cond_return_remap", &text);
    assert_eq!(code, 0);
    assert_eq!(stdout, "1\n1\n");
    assert_eq!(
        leak_of(&stderr),
        0,
        "the untaken arm's orphaned row frees at the caller's statement end (the P2c orphan upgrade); never a UAF"
    );
}

// --- O7: the temp-row model, the Step-4 lift, the E5 re-key ---

const O7_S2: &str = "local function make(x)
  local g = function()
    local u = x
    print(u[0][0])
  end
  return g
end
local f1 = make({ {1} })
local f2 = make({ {2} })
f1()
f2()
";

const O7_S2B: &str = "local function mk() return { {1} } end
local function make(x)
  local g = function()
    local u = x
    print(u[0][0])
  end
  return g
end
local f1 = make(mk())
local f2 = make(mk())
f1()
f2()
";

const O7_RDR: &str = "local a = { {1} }
local r = a[0]
a[0] = { 5 }
local s = a[0]
";

const O7_SKEY: &str = "local a = { n = {1}, m = {2} }
local r = a.n
local s = a.n
";

/// E5's source (the derived keep-temps lane's face; the twin of
/// ownership_pins' E5, whose rpkt assertions re-key with the same
/// receipt).
const O7_E5: &str = "local g = function() return ({{1}})[0] end
local r = g()
print(r[0])
";

#[test]
fn own_o7_captured_temp_arg_escapes_the_stmt_temp_lane() {
    // The S2 heal (the measured coupled pair): the builder-side
    // capture filter drops the captured temp's stmt free, and the
    // captured cell — whose row no parent binding names (allocs or
    // slot trees at the call) — renders owns=true, so the env box's
    // teardown frees the row at the closure's death. Filter alone
    // leaked 4 (the box spares its borrower); the flip alone
    // double-frees; the pair is causal.
    let out = analyzed(O7_S2);
    let text = O7_S2.to_string();
    let (code, stdout, stderr) = exe_run("o7_temp_arg_factory_capture", &text);
    assert_eq!(code, 0);
    assert_eq!(stdout, "1\n2\n");
    assert_eq!(
        leak_of(&stderr),
        0,
        "the row lives exactly as long as the closure that reads it"
    );
    let _ = out;
}

#[test]
fn own_o7_fresh_temp_arg_twin_agrees() {
    // The S2b twin: the Fresh-return arg dies the same seam — the
    // filter drops its stmt free and the flipped cell hands the row's
    // death to the env box. Leak 2 -> 0, both calls print 1.
    let out = analyzed(O7_S2B);
    let text = O7_S2B.to_string();
    let (code, stdout, stderr) = exe_run("o7_temp_arg_fresh_factory_capture", &text);
    assert_eq!(code, 0);
    assert_eq!(stdout, "1\n1\n");
    assert_eq!(leak_of(&stderr), 0, "the Fresh twin agrees at leak 0");
    let _ = out;
}

#[test]
fn own_o7_displaced_reread_retracts_on_store_evidence() {
    // The Step-4 lift: the walk records the would-be refusal and
    // continues; the builder adjudicates on the solve's store events —
    // a recorded store displaced the owner's row (displaced-with-keep,
    // the owner still holds it) and the new read names the store's
    // fresh occupant, a disjoint row — so the single-owner violation
    // does not exist and the refusal retracts. The ghosts' registers
    // capture at their reads: r's death frees the displaced row, s's
    // death frees the store's row, nothing double-frees.
    let out = analyzed(O7_RDR);
    let text = O7_RDR.to_string();
    let (code, stdout, stderr) = exe_run("o7_row_displaced_reread", &text);
    assert_eq!(code, 0);
    assert_eq!(stdout, "");
    assert_eq!(leak_of(&stderr), 0, "each reader frees its own row");
    let _ = out;
}

#[test]
fn own_o7_skey_same_field_stays_refused() {
    // The lift's guard: no store, one live row, two readers — the
    // single-owner law upholds with the exact wording (the deferral's
    // upheld render is byte-identical). The ghosts name no site, so
    // the displacement evidence cannot exist.
    let src = SourceFile::new("pin.lua", O7_SKEY.to_string());
    match pipeline::analyze_stage(&src, &Surface::default(), None, true, true) {
        Err((_, diags)) => {
            assert!(
                diags.iter().any(|d| {
                    d.text
                        .contains("the row read into 's' is already owned by 'r'")
                }),
                "the single-owner refusal renders byte-identically: {:?}",
                diags.iter().map(|d| d.text.as_str()).collect::<Vec<_>>()
            );
        }
        Ok(_) => panic!("skey_same_field: the control must uphold"),
    }
}

#[test]
fn own_o7_derived_keep_temps_render_the_ctor_base() {
    // The E5 re-key: the returned row's orphan ctor base renders as a
    // derived keep-lane row at the return edge (the solve's own
    // record: the returned row rides the base's slot tree, the base
    // names no binding), and the rpkt transport retires with it. The
    // IR is the skeleton rpkt rendered — free_except the escape.
    let out = analyzed(O7_E5);
    let alm::ast::Stmt::LocalDecl { exprs, .. } = &out.ast[0] else {
        panic!("g is a function literal")
    };
    let alm::ast::Expr::Function { body, .. } = &exprs[0] else {
        panic!("g's body")
    };
    let [ret_stmt] = body.as_slice() else {
        panic!("g's body is one statement")
    };
    let alm::ast::Stmt::Return { value: Some(v), .. } = ret_stmt else {
        panic!("g returns one value")
    };
    let alm::ast::Expr::Index { obj, .. } = v else {
        panic!("the return reads through an index")
    };
    let base_site = out
        .facts
        .sites
        .get(&obj.id())
        .copied()
        .expect("the ctor base has a site");
    let rows = out
        .facts
        .exit_edge_frees
        .get(&ret_stmt.id())
        .expect("the derived keep-temps row renders at the return edge");
    assert_eq!(rows.len(), 1, "one row — the base: {rows:?}");
    let f = &rows[0];
    assert_eq!(
        f.site, base_site,
        "the freed row is the returned row's base"
    );
    assert!(f.keep_lane, "the base renders in the keep lane");
    assert!(
        f.keeps.is_empty(),
        "the escape is the keep (the lowerer adds it)"
    );
    // The run receipt: the same skeleton rpkt rendered — leak 0.
    let text = O7_E5.to_string();
    let (code, stdout, stderr) = exe_run("o7_derived_keep_temps", &text);
    assert_eq!(code, 0);
    assert_eq!(stdout, "1\n");
    assert_eq!(
        leak_of(&stderr),
        0,
        "the base frees except the returned row"
    );
}

const O7_E1: &str = "local keep = {11, 22}
local function f() return ({ a = keep, b = {33} }).b end
local b = f()
print(keep[0])
print(keep[1])
print(b[0])
";

#[test]
fn own_o7_e5_base_free_spares_the_subtree_borrowers() {
    // The E1 heal: the derived keep-temps base's subtree can hold a
    // LIVE borrower's row (an upvalue's row inside the orphan ctor) —
    // the base's free renders as free_except sparing the surviving
    // borrowers strictly below the freed alloc (the binding-keyed
    // lane's keeps rule, mirrored; the keep-lane renders first, so
    // the spare precedes the binding's own free). Measured RED
    // against the O7 binary: the maximal-base deep free killed
    // `keep` inside the orphan ctor's sweep — the presence-test
    // fatal (a legal program, a real UAF face the runtime caught
    // loudly).
    let out = analyzed(O7_E1);
    let text = O7_E1.to_string();
    let (code, stdout, stderr) = exe_run("o7_e5_base_subtree_borrower", &text);
    assert_eq!(code, 0);
    assert_eq!(stdout, "11\n22\n33\n");
    assert_eq!(
        leak_of(&stderr),
        0,
        "every row dies exactly once: the base's subtree at the base free, \
         the kept borrower at the root drain, the returned row at the caller"
    );
    let _ = out;
}

// --- Card O7b (the capture_owner identity fix) ------------------------

/// The s4 shape, verbatim: a factory's parameter captured by a closure
/// created in a nested do block, the call standing in a caller do
/// block. With no same-name caller local the shadowed map always
/// answered, so this compiled correctly before the fix too — the
/// no-shadow regression guard for the identity-based resolution.
#[test]
fn own_o7b_cap_do_nested_identity_capture() {
    let text = "\
local function factory(p)
  do
    local g = function() return p[0] end
    print(g())
  end
end
do
  factory({10})
end
print(\"done\")
";
    let (code, stdout, stderr) = exe_run("o7b_cap_do_nested", text);
    assert_eq!(code, 0);
    assert_eq!(stdout, "10\ndone\n");
    assert_eq!(
        leak_of(&stderr),
        0,
        "the parameter's row frees exactly once"
    );
}

/// The s4_shadow trap: the caller's do block declares a local `p` — a
/// DIFFERENT binding than the callee's parameter `p`. The old
/// capture_owner tried the raw scope-stack index first, and the merged
/// inline stack's slot at the walk depth held the CALLER's `p`, so the
/// closure silently captured the caller's row. Measured RED against
/// the O7a binary: 999/999. Identity resolution (name + declaring
/// walk depth + generation, innermost-first) prints 10 then 999.
#[test]
fn own_o7b_cap_do_shadow_identity_capture() {
    let text = "\
local function factory(p)
  do
    local g = function() return p[0] end
    print(g())
  end
end
do
  local p = {999}
  factory({10})
  print(p[0])
end
";
    let (code, stdout, stderr) = exe_run("o7b_cap_do_shadow", text);
    assert_eq!(code, 0);
    assert_eq!(
        stdout, "10\n999\n",
        "the closure reads the PARAMETER, not the caller's shadow"
    );
    assert_eq!(leak_of(&stderr), 0, "each row frees exactly once");
}

/// The flat twin: the same caller shadow, but the closure is created
/// at the factory's TOP level — the alternate env-construction path.
/// Measured RED against the O7a binary: 999/999.
#[test]
fn own_o7b_cap_do_flat_identity_capture() {
    let text = "\
local function factory(p)
  local g = function() return p[0] end
  print(g())
end
do
  local p = {999}
  factory({10})
  print(p[0])
end
";
    let (code, stdout, stderr) = exe_run("o7b_cap_do_flat", text);
    assert_eq!(code, 0);
    assert_eq!(
        stdout, "10\n999\n",
        "the closure reads the PARAMETER, not the caller's shadow"
    );
    assert_eq!(leak_of(&stderr), 0, "each row frees exactly once");
}

// --- Card P1 (the x = f(x) self-rebind UAF / DOUBLE FREE) --------------

/// The churn helper's Lua source, shared by the P1 pins: n iterations
/// each minting a row that dies at the body's scope end — heap churn
/// so a freed header's slot gets reused (the DOUBLE FREE face needs
/// the tcache hit; a single presence-test fatal needs nothing).
const P1_CHURN: &str = "\
local function churn(n)
  local i = 0
  while i < n do
    local junk = { i + 1 }
    junk[0] = i
    i = i + 1
  end
end
";

/// The pure self-rebind: `acc = pass(acc)` — the callee returns its
/// parameter verbatim and the caller rebinds the SAME name. Measured
/// RED at 172492d: the rebind grant frees acc's row (the row the call
/// hands BACK — ret alias-of-param 0), the read dies the
/// presence-test fatal, rc 134.
#[test]
fn own_p1_self_rebind_single() {
    let text = "\
local function pass(t) return t end
local acc = {7}
acc = pass(acc)
print(acc[0])
";
    let (code, stdout, stderr) = exe_run("p1_self_single", text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert_eq!(stdout, "7\n");
    assert_eq!(leak_of(&stderr), 0, "the row frees once, at scope exit");
}

/// The loop face: `acc = pass(acc)` four times with 200-row heap
/// churn between calls. Measured RED at 172492d: the second
/// iteration's freed header is reused and the stale plan frees it
/// again — `alm fatal: DOUBLE FREE of AlmTable header`, rc 134.
#[test]
fn own_p1_self_rebind_loop_churn() {
    let text = format!(
        "\
{P1_CHURN}local function pass(t) return t end
local acc = {{7}}
local i = 0
while i < 4 do
  acc = pass(acc)
  churn(200)
  i = i + 1
end
print(acc[0])
"
    );
    let (code, stdout, stderr) = exe_run("p1_self_loop_churn", &text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert_eq!(stdout, "7\n");
    assert_eq!(leak_of(&stderr), 0, "the row frees once, at scope exit");
}

/// The multi-hop face: pass2 returns pass1(t) — the param rides two
/// frames back to the same name. Measured RED at 172492d: the same
/// rebind grant fires at the outer rebind, rc 134.
#[test]
fn own_p1_self_rebind_two_hop() {
    let text = "\
local function pass1(t) return t end
local function pass2(t) return pass1(t) end
local acc = {7}
acc = pass2(acc)
print(acc[0])
";
    let (code, stdout, stderr) = exe_run("p1_self_two_hop", text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert_eq!(stdout, "7\n");
    assert_eq!(leak_of(&stderr), 0, "the row frees once, at scope exit");
}

/// The mixed face, taken arm: maybe_pass returns `t` (the alias) or a
/// fresh ctor; the caller rebinds with keep = true. The rebind grant
/// is arm-blind — the alias arm frees the row the call handed back.
/// Measured RED at 172492d (presence-test fatal, rc 134).
#[test]
fn own_p1_self_rebind_maybe_true() {
    let text = format!(
        "\
{P1_CHURN}local function maybe_pass(t, keep)
  if keep then return t else return {{ t[0] + 1 }} end
end
local acc = {{7}}
acc = maybe_pass(acc, true)
churn(200)
print(acc[0])
"
    );
    let (code, stdout, stderr) = exe_run("p1_self_maybe_true", &text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert_eq!(stdout, "7\n");
    assert_eq!(leak_of(&stderr), 0, "the alias arm's row frees at exit");
}

/// The mixed face, untaken arm (the GREEN control): the fresh ctor is
/// the only row the program ever sees. Green before and after — the
/// guard must not disturb the arm-blind plan's correct face.
#[test]
fn own_p1_self_rebind_maybe_false() {
    let text = format!(
        "\
{P1_CHURN}local function maybe_pass(t, keep)
  if keep then return t else return {{ t[0] + 1 }} end
end
local acc = {{7}}
acc = maybe_pass(acc, false)
churn(200)
print(acc[0])
"
    );
    let (code, stdout, stderr) = exe_run("p1_self_maybe_false", &text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert_eq!(stdout, "8\n");
    assert_eq!(leak_of(&stderr), 0, "the fresh row frees at exit");
}

/// The mixed face in a loop: `acc = maybe_pass(acc, i % 2 == 0)` four
/// iterations with churn each iteration. Measured RED at 172492d
/// (iteration 0 takes the alias arm). Post-fix trace: 7 -> 8 -> 8 ->
/// 9 — prints 9, leak 0.
#[test]
fn own_p1_self_rebind_maybe_loop_churn() {
    let text = format!(
        "\
{P1_CHURN}local function maybe_pass(t, keep)
  if keep then return t else return {{ t[0] + 1 }} end
end
local acc = {{7}}
local i = 0
while i < 4 do
  acc = maybe_pass(acc, i % 2 == 0)
  churn(200)
  i = i + 1
end
print(acc[0])
"
    );
    let (code, stdout, stderr) = exe_run("p1_self_maybe_loop_churn", &text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert_eq!(stdout, "9\n");
    assert_eq!(leak_of(&stderr), 0, "each row frees exactly once");
}

/// The GREEN controls — the four faces the guard must NOT disturb:
/// the fresh-name handoff (acc2 = pass(acc)), the fresh-return
/// self-rebind (acc = make_new(acc)), the slot-borrow self-rebind
/// (r = pass(r)), and the other-param return (x = pick2(x, y)).
/// Green before and after; leak 0 each.
#[test]
fn own_p1_self_rebind_controls() {
    let fresh_name = "\
local function pass(t) return t end
local acc = {7}
local acc2 = pass(acc)
print(acc2[0])
";
    let (code, stdout, stderr) = exe_run("p1_ctl_fresh_name", fresh_name);
    assert_eq!(code, 0);
    assert_eq!(stdout, "7\n");
    assert_eq!(leak_of(&stderr), 0);

    let make_new = "\
local function make_new(t) return { t[0] + 1 } end
local acc = {7}
acc = make_new(acc)
print(acc[0])
";
    let (code, stdout, stderr) = exe_run("p1_ctl_make_new", make_new);
    assert_eq!(code, 0);
    assert_eq!(stdout, "8\n");
    assert_eq!(leak_of(&stderr), 0);

    let borrow_self = "\
local function pass(t) return t end
local a = { {7} }
local r = a[0]
r = pass(r)
print(r[0])
";
    let (code, stdout, stderr) = exe_run("p1_ctl_borrow_self", borrow_self);
    assert_eq!(code, 0);
    assert_eq!(stdout, "7\n");
    assert_eq!(leak_of(&stderr), 0);

    let two_param = "\
local function pick2(a, b) return b end
local x = {7}
local y = {9}
x = pick2(x, y)
print(x[0], y[0])
";
    let (code, stdout, stderr) = exe_run("p1_ctl_two_param", two_param);
    assert_eq!(code, 0);
    assert_eq!(stdout, "9\t9\n");
    assert_eq!(leak_of(&stderr), 0);
}

/// The cell-backed control: `acc` captured by a closure (forced
/// cell-backed) and then self-rebound. The rebind rides the owning
/// store whose runtime reclaim carries the old == new guard — verify
/// 0 UAF, 0 leak, the closure's view agrees.
#[test]
fn own_p1_self_rebind_captured() {
    let text = "\
local function pass(t) return t end
local function churn(n)
  local i = 0
  while i < n do
    local junk = { i + 1 }
    junk[0] = i
    i = i + 1
  end
end
local acc = {7}
local probe = function() return acc[0] end
acc = pass(acc)
churn(200)
print(probe())
";
    let (code, stdout, stderr) = exe_run("p1_self_captured", text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert_eq!(stdout, "7\n");
    assert_eq!(leak_of(&stderr), 0, "the captured row frees exactly once");
}

// --- Card P2a (the direct-call box-escape detached-free UAF) -----------

const P2A_CHURN: &str = "\
local function churn(n)
  local i = 0
  while i < n do
    local junk = { i + 1 }
    junk[0] = i
    i = i + 1
  end
end
";

/// The direct-call twin of pd_slot_box_escape: no `m2` alias — `h()`
/// calls `mk()` directly, so the alias-call face is out of the way and
/// the walk plans the captured carrier's DETACHED free. Measured RED at
/// 2e257f6: the detached release unboxes the inner row out of r's box
/// at h's exit and frees it (`table-free-detached` on the
/// `table-get`-ed slot row) while the returned closure still reads it —
/// `alm fatal: presence test on a released row`, rc 134.
#[test]
fn own_p2a_direct_slot_box_escape() {
    let text = "\
local function mk() return { {1} } end
local function h()
  local t = mk()
  local r = t[0]
  local g = function() print(r[0]) end
  t[0] = {9}
  return g
end
local g = h()
g()
g()
";
    let (code, stdout, stderr) = exe_run("p2a_direct_box_escape", text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert!(!stderr.contains("alm fatal:"), "{stderr}");
    assert_eq!(stdout, "1\n1\n");
}

/// The churn twin: 200-iteration heap churn between `local g = h()`
/// and the two `g()` calls. Measured RED at 2e257f6 (the same
/// presence-test fatal, on a churned heap).
#[test]
fn own_p2a_direct_slot_box_escape_churn() {
    let text = format!(
        "\
{P2A_CHURN}local function mk() return {{ {{1}} }} end
local function h()
  local t = mk()
  local r = t[0]
  local g = function() print(r[0]) end
  t[0] = {{9}}
  return g
end
local g = h()
churn(200)
g()
churn(200)
g()
"
    );
    let (code, stdout, stderr) = exe_run("p2a_direct_box_escape_churn", &text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert!(!stderr.contains("alm fatal:"), "{stderr}");
    assert_eq!(stdout, "1\n1\n");
}

/// The non-escaping control: the same shape, but `g` is called INSIDE
/// `h` and the return is an Integer — the Closure-typed escape guard
/// must not fire, and the detached plan must keep its exact face. Green
/// before and after, leak 0: the guard's suppression is escape-gated,
/// never blanket.
#[test]
fn own_p2a_direct_slot_box_nonescape_control() {
    let text = "\
local function mk() return { {1} } end
local function h()
  local t = mk()
  local r = t[0]
  local g = function() print(r[0]) end
  t[0] = {9}
  g()
  return 42
end
print(h())
";
    let (code, stdout, stderr) = exe_run("p2a_direct_box_nonescape", text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert_eq!(stdout, "1\n42\n");
    assert_eq!(
        leak_of(&stderr),
        0,
        "the non-escaping face leaks nothing: the row's free follows its reader"
    );
}

// --- Card P2b (fn_ptr propagation on LocalDecl alias copies) -----------

const P2B_CHURN: &str = "\
local function churn(n)
  local i = 0
  while i < n do
    local junk = { i + 1 }
    junk[0] = i
    i = i + 1
  end
end
";

/// The pd_escape_tbl shape through the `m2` alias, with churn after the
/// do block. Measured RED at 5885cfd: the alias call returned no ctor
/// site (resolve_fn missed on the alias binding), so the do-exit
/// planner saw no real site on `t` — the outer row and its housed {9}
/// leaked (leak 2).
#[test]
fn own_p2b_alias_call_escape_tbl_churn() {
    let text = format!(
        "\
{P2B_CHURN}local function mk() return {{ {{1}} }} end
local m2 = mk
local out = {{ {{}} }}
do
  local t = m2()
  local r = t[0]
  t[0] = {{9}}
  out[0] = r
end
churn(200)
print(out[0][0])
"
    );
    let (code, stdout, stderr) = exe_run("p2b_alias_escape_tbl", &text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert_eq!(stdout, "1\n");
    assert_eq!(
        leak_of(&stderr),
        0,
        "the alias call must land the returned row's site: the do-exit free follows"
    );
}

/// The pd_cond_rebind_true shape through the alias, churn before the
/// final read. Measured RED at 5885cfd (leak 2 — t's row + the
/// displaced inner).
#[test]
fn own_p2b_alias_call_cond_rebind_churn() {
    let text = format!(
        "\
{P2B_CHURN}local function mk() return {{ {{1}} }} end
local m2 = mk
local t = m2()
local r = t[0]
if true then
  t[0] = {{9}}
end
r = {{8}}
churn(200)
print(r[0])
print(t[0][0])
"
    );
    let (code, stdout, stderr) = exe_run("p2b_alias_cond_rebind", &text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert_eq!(stdout, "8\n9\n");
    assert_eq!(leak_of(&stderr), 0, "every row frees exactly once");
}

/// The chained alias: m3 = m2 = mk, the call through the tail. The
/// propagation must walk the chain (each hop resolves through the
/// pre-insertion scope).
#[test]
fn own_p2b_alias_call_chained() {
    let text = format!(
        "\
{P2B_CHURN}local function mk() return {{ {{1}} }} end
local m2 = mk
local m3 = m2
local out = {{ {{}} }}
do
  local t = m3()
  local r = t[0]
  t[0] = {{9}}
  out[0] = r
end
churn(200)
print(out[0][0])
"
    );
    let (code, stdout, stderr) = exe_run("p2b_alias_chained", &text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert_eq!(stdout, "1\n");
    assert_eq!(leak_of(&stderr), 0, "the chained alias lands the site too");
}

/// The alias + escaping closure (P2a's guard over the restored face):
/// pd_slot_box_escape's shape through the alias, churn between the
/// calls. The P2a escape flag must intercept the restored detached
/// face — no fatal, the residual leaks (never UAF).
#[test]
fn own_p2b_alias_call_slot_box_escape_churn() {
    let text = format!(
        "\
{P2B_CHURN}local function mk() return {{ {{1}} }} end
local m2 = mk
local function h()
  local t = m2()
  local r = t[0]
  local g = function() print(r[0]) end
  t[0] = {{9}}
  return g
end
local g = h()
churn(200)
g()
churn(200)
g()
"
    );
    let (code, stdout, stderr) = exe_run("p2b_alias_box_escape", &text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert!(!stderr.contains("alm fatal:"), "{stderr}");
    assert_eq!(stdout, "1\n1\n");
}

/// The clear/shadow controls: reassigning the alias (`m2 = other`) must
/// clear its face exactly like today, and an inner-scope self-shadow
/// (`local mk = mk`) must resolve the OUTER binding pre-insertion.
/// Green before and after, leak 0.
#[test]
fn own_p2b_alias_call_rebind_clear_control() {
    let text = "\
local function mk() return { {1} } end
local m2 = mk
local out = { {} }
do
  local t = m2()
  local r = t[0]
  t[0] = {9}
  out[0] = r
end
print(out[0][0])
";
    let (code, stdout, stderr) = exe_run("p2b_alias_clear", text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert_eq!(stdout, "1\n");
    assert_eq!(leak_of(&stderr), 0);
    // NOTE: `m2 = other` reassignment of a resolved alias is refused by
    // the divergent-expansions law (pre-existing at 5885cfd, before the
    // propagation) — the Assignment-clear path stays covered by the
    // corpus 0-diff gate, and this card never touches Assignment.

    // NOTE: the self-shadow face (`local mk = mk` inside a do, calling
    // the copy) is refused IDENTICALLY at baseline_p2a and with the
    // propagation — 'mk' is not an expansion + a read-before-value on
    // out's site — a pre-existing surface law, not a P2b regression.
    // The propagation does not alter it (verified byte-identical
    // refusals on both binaries).
}

// --- Card P1b (the multi-param mixed self-rebind refusal) --------------

const P1B_MIXED: &str =
    "local function maybe_other(a, b, flag)\n  if flag then return a else return b end\nend\n";

/// The multi-param mixed self-rebind: `x = maybe_other(x, y, flag)` —
/// the call's ret positions span {0, 1} and position 0's argument is
/// the rebound name itself. Measured at e3454b4: the program COMPILED
/// and the flag-true arm died the presence-test UAF fatal (rc 134) —
/// the killer free targets the returned row on the self arm while no
/// exit free exists for it (the P2 Phase-0c keep-push analysis). The
/// clean face is a compile-time refusal.
#[test]
fn own_p1b_multi_param_self_rebind_refused() {
    let src = SourceFile::new(
        "pin.lua",
        format!(
            "{P1B_MIXED}local x = {{7}}\nlocal y = {{9}}\nx = maybe_other(x, y, true)\nprint(x[0])\n"
        ),
    );
    let err = match pipeline::analyze_stage(&src, &Surface::default(), None, true, true) {
        Err(err) => err,
        Ok(_) => panic!("the multi-param mixed self-rebind refuses at compile time"),
    };
    let text = format!("{err:?}");
    assert!(
        text.contains("mixed ownership"),
        "the refusal names the mixed ownership: {text}"
    );
}

/// The symmetric second-position face: `y = maybe_other(x, y, flag)` —
/// position 1's argument is the rebound name. Measured at e3454b4: the
/// flag-false literal compiled and ran green, but the static ownership
/// is exactly as mixed (the flag-true arm rebinds y to x's row while
/// the plan frees the displaced row). Refused cleanly.
#[test]
fn own_p1b_multi_param_self_rebind_second_pos_refused() {
    let src = SourceFile::new(
        "pin.lua",
        format!(
            "{P1B_MIXED}local x = {{7}}\nlocal y = {{9}}\ny = maybe_other(x, y, false)\nprint(y[0])\n"
        ),
    );
    let err = match pipeline::analyze_stage(&src, &Surface::default(), None, true, true) {
        Err(err) => err,
        Ok(_) => panic!("the second-position mixed self-rebind refuses at compile time"),
    };
    let text = format!("{err:?}");
    assert!(
        text.contains("mixed ownership"),
        "the refusal names the mixed ownership: {text}"
    );
}

/// The over-refusal controls: a FRESH-LOCAL target (no self rebind),
/// the single-position non-self return (`x = pick2(x, y)` — Card P1's
/// borrowed face), and the GHOST-ONLY donor (`r = maybe_other(r, y,
/// true)` with r read from a[0] — the housing's own reclaim owns it).
/// All compile and run green, leak 0 — the refusal never fires on them.
#[test]
fn own_p1b_multi_param_non_self_control() {
    let fresh = "\
local function maybe_other(a, b, flag)
  if flag then return a else return b end
end
local x = {7}
local y = {9}
local z = maybe_other(x, y, true)
print(z[0])
print(x[0])
print(y[0])
";
    let (code, stdout, stderr) = exe_run("p1b_ctl_fresh_local", fresh);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert_eq!(stdout, "7\n7\n9\n");
    assert_eq!(leak_of(&stderr), 0);

    let single_pos = "\
local function pick2(a, b) return b end
local x = {7}
local y = {9}
x = pick2(x, y)
print(x[0])
print(y[0])
";
    let (code, stdout, stderr) = exe_run("p1b_ctl_single_pos", single_pos);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert_eq!(stdout, "9\n9\n");
    assert_eq!(leak_of(&stderr), 0);

    let ghost_donor = "\
local function maybe_other(a, b, flag)
  if flag then return a else return b end
end
local a = { {1} }
local r = a[0]
local y = {9}
r = maybe_other(r, y, true)
print(r[0])
";
    let (code, stdout, stderr) = exe_run("p1b_ctl_ghost_donor", ghost_donor);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert_eq!(stdout, "1\n");
    assert_eq!(
        leak_of(&stderr),
        0,
        "the ghost-only donor rides the housing's reclaim — no UAF, no leak"
    );
}

// --- Card P2e: the nested-return slot-box escape (UAF-s3) and the
// no-overwrite escape (UAF-s5) — RED-first against 27a734a, where both
// faces die `alm fatal: presence test on a released row` (rc 134). ----

/// UAF-s3: the Slot-shaped pending death's row escapes through a
/// closure returned through a NESTED call (`w() -> return h()`). At
/// 27a734a the checker registers the nested expansion's inner call and
/// closure creation under the OUTERMOST expansion instance
/// (`instance_stack.first()`), h's own solve finds no callee children,
/// the slot evidence never lands (`borrowed []`), the store's
/// displace-keep is unplanned, and the displaced row is freed at the
/// store while `g` still reads it.
#[test]
fn own_p2e_nested_return_slot_box_escape() {
    let alias = "\
local function mk() return { {1} } end
local m2 = mk
local function h()
  local t = m2()
  local r = t[0]
  local g = function() print(r[0]) end
  t[0] = {9}
  return g
end
local function w()
  return h()
end
local g = w()
g()
g()
";
    let (code, stdout, stderr) = exe_run("p2e_nested_alias", alias);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert!(
        !stderr.contains("alm fatal:"),
        "the nested-return face must not UAF: {stderr}"
    );
    assert_eq!(stdout, "1\n1\n");
    assert!(
        leak_of(&stderr) <= 1,
        "the escaped row may keep the catalogued residual, never a UAF: {stderr}"
    );

    let direct = "\
local function mk() return { {1} } end
local function h()
  local t = mk()
  local r = t[0]
  local g = function() print(r[0]) end
  t[0] = {9}
  return g
end
local function w()
  return h()
end
local g = w()
g()
g()
";
    let (code, stdout, stderr) = exe_run("p2e_nested_direct", direct);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert!(
        !stderr.contains("alm fatal:"),
        "the direct nested-return face must not UAF: {stderr}"
    );
    assert_eq!(stdout, "1\n1\n");
    assert!(
        leak_of(&stderr) <= 1,
        "the escaped row may keep the catalogued residual, never a UAF: {stderr}"
    );
}

/// The churn twin of `own_p2e_nested_return_slot_box_escape`: 200
/// iterations of heap churn between the calls (the P2A_CHURN helper).
#[test]
fn own_p2e_nested_return_slot_box_escape_churn() {
    let text = format!(
        "\
{P2A_CHURN}local function mk() return {{ {{1}} }} end
local m2 = mk
local function h()
  local t = m2()
  local r = t[0]
  local g = function() print(r[0]) end
  t[0] = {{9}}
  return g
end
local function w()
  return h()
end
local g = w()
churn(200)
g()
churn(200)
g()
"
    );
    let (code, stdout, stderr) = exe_run("p2e_nested_churn", &text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert!(
        !stderr.contains("alm fatal:"),
        "the churned nested-return face must not UAF: {stderr}"
    );
    assert_eq!(stdout, "1\n1\n");
}

/// UAF-s5: the Slot-shaped pending death's row escapes through a
/// returned closure with NO overwrite — the row is still inside the
/// dying housing's slot, the return edge's plain free carries no keep,
/// and the housing's sweep frees the row under the closure. RED-first
/// at 27a734a (rc 134, alias and direct twins).
#[test]
fn own_p2e_slot_box_escape_no_overwrite() {
    let alias = "\
local function mk() return { {1} } end
local m2 = mk
local function h()
  local t = m2()
  local r = t[0]
  local g = function() print(r[0]) end
  return g
end
local g = h()
g()
g()
";
    let (code, stdout, stderr) = exe_run("p2e_no_overwrite_alias", alias);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert!(
        !stderr.contains("alm fatal:"),
        "the no-overwrite escape must not free the captured row: {stderr}"
    );
    assert_eq!(stdout, "1\n1\n");
    assert!(
        leak_of(&stderr) <= 1,
        "the spared row may keep the catalogued residual, never a UAF: {stderr}"
    );

    let direct = "\
local function mk() return { {1} } end
local function h()
  local t = mk()
  local r = t[0]
  local g = function() print(r[0]) end
  return g
end
local g = h()
g()
g()
";
    let (code, stdout, stderr) = exe_run("p2e_no_overwrite_direct", direct);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert!(
        !stderr.contains("alm fatal:"),
        "the direct no-overwrite escape must not free the captured row: {stderr}"
    );
    assert_eq!(stdout, "1\n1\n");
    assert!(
        leak_of(&stderr) <= 1,
        "the spared row may keep the catalogued residual, never a UAF: {stderr}"
    );
}

/// The churn twin of `own_p2e_slot_box_escape_no_overwrite`.
#[test]
fn own_p2e_slot_box_escape_no_overwrite_churn() {
    let text = format!(
        "\
{P2A_CHURN}local function mk() return {{ {{1}} }} end
local m2 = mk
local function h()
  local t = m2()
  local r = t[0]
  local g = function() print(r[0]) end
  return g
end
local g = h()
churn(200)
g()
churn(200)
g()
"
    );
    let (code, stdout, stderr) = exe_run("p2e_no_overwrite_churn", &text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert!(
        !stderr.contains("alm fatal:"),
        "the churned no-overwrite escape must not free the captured row: {stderr}"
    );
    assert_eq!(stdout, "1\n1\n");
}

/// The non-escape control: the closure never leaves `h` (called
/// inside, then a scalar return) and the housing is never overwritten.
/// The row's free follows its reader — no UAF AND no leak (the P2e-2
/// keep extension must be gated on the Closure-typed return so this
/// face stays exactly as green as today).
#[test]
fn own_p2e_slot_box_nonescape_no_overwrite_control() {
    let text = "\
local function mk() return { {1} } end
local m2 = mk
local function h()
  local t = m2()
  local r = t[0]
  local g = function() print(r[0]) end
  g()
  return 0
end
h()
";
    let (code, stdout, stderr) = exe_run("p2e_nonescape_control", text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert!(!stderr.contains("alm fatal:"), "{stderr}");
    assert_eq!(stdout, "1\n");
    assert_eq!(
        leak_of(&stderr),
        0,
        "the non-escaping closure's row frees with its housing: {stderr}"
    );
}

/// The outer-housing control (s6): the captured row's housing is a
/// root binding that outlives the closure — the escape face is leak-0
/// clean today and must stay so (the P2e keep extension only touches
/// dying housings on the return edge).
#[test]
fn own_p2e_outer_t_capture_control() {
    let text = "\
local t = { {1} }
local function h()
  local r = t[0]
  local g = function() print(r[0]) end
  return g
end
local g = h()
g()
g()
print(t[0][0])
";
    let (code, stdout, stderr) = exe_run("p2e_outer_t_control", text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert!(!stderr.contains("alm fatal:"), "{stderr}");
    assert_eq!(stdout, "1\n1\n1\n");
    assert_eq!(
        leak_of(&stderr),
        0,
        "the outer-housing escape face stays leak-0: {stderr}"
    );
}

// --- Card P2c: the anonymous conditional-return residual
// (`pd_cond_return_remap`, leak 1 → 0). RED-first against the P2e
// build: the untaken arm's keep-spared row is never displaced, so the
// statement-end `table-free-detached` silently no-ops and the row
// leaks. The fix upgrades the rematched death to an unconditional free
// exactly when the row was orphaned at the return edge (kept only by
// the return's escape keep, no facts-known co-owner). ----------------

/// The corpus face under churn AND with runtime-variable conditions:
/// both instances must reach leak 0 (the unconditional orphan free)
/// with the exact `1\n1\n` stdout.
#[test]
fn own_p2c_cond_return_anon_churn() {
    let mut text = String::new();
    text.push_str(P2A_CHURN);
    text.push_str(
        "\
local function mk() return { {1} } end
local m2 = mk
local function h(c)
  local t = m2()
  local r = t[0]
  if c then
    t[0] = {9}
  end
  return r
end
churn(200)
print(h(true)[0])
churn(200)
print(h(false)[0])
local zero = ({0})[0]
print(h(zero == 0)[0])
print(h(zero == 1)[0])
",
    );
    let (code, stdout, stderr) = exe_run("p2c_anon_churn", &text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert!(!stderr.contains("alm fatal:"), "{stderr}");
    assert_eq!(stdout, "1\n1\n1\n1\n");
    assert_eq!(
        leak_of(&stderr),
        0,
        "the anonymous orphaned return-death must free its row: {stderr}"
    );
}

/// The direct-call twin (no `m2` alias): same leak-0 requirement.
#[test]
fn own_p2c_direct_cond_return_anon() {
    let text = "\
local function mk() return { {1} } end
local function h(c)
  local t = mk()
  local r = t[0]
  if c then
    t[0] = {9}
  end
  return r
end
print(h(true)[0])
print(h(false)[0])
";
    let (code, stdout, stderr) = exe_run("p2c_direct_anon", text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert!(!stderr.contains("alm fatal:"), "{stderr}");
    assert_eq!(stdout, "1\n1\n");
    assert_eq!(
        leak_of(&stderr),
        0,
        "the direct anonymous orphaned return-death must free its row: {stderr}"
    );
}

/// The co-housing counterfactuals: the returned row's housing is a
/// LIVE outer/param table (never orphaned at the edge) — the deferred
/// death must stay the conditional detached free (a silent no-op
/// there), the housing's own sweep frees the row, and every face
/// stays leak-0 with its exact stdout. These are the faces the
/// orphaned predicate must NOT upgrade.
#[test]
fn own_p2c_outer_and_param_housing_counterfactuals() {
    let c1 = "\
local t = { {1} }
local function h(c)
  local r = t[0]
  if c then t[0] = {9} end
  return r
end
print(h(false)[0])
print(t[0][0])
";
    let (code, stdout, stderr) = exe_run("p2c_c1_outer_anon", c1);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert_eq!(stdout, "1\n1\n");
    assert_eq!(leak_of(&stderr), 0, "{stderr}");

    let c3 = "\
local t = { {1} }
local function h(c)
  local r = t[0]
  if c then t[0] = {9} end
  return r
end
print(h(true)[0])
print(t[0][0])
";
    let (code, stdout, stderr) = exe_run("p2c_c3_outer_true", c3);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert_eq!(stdout, "1\n9\n");
    assert_eq!(leak_of(&stderr), 0, "{stderr}");

    let c4 = "\
local function h(t, c)
  local r = t[0]
  if c then t[0] = {9} end
  return r
end
local t = { {1} }
print(h(t, false)[0])
print(t[0][0])
";
    let (code, stdout, stderr) = exe_run("p2c_c4_param_anon", c4);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert_eq!(stdout, "1\n1\n");
    assert_eq!(leak_of(&stderr), 0, "{stderr}");

    let c6 = "\
local outer = { {2} }
local function mk() return { {1} } end
local m2 = mk
local function h(c, pick_local)
  local t = m2()
  local r = outer[0]
  if pick_local then r = t[0] end
  if c then t[0] = {9} end
  return r
end
print(h(false, false)[0])
print(outer[0][0])
";
    let (code, stdout, stderr) = exe_run("p2c_c6_mixed_anon", c6);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert_eq!(stdout, "2\n2\n");
    assert_eq!(leak_of(&stderr), 0, "{stderr}");
}

// --- Pre-commit hardening pass: the diff-audit findings. -------------

/// Diff-audit Finding 1 (the confirmed UAF): a borrower of an outer
/// housing's row whose store the UNTAKEN arm owns, aliased into a
/// second binding before the return. The declare_var inheritance
/// (`local r2 = r`) and the update_var rebind (`r2 = r` after `local
/// r2 = {0}`) both re-key the rematched death onto the alias; a
/// re-key that wipes the displaced-origin evidence made the edge's
/// dying-sweep test vacuously true and the caller's statement end
/// freed a row still housed in the live `outer`. RED-first at the
/// pre-hardening tree (`rc 134` on the update_var variant).
#[test]
fn own_p2c_outer_borrow_alias_return_no_uaf() {
    let alias_decl = "\
local outer = { {1} }
local function h(c)
  local r = outer[0]
  if c then outer[0] = {9} end
  local r2 = r
  return r2
end
print(h(false)[0])
print(outer[0][0])
";
    let (code, stdout, stderr) = exe_run("p2c_borrow_alias_decl", alias_decl);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert!(!stderr.contains("alm fatal:"), "{stderr}");
    assert_eq!(stdout, "1\n1\n");
    assert_eq!(leak_of(&stderr), 0, "{stderr}");

    let rebind = "\
local outer = { {1} }
local function h(c)
  local r = outer[0]
  if c then outer[0] = {9} end
  local r2 = {0}
  r2 = r
  return r2
end
print(h(false)[0])
print(outer[0][0])
";
    let (code, stdout, stderr) = exe_run("p2c_borrow_alias_rebind", rebind);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert!(
        !stderr.contains("alm fatal:"),
        "the rebind-aliased outer-borrow face must not free outer's row: {stderr}"
    );
    assert_eq!(stdout, "1\n1\n");
    assert_eq!(leak_of(&stderr), 0, "{stderr}");
}

/// Diff-audit Finding 3's witnesses: the conditional-overwrite escape
/// (the store rides the taken arm only) and the mixed scalar/table
/// capture. The escape keep must spare the captured row on BOTH the
/// plain lane and the keep lane of the return edge — no fatal, the
/// closures read their rows.
#[test]
fn own_p2e_slot_box_escape_cond_overwrite() {
    let cond_overwrite = "\
local function mk() return { {1} } end
local m2 = mk
local function h(c)
  local t = m2()
  local r = t[0]
  local g = function() print(r[0]) end
  if c then t[0] = {9} end
  return g
end
local g1 = h(true)
g1()
local g2 = h(false)
g2()
";
    let (code, stdout, stderr) = exe_run("p2e_cond_overwrite", cond_overwrite);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert!(
        !stderr.contains("alm fatal:"),
        "the conditional-overwrite escape must not free the captured row: {stderr}"
    );
    assert_eq!(stdout, "1\n1\n");

    let mixed_captures = "\
local function mk() return { {1} } end
local function h()
  local n = 7
  local t = mk()
  local r = t[0]
  local g = function() print(n + r[0]) end
  return g
end
local g = h()
g()
g()
";
    let (code, stdout, stderr) = exe_run("p2e_mixed_captures", mixed_captures);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert!(
        !stderr.contains("alm fatal:"),
        "the mixed-capture escape must not free the captured row: {stderr}"
    );
    assert_eq!(stdout, "8\n8\n");
}

/// Diff-audit Finding 2's witnesses: the mixed-housing helper on all
/// four `(c, pick_local)` arms (the orphan upgrade must fire on none
/// of them — every arm's row is co-housed in the live `outer` or
/// flow-joined), plus the rebind-existing-local twin. No fatal, exact
/// stdout. (The `(false, true)` arm keeps the catalogued detached
/// residual: the flow-joined borrower also holds the undisplaced
/// outer row, so the upgrade correctly declines.)
#[test]
fn own_p2c_mixed_housing_all_four_arms() {
    let text = "\
local outer = { {2} }
local function mk() return { {1} } end
local m2 = mk
local function h(c, pick_local)
  local t = m2()
  local r = outer[0]
  if pick_local then r = t[0] end
  if c then t[0] = {9} end
  return r
end
print(h(false, false)[0])
print(outer[0][0])
print(h(false, true)[0])
print(outer[0][0])
print(h(true, false)[0])
print(outer[0][0])
print(h(true, true)[0])
print(outer[0][0])
local r = {0}
r = h(false, false)
print(r[0])
r = h(true, true)
print(r[0])
";
    let (code, stdout, stderr) = exe_run("p2c_four_arms", text);
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert!(
        !stderr.contains("alm fatal:"),
        "no mixed-housing arm may free outer's row: {stderr}"
    );
    assert_eq!(stdout, "2\n2\n1\n2\n2\n2\n1\n2\n2\n1\n");
}

// --- Card P3a (the Keep::Ghost lowerer ICE + the captured BoxedOwner
// --- double free) -----------------------------------------------------
//
// P3a-3 RESIDUAL (documented, out of this card's scope): the
// store-displacement death of a row whose housing DIES before a later
// housing of the same shared ghost fires after the housing's teardown
// ("alm fatal: release of an already released row — a borrower's death
// reached a row its housing freed first"); the for-desugar spelling
// additionally trips a backend dominance abort (the death's detached
// free rides a register defined inside the loop body). Every one of
// these faces ICE'd pre-fix (never reachable), the death/housing
// arbitration is register-identity-based and misses across the call's
// result phi, and fixing it means re-planning the pending-death
// machinery's row identity — a design-level change behind the frozen
// golden wall. The churn pins below exercise the compiling faces; the
// store-churn faces are covered by the two-alive-housings control.

/// The shared `h` helper source (the pd_cond base): `h(c)` returns the
/// row read out of its dying local table, conditionally storing a fresh
/// row into the slot first.
const P3A_BASE: &str = "local function mk() return { {1} } end\nlocal m2 = mk\nlocal function h(c)\n  local t = m2()\n  local r = t[0]\n  if c then t[0] = {9} end\n  return r\nend\n";

/// The direct-`mk` `h` helper (no alias, unconditional or absent store).
const P3A_DIRECT_STORE: &str = "local function mk() return { {1} } end\nlocal function h()\n  local t = mk()\n  local r = t[0]\n  t[0] = {9}\n  return r\nend\n";
const P3A_DIRECT_NOSTORE: &str = "local function mk() return { {1} } end\nlocal function h()\n  local t = mk()\n  local r = t[0]\n  return r\nend\n";

/// Builds the source standalone and returns the compile stderr — the
/// REFUSE faces' receipt (the build must fail with the pinned line).
fn exe_build_refusal(name: &str, source: &str) -> String {
    let dir = std::env::temp_dir().join(format!("alm_p3a_{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join(format!("{name}.lua"));
    std::fs::write(&src, source).unwrap();
    let built = std::process::Command::new(common::alm_bin_beside_tests())
        .arg("--exe")
        .arg("-o")
        .arg(dir.join("pin.bin"))
        .arg(&src)
        .output()
        .expect("the alm binary runs");
    assert!(
        !built.status.success(),
        "{name}: the build was expected to refuse, rc {:?}: {}",
        built.status.code(),
        String::from_utf8_lossy(&built.stdout)
    );
    String::from_utf8_lossy(&built.stderr).to_string()
}

/// Card P3a-1: the call result housed DIRECTLY into a table ctor
/// element or an index-assign value slot must compile, print the
/// housed row's field, and leak nothing — on both conditional arms
/// (the store's displaced row and the no-store row).
#[test]
fn own_p3a_ctor_and_slot_housing_cond_return() {
    let faces: [(&str, &str); 6] = [
        ("ice_1", "local x = { h(true) }\nprint(x[0][0])\n"),
        ("ice_2", "local x = { h(false) }\nprint(x[0][0])\n"),
        (
            "ice_3",
            "local a = { {0} }\na[0] = h(true)\nprint(a[0][0])\n",
        ),
        (
            "ice_4",
            "local a = { {0} }\na[0] = h(false)\nprint(a[0][0])\n",
        ),
        ("ice_5", "local x = { h() }\nprint(x[0][0])\n"),
        ("ice_6", "local x = { h() }\nprint(x[0][0])\n"),
    ];
    for (name, body) in faces {
        let source = match name {
            "ice_5" => format!("{P3A_DIRECT_STORE}{body}"),
            "ice_6" => format!("{P3A_DIRECT_NOSTORE}{body}"),
            _ => format!("{P3A_BASE}{body}"),
        };
        let (code, stdout, stderr) = exe_run(name, &source);
        assert_eq!(code, 0, "{name}: rc {code}: {stderr}");
        assert_eq!(stdout, "1\n", "{name}: stdout {stdout:?}");
        assert_eq!(leak_of(&stderr), 0, "{name}: leak: {stderr}");
    }
}

/// Card P3a-1: the call result bound to a plain local FIRST, then
/// housed — both arms. The stale `detached` flag on the h(true) arm
/// (the displaced row) must not turn into a fatal either.
#[test]
fn own_p3a_bound_local_then_housing_both_arms() {
    let faces: [(&str, &str); 4] = [
        (
            "ice_8",
            "local r = h(false)\nlocal x = { r }\nprint(x[0][0])\n",
        ),
        (
            "ice_8_true",
            "local r = h(true)\nlocal x = { r }\nprint(x[0][0])\n",
        ),
        (
            "ice_9",
            "local r = h(false)\nlocal a = { {0} }\na[0] = r\nprint(a[0][0])\n",
        ),
        (
            "ice_9_true",
            "local r = h(true)\nlocal a = { {0} }\na[0] = r\nprint(a[0][0])\n",
        ),
    ];
    for (name, body) in faces {
        let source = format!("{P3A_BASE}{body}");
        let (code, stdout, stderr) = exe_run(name, &source);
        assert_eq!(code, 0, "{name}: rc {code}: {stderr}");
        assert_eq!(stdout, "1\n", "{name}: stdout {stdout:?}");
        assert_eq!(leak_of(&stderr), 0, "{name}: leak: {stderr}");
    }
}

/// Card P3a-1: two calls whose returned rows share ONE minted ghost id
/// must each house their OWN row (the second capture must not grab the
/// first call's stale register), plus a 200-iteration heap-churn loop
/// alternating both arms.
#[test]
fn own_p3a_two_calls_shared_ghost_and_churn() {
    let two_calls = format!(
        "{P3A_DIRECT_NOSTORE}local x1 = {{ h() }}\nlocal x2 = {{ h() }}\nprint(x1[0][0])\nprint(x2[0][0])\n"
    );
    let (code, stdout, stderr) = exe_run("ice_15", &two_calls);
    assert_eq!(code, 0, "ice_15: rc {code}: {stderr}");
    assert_eq!(stdout, "1\n1\n", "ice_15: stdout {stdout:?}");
    assert_eq!(leak_of(&stderr), 0, "ice_15: leak: {stderr}");

    // The 200-iteration churn (the no-store h: the shared ghost housed
    // 200 times — Call 2 never grabs Call 1's stale register). The
    // conditional-store churn is the P3a-3 residual (see the header).
    let churn = format!(
        "{P3A_DIRECT_NOSTORE}local function once()\n  local x = {{ h() }}\n  return x[0][0]\nend\nlocal bad = 0\nfor i = 0, 199 do\n  if once() ~= 1 then bad = bad + 1 end\nend\nif bad == 0 then print(\"ok\") else print(bad) end\n"
    );
    let (code, stdout, stderr) = exe_run("p3a_churn_two_calls", &churn);
    assert_eq!(code, 0, "churn: rc {code}: {stderr}");
    assert_eq!(stdout, "ok\n", "churn: stdout {stdout:?}");
    assert_eq!(leak_of(&stderr), 0, "churn: leak: {stderr}");
}

/// Card P3a-1: multiple returns in `h` (only one carrying the housed
/// ghost), the housing INSIDE `h` (same-scope — the keep stays planned
/// and must resolve), and the early return before the inner housing.
#[test]
fn own_p3a_multi_return_and_inner_housing_controls() {
    let mk = "local function mk() return { {1} } end\n";
    let h16 = "local function h(c)\n  local t = mk()\n  local r = t[0]\n  if c then return r end\n  return {9}\nend\n";
    let (code, stdout, stderr) = exe_run(
        "ice_16_true",
        &format!("{mk}{h16}local x = {{ h(true) }}\nprint(x[0][0])\n"),
    );
    assert_eq!(code, 0, "ice_16_true: rc {code}: {stderr}");
    assert_eq!(stdout, "1\n", "ice_16_true: stdout {stdout:?}");
    assert_eq!(leak_of(&stderr), 0, "ice_16_true: leak: {stderr}");

    let (code, stdout, stderr) = exe_run(
        "ice_16_false",
        &format!("{mk}{h16}local x = {{ h(false) }}\nprint(x[0][0])\n"),
    );
    assert_eq!(code, 0, "ice_16_false: rc {code}: {stderr}");
    assert_eq!(stdout, "9\n", "ice_16_false: stdout {stdout:?}");
    assert_eq!(leak_of(&stderr), 0, "ice_16_false: leak: {stderr}");

    // The inner-housing face: the housing INSIDE `h` whose row escapes
    // by return, called twice. This is the PRE-EXISTING
    // already-released-with-its-housing doctrine (measured identical on
    // the pristine p1b baseline — the housing's death claims the ghost
    // and a later read refuses); the fix must not shift it.
    let inner = format!(
        "{mk}local function h()\n  local t = mk()\n  local r = t[0]\n  local x = {{ r }}\n  return x\nend\nlocal a = h()\nlocal b = h()\nprint(a[0][0])\nprint(b[0][0])\n"
    );
    let stderr = exe_build_refusal("p3a_inner_housing", &inner);
    assert!(
        stderr.contains("this row was already released with its housing"),
        "inner: the pinned refusal line: {stderr}"
    );

    // The same-scope inner-housing CONTROL: the housed row is read
    // through its housing INSIDE `h`, before the housing dies — the
    // same-scope keep resolves, the exe runs clean.
    let inner_scalar = format!(
        "{mk}local function h()\n  local t = mk()\n  local r = t[0]\n  local x = {{ r }}\n  return x[0][0]\nend\nprint(h())\n"
    );
    let (code, stdout, stderr) = exe_run("p3a_inner_housing_scalar", &inner_scalar);
    assert_eq!(code, 0, "inner_scalar: rc {code}: {stderr}");
    assert_eq!(stdout, "1\n", "inner_scalar: stdout {stdout:?}");
    assert_eq!(leak_of(&stderr), 0, "inner_scalar: leak: {stderr}");

    // The early-return face: the housing on the false arm only, the
    // true arm returning a fresh ctor — the same pre-existing doctrine
    // refuses the second call's read (p1b-identical).
    let early = format!(
        "{mk}local function h(c)\n  local t = mk()\n  local r = t[0]\n  if c then return {{ {{9}} }} end\n  local x = {{ r }}\n  return x\nend\nlocal a = h(true)\nlocal b = h(false)\nprint(a[0][0])\nprint(b[0][0])\n"
    );
    let stderr = exe_build_refusal("p3a_early_return", &early);
    assert!(
        stderr.contains("this row was already released with its housing"),
        "early: the pinned refusal line: {stderr}"
    );
}

/// Card P3a-2: the captured (`BoxedOwner`) outer's cell teardown must
/// honor the housed row's keep — both spellings (ctor housing and slot
/// store), both arms, plus a 200-iteration heap-churn loop. No
/// `alm fatal:` DOUBLE FREE, leak 0.
#[test]
fn own_p3a_captured_outer_housing_no_double_free() {
    let outer_h = "local outer = { {1} }\nlocal function h(c)\n  local r = outer[0]\n  if c then outer[0] = {9} end\n  return r\nend\n";
    let (code, stdout, stderr) = exe_run(
        "ice_11_false",
        &format!("{outer_h}local x = {{ h(false) }}\nprint(x[0][0])\nprint(outer[0][0])\n"),
    );
    assert_eq!(code, 0, "ice_11_false: rc {code}: {stderr}");
    assert_eq!(stdout, "1\n1\n", "ice_11_false: stdout {stdout:?}");
    assert_eq!(leak_of(&stderr), 0, "ice_11_false: leak: {stderr}");

    let (code, stdout, stderr) = exe_run(
        "ice_11_true",
        &format!("{outer_h}local x = {{ h(true) }}\nprint(x[0][0])\nprint(outer[0][0])\n"),
    );
    assert_eq!(code, 0, "ice_11_true: rc {code}: {stderr}");
    assert_eq!(stdout, "1\n9\n", "ice_11_true: stdout {stdout:?}");
    assert_eq!(leak_of(&stderr), 0, "ice_11_true: leak: {stderr}");

    let (code, stdout, stderr) = exe_run(
        "ice_12_false",
        &format!(
            "{outer_h}local a = {{ {{0}} }}\na[0] = h(false)\nprint(a[0][0])\nprint(outer[0][0])\n"
        ),
    );
    assert_eq!(code, 0, "ice_12_false: rc {code}: {stderr}");
    assert_eq!(stdout, "1\n1\n", "ice_12_false: stdout {stdout:?}");
    assert_eq!(leak_of(&stderr), 0, "ice_12_false: leak: {stderr}");

    let (code, stdout, stderr) = exe_run(
        "ice_12_true",
        &format!(
            "{outer_h}local a = {{ {{0}} }}\na[0] = h(true)\nprint(a[0][0])\nprint(outer[0][0])\n"
        ),
    );
    assert_eq!(code, 0, "ice_12_true: rc {code}: {stderr}");
    assert_eq!(stdout, "1\n9\n", "ice_12_true: stdout {stdout:?}");
    assert_eq!(leak_of(&stderr), 0, "ice_12_true: leak: {stderr}");

    // The two-alive-housings control: BOTH call results housed and kept
    // alive to the root exit — the shared ghost's two captures each
    // hold their own row, the store's displaced row spared by the
    // housing keep. (The died-housing churn is the P3a-3 residual; see
    // the header.)
    let twostore = format!(
        "{P3A_BASE}local x1 = {{ h(true) }}\nlocal x2 = {{ h(false) }}\nprint(x1[0][0])\nprint(x2[0][0])\n"
    );
    let (code, stdout, stderr) = exe_run("p3a_two_alive_store_housings", &twostore);
    assert_eq!(code, 0, "twostore: rc {code}: {stderr}");
    assert_eq!(stdout, "1\n1\n", "twostore: stdout {stdout:?}");
    assert_eq!(leak_of(&stderr), 0, "twostore: leak: {stderr}");
}

/// Card P3a-2 controls: the uncaptured outer face (the keep already
/// renders pre-fix — it must stay green) and the captured face inside
/// a non-root `do` block (the cell dies at the block's pop, so the
/// NON-root cell teardown must honor the keep too).
#[test]
fn own_p3a_captured_outer_nested_scope_and_uncaptured_control() {
    let uncaptured = "local outer = { {1} }\nlocal r = outer[0]\nlocal x = { r }\nprint(x[0][0])\nprint(outer[0][0])\n";
    let (code, stdout, stderr) = exe_run("ice_11_uncaptured", uncaptured);
    assert_eq!(code, 0, "uncaptured: rc {code}: {stderr}");
    assert_eq!(stdout, "1\n1\n", "uncaptured: stdout {stdout:?}");
    assert_eq!(leak_of(&stderr), 0, "uncaptured: leak: {stderr}");

    let nested = "do\n  local outer = { {1} }\n  local function h(c)\n    local r = outer[0]\n    if c then outer[0] = {9} end\n    return r\n  end\n  local x = { h(false) }\n  print(x[0][0])\n  print(outer[0][0])\nend\n";
    let (code, stdout, stderr) = exe_run("p3a_nested_do_captured", nested);
    assert_eq!(code, 0, "nested: rc {code}: {stderr}");
    assert_eq!(stdout, "1\n1\n", "nested: stdout {stdout:?}");
    assert_eq!(leak_of(&stderr), 0, "nested: leak: {stderr}");
}

// --- Card P3b (the keep_deaths scope-index unification) --------------

/// Card P3b's runtime witness: builds the source standalone and runs
/// the exe WITHOUT asserting the build first — the for-body faces'
/// pre-fix failure IS the clang dominance abort, so the build's own
/// verdict is data. Returns (build_ok, build_stderr, rc, stdout,
/// stderr); rc/stdout/stderr are empty when the build failed.
fn p3b_run(name: &str, source: &str) -> (bool, String, i32, String, String) {
    let dir = std::env::temp_dir().join(format!("alm_p3b_{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join(format!("{name}.lua"));
    std::fs::write(&src, source).unwrap();
    let built = std::process::Command::new(common::alm_bin_beside_tests())
        .arg("--exe")
        .arg("-o")
        .arg(dir.join("pin.bin"))
        .arg(&src)
        .output()
        .expect("the alm binary runs");
    let build_ok = built.status.success();
    let build_stderr = String::from_utf8_lossy(&built.stderr).to_string();
    if !build_ok {
        return (false, build_stderr, -1, String::new(), String::new());
    }
    let run = std::process::Command::new(dir.join("pin.bin"))
        .output()
        .expect("the exe runs");
    (
        true,
        build_stderr,
        run.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&run.stdout).to_string(),
        String::from_utf8_lossy(&run.stderr).to_string(),
    )
}

/// The green-path assertion every P3b pin leans on: the build
/// succeeds (zero clang dominance aborts), the run is rc 0, the
/// stdout is exact, the leak census is exact, and no fatal fired.
fn p3b_assert_green(name: &str, source: &str, want_stdout: &str, want_leak: u32) {
    let (build_ok, build_err, code, stdout, stderr) = p3b_run(name, source);
    assert!(
        build_ok,
        "{name}: the build must succeed (no clang dominance abort): {build_err}"
    );
    assert_eq!(code, 0, "{name}: rc {code}: {stderr}");
    assert_eq!(stdout, want_stdout, "{name}: stdout {stdout:?}");
    assert_eq!(leak_of(&stderr), want_leak, "{name}: leak: {stderr}");
    assert!(!stderr.contains("alm fatal:"), "{name}: fatal: {stderr}");
}

/// The 200-iteration heap-churn prefix: silent fresh-ctor mint/drop
/// per iteration (no housing, no call) — allocator pressure before
/// the pinned face, zero stdout noise.
const P3B_CHURN: &str = "for i = 1, 200 do\n  local junk = {1}\nend\n";

/// Card P3b pin 1: the `do`-block housing faces run to completion
/// with the row freed exactly once. Pre-fix, every face dies at the
/// do-exit with `alm fatal: release of an already released row` (the
/// stale walk-depth-keyed death fires on the pre-phi register after
/// the housing's sweep); post-fix the rematch lands (the registration
/// key is the expansion's scope index, `>= frame.base`), the housing
/// claim drop removes the `$ret#` entry, and the do-pop fires nothing.
#[test]
fn own_p3b_do_block_housing_no_double_release() {
    // q3b_1: the ctor housing, true arm.
    p3b_assert_green(
        "p3b_q3b_1",
        &format!("{P3A_BASE}do\n  local x = {{ h(true) }}\n  print(x[0][0])\nend\n"),
        "1\n",
        0,
    );
    // q3b_2: the ctor housing, false arm.
    p3b_assert_green(
        "p3b_q3b_2",
        &format!("{P3A_BASE}do\n  local x = {{ h(false) }}\n  print(x[0][0])\nend\n"),
        "1\n",
        0,
    );
    // q3b_3: the slot housing, true arm.
    p3b_assert_green(
        "p3b_q3b_3",
        &format!(
            "{P3A_BASE}do\n  local a = {{ {{0}} }}\n  a[0] = h(true)\n  print(a[0][0])\nend\n"
        ),
        "1\n",
        0,
    );
    // q3b_4: the bound-local housing.
    p3b_assert_green(
        "p3b_q3b_4",
        &format!("{P3A_BASE}do\n  local r = h(true)\n  local x = {{ r }}\n  print(x[0][0])\nend\n"),
        "1\n",
        0,
    );
    // The slot housing, false arm.
    p3b_assert_green(
        "p3b_q3b_3_false",
        &format!(
            "{P3A_BASE}do\n  local a = {{ {{0}} }}\n  a[0] = h(false)\n  print(a[0][0])\nend\n"
        ),
        "1\n",
        0,
    );
    // The 200-iteration heap-churn variant: allocator pressure before
    // the fatal face.
    p3b_assert_green(
        "p3b_q3b_1_churn",
        &format!("{P3A_BASE}{P3B_CHURN}do\n  local x = {{ h(true) }}\n  print(x[0][0])\nend\n"),
        "1\n",
        0,
    );
}

/// Card P3b pin 2: the for-loop bodies build (zero clang dominance
/// aborts), run, and free every row. Pre-fix, the stale death fires at
/// the wrap-do's pop — the loop-exit edge — on the pre-phi register
/// the zero-iteration path never defines; post-fix the death rides
/// the body-local's own scope-index key and the per-iteration pop
/// drops it covered. (The default lane's for-limit is EXCLUSIVE:
/// `for i = 1, 3` iterates i = 1, 2 — the expected stdouts below are
/// the default lane's, measured against `cases/for_limit_edge`.)
#[test]
fn own_p3b_for_loop_bound_and_break_no_dominance_abort() {
    // q3b_12: the bound no-housing body, true arm.
    p3b_assert_green(
        "p3b_q3b_12",
        &format!("{P3A_BASE}for i = 1, 3 do\n  local r = h(true)\n  print(r[0])\nend\n"),
        "1\n1\n",
        0,
    );
    // The h(false) variant.
    p3b_assert_green(
        "p3b_q3b_12_false",
        &format!("{P3A_BASE}for i = 1, 3 do\n  local r = h(false)\n  print(r[0])\nend\n"),
        "1\n1\n",
        0,
    );
    // m4: the break face, true arm (i = 1, 2 run; the break at i == 2
    // ends the loop after the second print).
    p3b_assert_green(
        "p3b_m4",
        &format!(
            "{P3A_BASE}for i = 1, 3 do\n  local r = h(true)\n  print(r[0])\n  if i == 2 then\n    break\n  end\nend\n"
        ),
        "1\n1\n",
        0,
    );
    // m4_false: the break face, false arm.
    p3b_assert_green(
        "p3b_m4_false",
        &format!(
            "{P3A_BASE}for i = 1, 3 do\n  local r = h(false)\n  print(r[0])\n  if i == 2 then\n    break\n  end\nend\n"
        ),
        "1\n1\n",
        0,
    );
    // The load-bearing break: without the break, `for i = 1, 5` runs
    // four iterations ("1\n" x4); the break at i == 2 stops it at two.
    p3b_assert_green(
        "p3b_m4_load_bearing",
        &format!(
            "{P3A_BASE}for i = 1, 5 do\n  local r = h(true)\n  print(r[0])\n  if i == 2 then\n    break\n  end\nend\n"
        ),
        "1\n1\n",
        0,
    );
}

/// Card P3b pin 3: the anonymous conditional-return consumers leak
/// nothing. Pre-fix the do face leaks 1 (the two call sites' deaths
/// collide on one walk-depth key, so the first call's row is never
/// freed) and the for face clang-aborts; post-fix every call's
/// rematched `$ret#` death drains at its own statement's end. (The
/// default lane's for-limit is EXCLUSIVE: `for i = 1, 2` runs ONE
/// iteration — two prints.)
#[test]
fn own_p3b_do_and_for_anon_cond_return_leak_zero() {
    // m3a: the do face.
    p3b_assert_green(
        "p3b_m3a",
        &format!("{P3A_BASE}do\n  print(h(false)[0])\n  print(h(true)[0])\nend\n"),
        "1\n1\n",
        0,
    );
    // m3b: the for face (one iteration under the exclusive limit).
    p3b_assert_green(
        "p3b_m3b",
        &format!("{P3A_BASE}for i = 1, 2 do\n  print(h(false)[0])\n  print(h(true)[0])\nend\n"),
        "1\n1\n",
        0,
    );
    // The runtime-variable condition (one iteration under the
    // exclusive limit: h(true) on i == 1).
    p3b_assert_green(
        "p3b_m3_runtime_cond",
        &format!("{P3A_BASE}for i = 1, 2 do\n  print(h(i == 1)[0])\nend\n"),
        "1\n",
        0,
    );
    // The multi-iteration for face (four iterations under the
    // exclusive limit — eight anon consumers).
    p3b_assert_green(
        "p3b_m3b_long",
        &format!("{P3A_BASE}for i = 1, 5 do\n  print(h(false)[0])\n  print(h(true)[0])\nend\n"),
        "1\n1\n1\n1\n1\n1\n1\n1\n",
        0,
    );
}

/// Card P3b pin 4: the caller's own same-name `r` keep-death survives
/// the call — the `$ret#{result}#{idx}` collision-proof key never
/// clobbers the caller's `(scope_idx, "r", gen)` entry (the pre-fix
/// re-key reused the callee's ORIGINAL key, one generation alias away
/// from a real clobber). The caller's displaced row dies exactly once
/// at the do-pop; the callee's returned row drains at its statement.
#[test]
fn own_p3b_same_name_caller_callee_no_clobber() {
    let src = &format!(
        "{P3A_BASE}do\n  local outer = {{ {{7}} }}\n  local r = outer[0]\n  outer[0] = {{8}}\n  print(h(false)[0])\n  print(r[0])\nend\n"
    );
    p3b_assert_green("p3b_same_name", src, "1\n7\n", 0);
    // The root twin: the same shape with the caller's `r` at the root
    // scope — the do-pop's firing must not be load-bearing there.
    let root_src = &format!(
        "{P3A_BASE}local outer = {{ {{7}} }}\nlocal r = outer[0]\nouter[0] = {{8}}\nprint(h(false)[0])\nprint(r[0])\n"
    );
    p3b_assert_green("p3b_same_name_root", root_src, "1\n7\n", 0);
}

/// Card P3b pin 5: the closure-escape face stays UAF-free — O3.5
/// Fix #4 must still drop the captured borrower's death, now matched
/// through `death.walk_depth` (the pending death carries the
/// declaring WALK depth; `self.captured` is keyed in walk
/// coordinates). The catalogued residual is the leak (the escaped row
/// rides the closure), never a double release.
#[test]
fn own_p3b_do_closure_escape_no_uaf() {
    let m1 = "local function mk() return { {1} } end\nlocal m2 = mk\nlocal function h()\n  local t = m2()\n  local r = t[0]\n  local g = function() print(r[0]) end\n  t[0] = {9}\n  return g\nend\ndo\n  local g = h()\n  g()\n  g()\nend\n";
    let (build_ok, build_err, code, stdout, stderr) = p3b_run("p3b_m1", m1);
    assert!(build_ok, "p3b_m1: build: {build_err}");
    assert_eq!(code, 0, "p3b_m1: rc {code}: {stderr}");
    assert_eq!(stdout, "1\n1\n", "p3b_m1: stdout {stdout:?}");
    assert!(
        leak_of(&stderr) <= 1,
        "p3b_m1: the catalogued residual is at most one leak: {stderr}"
    );
    assert!(!stderr.contains("alm fatal:"), "p3b_m1: fatal: {stderr}");

    // The churn twin: allocator pressure before the escape face.
    let src = format!(
        "local function mk() return {{ {{1}} }} end\nlocal m2 = mk\nlocal function h()\n  local t = m2()\n  local r = t[0]\n  local g = function() print(r[0]) end\n  t[0] = {{9}}\n  return g\nend\n{P3B_CHURN}do\n  local g = h()\n  g()\n  g()\nend\n"
    );
    let (build_ok, build_err, code, stdout, stderr) = p3b_run("p3b_m1_churn", &src);
    assert!(build_ok, "p3b_m1_churn: build: {build_err}");
    assert_eq!(code, 0, "p3b_m1_churn: rc {code}: {stderr}");
    assert_eq!(stdout, "1\n1\n", "p3b_m1_churn: stdout {stdout:?}");
    assert!(
        leak_of(&stderr) <= 1,
        "p3b_m1_churn: the catalogued residual is at most one leak: {stderr}"
    );
    assert!(
        !stderr.contains("alm fatal:"),
        "p3b_m1_churn: fatal: {stderr}"
    );
}

/// Card P3b pin 6: the nested return chain (`w(cc) return h(cc)`)
/// — the anonymous conditional-return consumers at the root and
/// inside a `do` block. The rematch chain hands the death across both
/// frames (`reg.id == escape.id`, the `$ret#` key's scope `>=` the
/// outer frame's base), so the outermost statement's drain owns the
/// single free. MEASURED POST-FIX VERDICT: rc 0, exact stdout, NO
/// fatal — and the leak census stays 1 on BOTH arms: the w(false)
/// chain's returned row is still co-housed in h's `t` slot at the
/// return (no store ran), so its death stays on the CONDITIONAL
/// detached free, which the runtime correctly skips for a row its
/// housing never released — the catalogued P2c co-housed residual
/// (the w(true) chain frees clean; the leak count is exactly 1 per
/// run either way).
#[test]
fn own_p3b_nested_return_anon_cond_check() {
    let root_src = &format!(
        "{P3A_BASE}local function w(cc)\n  return h(cc)\nend\nprint(w(false)[0])\nprint(w(true)[0])\n"
    );
    let (build_ok, build_err, code, stdout, stderr) = p3b_run("p3b_p8_root", root_src);
    assert!(build_ok, "p3b_p8_root: build: {build_err}");
    assert_eq!(code, 0, "p3b_p8_root: rc {code}: {stderr}");
    assert_eq!(stdout, "1\n1\n", "p3b_p8_root: stdout {stdout:?}");
    assert_eq!(
        leak_of(&stderr),
        1,
        "p3b_p8_root: the catalogued co-housed residual: {stderr}"
    );
    assert!(
        !stderr.contains("alm fatal:"),
        "p3b_p8_root: fatal: {stderr}"
    );

    let do_src = &format!(
        "{P3A_BASE}local function w(cc)\n  return h(cc)\nend\ndo\n  print(w(false)[0])\n  print(w(true)[0])\nend\n"
    );
    let (build_ok, build_err, code, stdout, stderr) = p3b_run("p3b_p8_do", do_src);
    assert!(build_ok, "p3b_p8_do: build: {build_err}");
    assert_eq!(code, 0, "p3b_p8_do: rc {code}: {stderr}");
    assert_eq!(stdout, "1\n1\n", "p3b_p8_do: stdout {stdout:?}");
    assert_eq!(
        leak_of(&stderr),
        1,
        "p3b_p8_do: the catalogued co-housed residual: {stderr}"
    );
    assert!(!stderr.contains("alm fatal:"), "p3b_p8_do: fatal: {stderr}");
}

// --- Card P3b hardening pass (the 2 diff-audit UAF holes) ------------

/// Card P3b hardening pin 7: a CAPTURED cell-backed borrower whose
/// housing is stored-to from INSIDE the callee must survive the call —
/// the cell capture view stands for the OWNER's boxed binding, so the
/// displaced-borrower death keys at the OWNER's scope index and fires
/// at the owner's own exit, after both reads. Pre-fix the view keyed
/// the death at the callee's expansion scope, firing the owner's
/// register inside the call and UAF-ing the post-call read.
#[test]
fn own_p3b_captured_cell_borrower_survives_callee_store() {
    let root_src = "local t = { {1} }\nlocal r = t[0]\nlocal function f()\n  t[0] = {9}\n  print(r[0])\nend\nf()\nprint(r[0])\n";
    p3b_assert_green("p3b_cell_borrower_root", root_src, "1\n1\n", 0);
    let do_src = "do\n  local t = { {1} }\n  local r = t[0]\n  local function f()\n    t[0] = {9}\n    print(r[0])\n  end\n  f()\n  print(r[0])\nend\n";
    p3b_assert_green("p3b_cell_borrower_do", do_src, "1\n1\n", 0);
}

/// Card P3b hardening pin 8: a capture view shadowed by a fresh local
/// inside the callee must NOT trigger the redeclaration death of the
/// OUTER binding it stands for — only a true same-scope local (whose
/// scope_idx IS the innermost scope) fires the redeclare hook. Pre-fix
/// the capture view (scope_idx pointing at the owner's outer scope or
/// the expansion scope) passed the innermost-name check and the hook
/// resolved through it, freeing the outer row mid-call.
#[test]
fn own_p3b_capture_view_shadow_local_does_not_free_outer() {
    let root_src = "local outer = { {7} }\nlocal r = outer[0]\nouter[0] = {8}\nlocal function f()\n  print(r[0])\n  local r = {5}\n  print(r[0])\nend\nf()\nprint(r[0])\n";
    p3b_assert_green("p3b_view_shadow_root", root_src, "7\n5\n7\n", 0);
    let do_src = "do\n  local outer = { {7} }\n  local r = outer[0]\n  outer[0] = {8}\n  local function f()\n    print(r[0])\n    local r = {5}\n    print(r[0])\n  end\n  f()\n  print(r[0])\nend\n";
    p3b_assert_green("p3b_view_shadow_do", do_src, "7\n5\n7\n", 0);
}
