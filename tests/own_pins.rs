//! The ownership substrate's pins (Card N3): the typed ids intern
//! idempotently per instance, `SlotLane`'s aliasing truth table holds,
//! aliased bases unify onto one cell through the shared `AllocId`, and
//! multi-fn body arms intern as typed points. (O1.5 deleted the dead
//! R6 call-arg transport — `collect_call_args`/`map_call_args`/
//! `CallSummary` had zero consumers outside `own.rs` — and its pin
//! left with it; the param-key facts it pinned are the builder's own
//! derivation now. O3b deleted the N3 typestate block — `LoanId`,
//! `mint_loan`, `OwnKill`, `OwnClaim`, `Displacement`, `OwnKeep` had
//! zero callers across three cards — and `typestate_builders_seal_and_
//! keep` left with it: the keeps are the solver's `StoreEvent`
//! records and the builder's `KeepVerdict` verdicts now.)

use alm::ast::Mint;
use alm::pipeline;
use alm::shape::own::{AllocId, ArmTag, CellKey, OwnArena, OwnUniverse, PointKey, SlotLane};
use alm::shape::{BindingKey, InstanceId, KeyLane};
use alm::source::SourceFile;
use alm::surface::Surface;
use std::sync::Arc;

#[test]
fn own_universe_covers_root_and_callee() {
    let src = SourceFile::new(
        "universe.lua",
        "function f(x)\nreturn x\nend\nlocal r = f(1)\nprint(r)\n",
    );
    let out = pipeline::analyze_stage(&src, &Surface::default(), None, true, true)
        .expect("the program analyzes clean");
    let mut universe = OwnUniverse::for_instances(&out.facts.instances);
    assert!(
        universe.len() >= 2,
        "ROOT plus at least one callee instance have arenas"
    );
    assert!(
        universe.arena(InstanceId::ROOT).is_some(),
        "ROOT has its arena"
    );
    let (callee_id, _) = out
        .facts
        .instances
        .iter()
        .find(|(_, info)| info.call.is_some())
        .expect("the callee instance is recorded");
    assert_ne!(*callee_id, InstanceId::ROOT, "the callee is not ROOT");
    assert!(
        universe.arena(*callee_id).is_some(),
        "the callee has its own arena"
    );

    // Per-instance numbering: the same key interns to the same
    // arena-LOCAL id in both arenas — disjoint id spaces, no shared
    // table behind them.
    let key = CellKey::Binding(BindingKey {
        depth: 0,
        name: "x".into(),
        generation: 0,
    });
    let in_root = universe
        .arena_mut(InstanceId::ROOT)
        .expect("ROOT's arena")
        .intern_cell(key.clone());
    let in_callee = universe
        .arena_mut(*callee_id)
        .expect("the callee's arena")
        .intern_cell(key.clone());
    assert_eq!(
        in_root.raw(),
        in_callee.raw(),
        "each arena numbers its own ids from 0"
    );

    // Idempotence: re-interning the same key answers the same id and
    // does not grow the arena.
    let again = universe
        .arena_mut(*callee_id)
        .expect("the callee's arena")
        .intern_cell(key);
    assert_eq!(again, in_callee, "interning is idempotent");
    assert_eq!(
        universe
            .arena(*callee_id)
            .expect("the callee's arena")
            .cell_count(),
        1,
        "one key, one cell"
    );
}

#[test]
fn slot_lane_may_alias_truth_table() {
    let ci7 = SlotLane::ConstInt(7);
    let ci8 = SlotLane::ConstInt(8);
    let cs_a = SlotLane::ConstStr(Arc::from("a"));
    let cs_b = SlotLane::ConstStr(Arc::from("b"));
    let dyn_i = SlotLane::Dyn(KeyLane::Int);
    let dyn_s = SlotLane::Dyn(KeyLane::Str);

    // A constant aliases only its own value (and the dynamic lane
    // that covers it).
    assert!(ci7.may_alias(&ci7));
    assert!(!ci7.may_alias(&ci8));
    assert!(ci7.may_alias(&dyn_i));
    assert!(!ci7.may_alias(&dyn_s));
    assert!(!ci7.may_alias(&cs_a));
    assert!(cs_a.may_alias(&cs_a));
    assert!(!cs_a.may_alias(&cs_b));
    assert!(cs_a.may_alias(&dyn_s));
    assert!(!cs_a.may_alias(&dyn_i));

    // A dynamic key aliases anything in its lane — and the relation
    // is symmetric.
    assert!(dyn_i.may_alias(&ci7));
    assert!(dyn_i.may_alias(&dyn_i));
    assert!(!dyn_i.may_alias(&dyn_s));
    assert!(!dyn_i.may_alias(&cs_a));
    assert!(dyn_s.may_alias(&cs_a));
    assert!(dyn_s.may_alias(&dyn_s));
}

#[test]
fn cell_key_slot_unifies_aliased_bases() {
    // The FINAL spelling: keyed on the ALLOCATION, so aliased bases
    // (`t[0]`/`u[0]`) unify onto one cell — the p5/p5c law.
    let alloc = AllocId::from_site(7usize);
    let key_t = CellKey::Slot {
        alloc,
        lane: SlotLane::ConstInt(0),
    };
    let key_u = CellKey::Slot {
        alloc,
        lane: SlotLane::ConstInt(0),
    };
    let mut arena = OwnArena::for_instance(InstanceId::ROOT);
    let ct = arena.intern_cell(key_t);
    let cu = arena.intern_cell(key_u);
    assert_eq!(ct, cu, "aliased bases share the allocation, so one cell");
    assert_eq!(arena.cell_count(), 1, "one key, one cell");

    // A different lane on the same allocation is a different cell.
    let other = arena.intern_cell(CellKey::Slot {
        alloc,
        lane: SlotLane::ConstInt(1),
    });
    assert_ne!(ct, other);
    assert_eq!(arena.cell_count(), 2);
    assert!(
        matches!(arena.cell_key(ct), CellKey::Slot { alloc: a, .. } if a.site_index() == 7),
        "the cell's key round-trips the allocation's site index"
    );
}

#[test]
fn arm_tag_fn_body_points_intern() {
    let mut mint = Mint::new();
    let node = mint.mint();
    let mut arena = OwnArena::for_instance(InstanceId::ROOT);
    let mut ids = Vec::new();
    for i in 0..=5usize {
        let pid = arena.intern_point(PointKey::ArmExit {
            node,
            arm: ArmTag::FnBody(i),
        });
        ids.push(pid);
        assert_eq!(
            arena.point_key(pid),
            &PointKey::ArmExit {
                node,
                arm: ArmTag::FnBody(i)
            },
            "the point's key round-trips"
        );
    }
    assert_eq!(arena.point_count(), 6, "six distinct fn-body arms");
    for (a, b) in ids.iter().enumerate() {
        for other in ids.iter().skip(a + 1) {
            assert_ne!(b, other, "distinct fn-body arms are distinct points");
        }
    }
    // Idempotent: re-interning the same arm answers the same point.
    let again = arena.intern_point(PointKey::ArmExit {
        node,
        arm: ArmTag::FnBody(3),
    });
    assert_eq!(again, ids[3], "interning is idempotent");
    assert_eq!(arena.point_count(), 6, "no growth on re-intern");
}
