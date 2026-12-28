//! The h12 closure-instantiation pins: the instance mint law, the
//! per-event break base, the site law (every nested fact lands on the
//! OUTERMOST extent's record), the recursion guard's chain input, and
//! the lowerer's record consumption — each pin compiles the program,
//! reads the walk's facts through `alm::shape::analyze`, and where the
//! law is observable in the artifact, reads the `.ll` too.

mod common;

use alm::analysis;
use alm::ast::{Expr, NodeId, Stmt};
use alm::shape::{self, InstanceId, Ty};
use alm::source::SourceFile;
use alm::surface::Surface;
use common::{compiled, parse_parts};
use std::path::Path;

/// The walk-pins-armed shape analysis over ONE parsed AST — the ids
/// the facts key against come from the same parse the pins read, so
/// this takes the caller's AST and never re-parses (the parser mints
/// NodeIds from a process-global counter; a second parse would shift
/// every key under the pins' feet). Clean by construction: every h12
/// pin asserts on a legal program.
fn analyze(ast: &[Stmt]) -> alm::shape::ShapeFacts {
    let ctx = analysis::build_context(ast);
    let shape = shape::analyze(&ctx, true, &Surface::default());
    assert!(
        shape.diagnostics.is_empty(),
        "the h12 pin must analyze clean: {:?}",
        shape
            .diagnostics
            .iter()
            .map(|d| d.render())
            .collect::<Vec<_>>()
            .join("; ")
    );
    shape
}

/// The exe-mode twin compile: the same
/// program through the standalone lane — the lowerer's cursor picks
/// must lower clean in both link modes.
fn compile_exe(source: &str) -> Result<String, String> {
    let src = SourceFile::new("property.lua", source.to_string());
    alm::pipeline::analyze_stage(&src, &Surface::default(), None, true, true)
        .and_then(|a| {
            alm::pipeline::lower_stage(&a, &Surface::default(), Path::new("property.lua"), true)
        })
        .and_then(|p| alm::pipeline::backend_stage(&p))
        .map_err(|(stage, diags)| {
            format!(
                "{}: {}",
                stage.name(),
                diags
                    .iter()
                    .map(|d| d.render())
                    .collect::<Vec<_>>()
                    .join("; ")
            )
        })
}

/// The AST position helpers the pins share: a statement index's fn
/// literal and its body.
fn fn_lit(ast: &[Stmt], stmt: usize) -> NodeId {
    match &ast[stmt] {
        Stmt::LocalDecl { exprs, .. } => exprs[0].id(),
        _ => panic!("the statement declares a fn"),
    }
}

fn fn_body(ast: &[Stmt], stmt: usize) -> &[Stmt] {
    match &ast[stmt] {
        Stmt::LocalDecl { exprs, .. } => match &exprs[0] {
            Expr::Function { body, .. } => body,
            _ => panic!("the local binds a fn literal"),
        },
        _ => panic!("the statement declares a fn"),
    }
}

/// `h12_break_arm_consumes_the_event_base_pin`: one shared H
/// body expands under two depths; the events' absolute bases diverge
/// by exactly F's while — the Break arm must consult the CURRENT
/// event's record.
#[test]
fn h12_break_arm_consumes_the_event_base_pin() {
    let source = "\
local t = { [0] = 7 }
local function H()
    local m = 0
    while true do
        break
    end
    return t[0]
end
local function G()
    return H()
end
local function F()
    local q
    local a = G()
    local n = 0
    while n < 9 do
        n = n + 1
        local c = G()
    end
    return a
end
local z
F()
";
    let ll = compiled("property.lua".to_string(), source.to_string(), true).unwrap_or_else(
        |(stage, diags)| {
            panic!(
                "the break-arm program must lower clean at {}: {diags}",
                stage.name()
            )
        },
    );
    assert!(
        !ll.contains("@alm_tbl_get_any"),
        "the Int table's reads stay scalar through the divergent extents"
    );

    let ast = parse_parts(source);
    let shape = analyze(&ast);
    assert_eq!(
        shape.instances.len(),
        6,
        "ROOT + F + two G events + two H events"
    );
    let root = &shape.instances[&InstanceId::ROOT];
    let f_inst = *root
        .children
        .values()
        .next()
        .unwrap()
        .iter()
        .next()
        .unwrap();
    let f_rec = &shape.instances[&f_inst];
    assert_eq!(
        f_rec.children.len(),
        3,
        "F's extent minted g_a, g_c, and the shared h — three call exprs"
    );
    let (_, h_kids) = f_rec
        .children
        .iter()
        .find(|(_, s)| s.len() == 2)
        .expect("the shared body's call mints two events over one pair");
    let h_expr = f_rec.children.iter().find(|(_, s)| s.len() == 2).unwrap().0;
    assert!(
        f_rec.children.contains_key(h_expr),
        "the multi-event pair's events mint under the OUTERMOST extent's \
         record (children is the owner's map)"
    );
    let bases: Vec<_> = h_kids
        .iter()
        .map(|k| shape.instances[k].break_base)
        .collect();
    assert_eq!(
        bases,
        vec![0, 1],
        "the events' absolute bases diverge by exactly F's while — the Break \
         arm must consult the CURRENT event's base; an any-kid pick that \
         lands base 1 on the depth-0 event fires the crossing guard \
         spuriously and this legal program stops compiling"
    );
    for k in h_kids {
        assert!(
            shape.instances[k].body.len() == 3,
            "every H event owns the break-bearing body (H6's owned-body shape)"
        );
    }
    let _ = &ast;
}

/// `h12_bridge_totality_pin`: the bridge's totality — the
/// children map never carries an empty set, every child names its
/// call, every instance is reachable from ROOT, the creation site
/// bridges to ROOT, the field dispatch's kind rides ROOT's record,
/// the env faces resolve, and the absolute bases climb with the loop
/// depth in both link modes.
#[test]
fn h12_bridge_totality_pin() {
    let source = "\
local t = {}
t[\"k\"] = 7
local function Get(s) return t[s] end
local function Twice() return Get(\"k\") + Get(\"k\") end
local base = 1
local function Add1(x) return x + base end
local function Drive(f, n) return f(n) end
print(Twice())
print(Twice())
print(Drive(Add1, 5))
local function Inner(x) return x + 1 end
local function Outer(x)
    while x < 10 do
        x = Inner(x)
    end
    return x
end
while base < 3 do
    base = base + 1
    local q = Twice()
    local r = Outer(base)
end
local rec = { fn = Add1 }
local z = rec.fn(2)
local function Maker(k)
    local function GetK() return k end
    return GetK
end
local gk = Maker(7)
local w = gk()
";
    let ast = parse_parts(source);
    let shape = analyze(&ast);

    for rec in shape.instances.values() {
        for (&call, kids) in &rec.children {
            assert!(
                !kids.is_empty(),
                "the children map never carries an empty set (call {call:?})"
            );
            for &kid in kids {
                assert!(
                    shape.instances.contains_key(&kid),
                    "children names instance {kid:?} with no record"
                );
                assert_eq!(
                    shape.instances[&kid].call,
                    Some(call),
                    "a child minted under call {call:?} names a different call"
                );
            }
        }
    }

    let mut reached = std::collections::BTreeSet::from([InstanceId::ROOT]);
    for rec in shape.instances.values() {
        reached.extend(rec.children.values().flatten().copied());
    }
    for &k in shape.instances.keys() {
        assert!(
            reached.contains(&k),
            "instance {k:?} is unreachable from ROOT on a clean compile"
        );
    }
    let only_child = |owner: InstanceId, call: NodeId| {
        *shape.instances[&owner].children[&call]
            .iter()
            .next()
            .unwrap()
    };

    let root = &shape.instances[&InstanceId::ROOT];
    assert!(root.call.is_none() && root.fn_node.is_none() && root.ret.is_none());
    assert_eq!(root.frame_base, 0);
    assert_eq!(root.break_base, 0);
    assert!(root.params.is_empty() && root.body.is_empty());
    assert!(
        !root.creation_envs.is_empty(),
        "the creation site bridges to ROOT"
    );

    let rec_fn_call = match &ast[14] {
        Stmt::LocalDecl { exprs, .. } => exprs[0].id(),
        _ => panic!("the last statement binds the field dispatch"),
    };
    assert!(
        root.closure_calls.contains(&rec_fn_call),
        "the field dispatch's kind rides ROOT's record"
    );
    assert!(
        root.children.contains_key(&rec_fn_call),
        "a top-level self-pair's events mint under ROOT (children is the \
         owner's map)"
    );
    let k_disp = *root.children[&rec_fn_call].iter().next().unwrap();
    let add1_lit = match &ast[5] {
        Stmt::LocalDecl { exprs, .. } => exprs[0].id(),
        _ => panic!("Add1's literal is the sixth statement"),
    };
    let disp_rec = &shape.instances[&k_disp];
    assert_eq!(
        disp_rec.fn_node,
        Some(add1_lit),
        "the record's field pins Add1"
    );
    let face = disp_rec
        .env_face
        .as_ref()
        .expect("the call-through records its env face");
    assert_eq!(
        face.len(),
        1,
        "the Finding B fix: a top-level fn literal captures its \
         top-level names like any other — Add1's face rides 'base': \
         {face:?}"
    );
    assert_eq!(
        face.get("base"),
        Some(&Ty::Int),
        "the resolved face carries base's cell type"
    );

    let maker_call = match &ast[16] {
        Stmt::LocalDecl { exprs, .. } => exprs[0].id(),
        _ => panic!("gk binds Maker's call"),
    };
    let k_maker = only_child(InstanceId::ROOT, maker_call);
    let getk_value = {
        let maker_body = match &ast[15] {
            Stmt::LocalDecl { exprs, .. } => match &exprs[0] {
                Expr::Function { body, .. } => body,
                _ => panic!("Maker binds a fn literal"),
            },
            _ => panic!("Maker's declaration is the sixteenth statement"),
        };
        match &maker_body[1] {
            Stmt::Return {
                value: Some(value @ Expr::Identifier { .. }),
                ..
            } => value.id(),
            _ => panic!("Maker returns the GetK value read"),
        }
    };
    let getk_lit = match &ast[15] {
        Stmt::LocalDecl { exprs, .. } => match &exprs[0] {
            Expr::Function { body, .. } => match &body[0] {
                Stmt::LocalDecl { exprs, .. } => exprs[0].id(),
                _ => panic!("GetK's literal is Maker's first body statement"),
            },
            _ => panic!(),
        },
        _ => panic!(),
    };
    assert_eq!(
        shape.instances[&k_maker].creation_envs[&getk_value], getk_lit,
        "the owner record's creation_envs names the escaping literal — \
         the creation keys against the ENCLOSING expansion (the site law)"
    );
    let gk_call = match &ast[17] {
        Stmt::LocalDecl { exprs, .. } => exprs[0].id(),
        _ => panic!("w binds the dispatch"),
    };
    let k_gk = only_child(InstanceId::ROOT, gk_call);
    let gk_rec = &shape.instances[&k_gk];
    let face = gk_rec
        .env_face
        .as_ref()
        .expect("the factory dispatch records its env face");
    assert_eq!(
        face.len(),
        1,
        "R3: GetK's capture rides the instance — one cell"
    );
    assert_eq!(
        face.get("k"),
        Some(&Ty::Int),
        "the resolved face carries k's cell type"
    );

    let outer_call_in_loop = match &ast[12] {
        Stmt::While { body, .. } => match &body[2] {
            Stmt::LocalDecl { exprs, .. } => exprs[0].id(),
            _ => panic!("the loop's third statement binds Outer's call"),
        },
        _ => panic!("the final statement is the top-level while"),
    };
    let k_outer_loop = only_child(InstanceId::ROOT, outer_call_in_loop);
    assert_eq!(
        shape.instances[&k_outer_loop].break_base, 1,
        "a call inside one top-level loop mints at absolute base 1"
    );
    let inner_call = match &fn_body(&ast, 11)[0] {
        Stmt::While { body, .. } => match &body[0] {
            Stmt::Assignment { expr, .. } => match expr {
                Expr::Call { .. } => expr.id(),
                _ => panic!("Outer's loop assigns Inner's call"),
            },
            _ => panic!("Outer's loop opens with the assignment"),
        },
        _ => panic!("Outer's body opens with the while"),
    };
    let k_inner_loop = only_child(k_outer_loop, inner_call);
    assert_eq!(
        shape.instances[&k_inner_loop].break_base, 2,
        "R1: enclosing base 1 + Outer-relative depth 1 — the ABSOLUTE \
         base, the lowerer's break_ctxs.len() twin"
    );
    assert_eq!(
        shape.instances[&k_inner_loop].frame_base, 3,
        "frames: the top loop's scope, Outer's expansion scope, and \
         Outer's while scope below"
    );

    assert!(
        compile_exe(source).is_ok(),
        "the lowerer lowers this shape clean — the cursor's picks are \
         event-exact"
    );

    let loop_twice_call = match &ast[12] {
        Stmt::While { body, .. } => match &body[1] {
            Stmt::LocalDecl { exprs, .. } => exprs[0].id(),
            _ => panic!("the loop's second statement binds Twice's call"),
        },
        _ => panic!("ast[12] is the top-level while"),
    };
    let k_twice = only_child(InstanceId::ROOT, loop_twice_call);
    let twice_rec = &shape.instances[&k_twice];
    assert_eq!(
        twice_rec.children.len(),
        2,
        "Twice() expands two distinct call sites for Get(\"k\") + Get(\"k\")"
    );
}

/// `h12_creation_envs_site_law_at_depth_two_pin`: creations
/// mint no instance; the value read inside G's body keys against F's
/// call — the OUTERMOST extent, per site.
#[test]
fn h12_creation_envs_site_law_at_depth_two_pin() {
    let source = "\
local function G()
    local function Inner(x) return x end
    return Inner
end
local function F()
    local q
    local f = G()
    return 0
end
F()
F()
print(0)
";
    let ll = compiled("property.lua".to_string(), source.to_string(), true).unwrap_or_else(
        |(stage, diags)| {
            panic!(
                "the depth-two creation program must lower clean at {}: {diags}",
                stage.name()
            )
        },
    );
    assert!(
        ll.contains("@alm_print_int"),
        "the scalar print rides the boundary"
    );

    let ast = parse_parts(source);
    let shape = analyze(&ast);
    assert_eq!(
        shape.instances.len(),
        5,
        "ROOT + two F events + two G events — creations mint no instance"
    );

    let g_body = match &ast[0] {
        Stmt::LocalDecl { exprs, .. } => match &exprs[0] {
            Expr::Function { body, .. } => body,
            _ => panic!("the local binds G's fn literal"),
        },
        _ => panic!("the statement declares G"),
    };
    let inner_lit = match &g_body[0] {
        Stmt::LocalDecl { exprs, .. } => exprs[0].id(),
        _ => panic!("G's body declares Inner"),
    };
    let inner_read = match &g_body[1] {
        Stmt::Return { value: Some(e), .. } => e.id(),
        _ => panic!("G's body returns the value read"),
    };

    let root = &shape.instances[&InstanceId::ROOT];
    assert_eq!(
        root.children.len(),
        2,
        "the two top-level F calls self-pair to ROOT"
    );
    assert!(
        root.creation_envs.is_empty(),
        "a callee read never mints — creation is the value read's land"
    );

    let mut saw_creation = 0;
    for set in root.children.values() {
        let f_inst = *set.iter().next().unwrap();
        let f_rec = &shape.instances[&f_inst];
        assert_eq!(f_rec.children.len(), 1, "F's extent minted G");
        assert_eq!(
            f_rec.creation_envs.get(&inner_read),
            Some(&inner_lit),
            "the value read inside G's body mints against F's call — the \
             OUTERMOST extent, per site"
        );
        saw_creation += 1;
        let g_inst = *f_rec
            .children
            .values()
            .next()
            .unwrap()
            .iter()
            .next()
            .unwrap();
        let g_rec = &shape.instances[&g_inst];
        assert!(
            g_rec.creation_envs.is_empty() && g_rec.children.is_empty(),
            "G's own record carries no shadow maps — the site law keys \
             against the OUTERMOST extent"
        );
        assert!(
            !f_rec.children.is_empty(),
            "the creation pair's events mint under F's record"
        );
    }
    assert_eq!(saw_creation, 2, "one creation entry per site");
}

/// `h12_loop_truth_is_sugar_blind_pin`: the mint arithmetic
/// counts the desugared for's while like any written one — the Host
/// event under the sugar mints at base 1 exactly as a hand-written
/// loop would.
#[test]
fn h12_loop_truth_is_sugar_blind_pin() {
    let source = "\
local function Make(scale)
    local function Poll(x)
        return x + scale
    end
    return { Poll = Poll }
end
local d = Make(1)
local t = { [0] = 0 }
local function Core(n)
    local i = 0
    while true do
        if i == n then
            break
        end
        i = d.Poll(i)
    end
    t[0] = t[0] + i
    return i
end
local function Host(k)
    return Core(k)
end
local function F()
    local a = Host(2)
    for j = 0, 1 do
        a = Host(3)
    end
    return a
end
print(F())
";
    let ll = compiled("property.lua".to_string(), source.to_string(), true).unwrap_or_else(
        |(stage, diags)| {
            panic!(
                "the sugar-blind loop-truth program must lower clean at {}: {diags}",
                stage.name()
            )
        },
    );
    assert!(
        !ll.contains("@alm_tbl_get_any"),
        "the Int table and the closure record stay scalar through every \
         consumed extent"
    );

    let ast = parse_parts(source);
    let shape = analyze(&ast);

    let fn_lit = |stmt: usize| fn_lit(&ast, stmt);
    let fn_body = |stmt: usize| fn_body(&ast, stmt);
    let _ = fn_lit;
    let make_call = match &ast[1] {
        Stmt::LocalDecl { exprs, .. } => exprs[0].id(),
        _ => panic!("d binds the Make call"),
    };
    let f_call = match &ast[6] {
        Stmt::Print { exprs, .. } => exprs[0].id(),
        _ => panic!("the statement prints one call"),
    };

    let host_a = match &fn_body(5)[0] {
        Stmt::LocalDecl { exprs, .. } => exprs[0].id(),
        _ => panic!("F's body opens with the flat Host call"),
    };
    let host_b = match &fn_body(5)[1] {
        Stmt::Do { body, .. } => {
            assert!(
                matches!(
                    body.get(1),
                    Some(Stmt::LocalDecl { names, .. }) if names.len() == 1 && names[0] == "for$limit"
                ),
                "the for-desugar fingerprint: counter, for$limit latch, while"
            );
            match &body[2] {
                Stmt::While { body: wbody, .. } => match &wbody[0] {
                    Stmt::Do { body: inner, .. } => match &inner[0] {
                        Stmt::Assignment { expr, .. } => expr.id(),
                        _ => panic!("the desugared body assigns the Host call"),
                    },
                    _ => panic!("the while wraps the user body in its own Do"),
                },
                _ => panic!("the desugar's third statement is the While"),
            }
        }
        _ => panic!("F's second statement is the desugared for"),
    };
    let core_call = match &fn_body(4)[0] {
        Stmt::Return {
            value: Some(call @ Expr::Call { .. }),
            ..
        } => call.id(),
        _ => panic!("Host's body is one shared Core call"),
    };
    let poll_call = match &fn_body(3)[1] {
        Stmt::While { body, .. } => match &body[1] {
            Stmt::Assignment {
                expr: call @ Expr::Call { .. },
                ..
            } => call.id(),
            _ => panic!("Core's loop body carries the dispatch in a value position"),
        },
        _ => panic!("Core's body carries its own while"),
    };
    let poll_value = match &fn_body(0)[1] {
        Stmt::Return {
            value: Some(Expr::TableCtor { entries, .. }),
            ..
        } => entries[0].1.id(),
        _ => panic!("Make returns the closure record"),
    };

    assert_eq!(
        shape.instances.len(),
        9,
        "ROOT + Make + F + two Host events + two Core events (one shared \
         pair) + two Poll events (one shared pair)"
    );

    let root = &shape.instances[&InstanceId::ROOT];
    let m_kid = *root.children[&make_call].iter().next().unwrap();
    let f_kid = *root.children[&f_call].iter().next().unwrap();
    let f_rec = &shape.instances[&f_kid];

    let m_rec = &shape.instances[&m_kid];
    assert_eq!(
        m_rec.creation_envs.len(),
        1,
        "one creation site inside Make's extent"
    );
    assert!(
        m_rec.creation_envs.contains_key(&poll_value),
        "the Poll value read is Make's own extent's creation fact"
    );
    assert!(
        m_rec.children.is_empty(),
        "Make's body makes no calls — no children under its extent"
    );

    let host_kids = [&host_a, &host_b].map(|c| *f_rec.children[c].iter().next().unwrap());
    assert_eq!(
        shape.instances[&host_kids[0]].break_base, 0,
        "the flat Host event mints at base 0"
    );
    assert_eq!(
        shape.instances[&host_kids[1]].break_base, 1,
        "the Host event under the DESUGARED for's while mints at base 1 — \
         loop truth is sugar-blind: the mint arithmetic counts the \
         sugar's while like any written one"
    );

    let core_kids = &f_rec.children[&core_call];
    assert_eq!(
        core_kids.len(),
        2,
        "Core's single call expr in Host's body mints once per Host event \
         — both under F, the outermost"
    );
    let core_bases: Vec<_> = core_kids
        .iter()
        .map(|k| shape.instances[k].break_base)
        .collect();
    assert_eq!(
        core_bases,
        vec![0, 1],
        "Core's events inherit their events' bases — the Break arm must \
         consult the CURRENT event's base; an any-kid pick that lands \
         base 1 on the depth-0 event fires the crossing guard on this \
         legal program"
    );

    assert!(
        f_rec.closure_calls.contains(&poll_call),
        "the dispatch is the OWNER's fact — closure_calls on the \
         outermost record, read there by the lowerer at depth three"
    );
    let poll_kids = &f_rec.children[&poll_call];
    assert_eq!(
        poll_kids.len(),
        2,
        "the Poll dispatch in Core's shared body mints once per Core event"
    );
    for k in poll_kids {
        assert!(
            shape.instances[k].children.is_empty() && shape.instances[k].creation_envs.is_empty(),
            "the leaf dispatch's record carries no shadow maps — the site law"
        );
    }
}

/// `h12_lowerer_consumes_the_records_pin`: every nested fact
/// (the shared pairs' bases, the dispatch's owner) lands on the
/// OUTERMOST extent's record, and the lowerer consumes exactly that.
#[test]
fn h12_lowerer_consumes_the_records_pin() {
    let source = "\
local t = { [0] = 7 }
local acc = 0
local function K()
    acc = acc + 10
    return 0
end
local function H()
    local m
    m = t[0]
    local c = K()
    local n = 0
    while n < 3 do
        n = n + 1
        if n == 2 then
            break
        end
        acc = acc + 1
    end
    return m
end
local function G()
    return H()
end
local function F()
    local a = G()
    local n = 0
    while n < 2 do
        n = n + 1
        local b = G()
    end
    return acc
end
print(F())
";
    let ll = compiled("property.lua".to_string(), source.to_string(), true).unwrap_or_else(
        |(stage, diags)| {
            panic!(
                "the all-faces consumption program must lower clean at {}: {diags}",
                stage.name()
            )
        },
    );
    assert!(
        !ll.contains("@alm_tbl_get_any"),
        "the Int table's reads stay scalar through every consumed extent"
    );

    let ast = parse_parts(source);
    let shape = analyze(&ast);

    let f_call = match &ast[6] {
        Stmt::Print { exprs, .. } => exprs[0].id(),
        _ => panic!("the statement prints one call"),
    };
    let g_a_call = match &fn_body(&ast, 5)[0] {
        Stmt::LocalDecl { exprs, .. } => exprs[0].id(),
        _ => panic!("F's body opens with the first G call"),
    };
    let g_loop_call = match &fn_body(&ast, 5)[2] {
        Stmt::While { body, .. } => match &body[1] {
            Stmt::LocalDecl { exprs, .. } => exprs[0].id(),
            _ => panic!("F's loop calls G in a value position"),
        },
        _ => panic!("F's body carries the divergent while"),
    };
    let h_call = match &fn_body(&ast, 4)[0] {
        Stmt::Return {
            value: Some(call @ Expr::Call { .. }),
            ..
        } => call.id(),
        _ => panic!("G's body is one shared H call"),
    };
    let k_call = match &fn_body(&ast, 3)[2] {
        Stmt::LocalDecl { exprs, .. } => exprs[0].id(),
        _ => panic!("H's body calls K in a value position"),
    };

    assert_eq!(
        shape.instances.len(),
        8,
        "ROOT + F + two G events + two H events (one shared pair) + two \
         K events (one shared pair)"
    );
    let root = &shape.instances[&InstanceId::ROOT];
    let k_f = *root
        .children
        .values()
        .next()
        .unwrap()
        .iter()
        .next()
        .unwrap();
    let f_rec = &shape.instances[&k_f];
    assert_eq!(
        f_rec.call,
        Some(f_call),
        "F's record names its own call expr"
    );
    assert_eq!(
        f_rec.children.len(),
        4,
        "F's extent owns g_a, g_loop, the shared h, and the shared k — \
         four call exprs (the site law: EVERY nested fact lands here)"
    );

    let h_kids = &f_rec.children[&h_call];
    let bases: Vec<_> = h_kids
        .iter()
        .map(|k| shape.instances[k].break_base)
        .collect();
    assert_eq!(
        bases,
        vec![0, 1],
        "the shared H body's two events diverge by F's while — the Break \
         arm must consult the CURRENT event's record"
    );
    let k_kids = &f_rec.children[&k_call];
    let k_bases: Vec<_> = k_kids
        .iter()
        .map(|k| shape.instances[k].break_base)
        .collect();
    assert_eq!(
        k_bases,
        vec![0, 1],
        "the shared K body's two events diverge the same way — the pair \
         mint is depth-exact"
    );
    let _ = (g_a_call, g_loop_call);
}

/// `h12_multi_event_divergent_depth_lowers_clean_pin`: the
/// divergent-depth pair lowers clean and stays scalar.
#[test]
fn h12_multi_event_divergent_depth_lowers_clean_pin() {
    let source = "\
local t = { [0] = 7 }
local acc = 0
local function H()
    local m
    acc = acc + 1
    return t[0]
end
local function G()
    return H()
end
local function F()
    local q
    local a = G()
    local n = 0
    while n < 9 do
        n = n + 1
        local c = G()
    end
    return a
end
local z
F()
";
    let ll = compiled("property.lua".to_string(), source.to_string(), true).unwrap_or_else(
        |(stage, diags)| {
            panic!(
                "the divergent-depth multi-event program must lower clean at {}: {diags}",
                stage.name()
            )
        },
    );
    assert!(
        !ll.contains("@alm_tbl_get_any"),
        "the Int table's reads stay scalar through the divergent extents"
    );
    let shape = analyze(&parse_parts(source));
    assert_eq!(
        shape.instances.len(),
        6,
        "ROOT + F + two G events + two H events"
    );
}

/// `h12_multi_event_lowers_clean_at_equal_depth_pin`: both
/// events of an equal-depth shared body mint at the same absolute
/// base — the pick is sound there too.
#[test]
fn h12_multi_event_lowers_clean_at_equal_depth_pin() {
    let source = "\
local t = { [0] = 7 }
local function H()
    return t[0]
end
local function G()
    return H()
end
local function F()
    local a = G()
    local b = G()
    return a + b
end
print(F())
";
    let ll = compiled("property.lua".to_string(), source.to_string(), true).unwrap_or_else(
        |(stage, diags)| {
            panic!(
                "the equal-depth multi-event program must lower clean at {}: {diags}",
                stage.name()
            )
        },
    );
    assert!(
        !ll.contains("@alm_tbl_get_any"),
        "the Int table's reads stay scalar through the shared body"
    );

    let shape = analyze(&parse_parts(source));
    assert_eq!(
        shape.instances.len(),
        6,
        "ROOT + F + two G events + two H events"
    );
    let root = &shape.instances[&InstanceId::ROOT];
    let f_inst = *root
        .children
        .values()
        .next()
        .unwrap()
        .iter()
        .next()
        .unwrap();
    let f_rec = &shape.instances[&f_inst];
    let (_, h_kids) = f_rec
        .children
        .iter()
        .find(|(_, s)| s.len() == 2)
        .expect("the shared body's call mints two events over one pair");
    let bases: Vec<_> = h_kids
        .iter()
        .map(|k| shape.instances[k].break_base)
        .collect();
    assert_eq!(
        bases,
        vec![0, 0],
        "both events mint at the same absolute base — the pick is sound here"
    );
}

/// `h12_nested_dispatch_rides_the_outer_owner_pin`: the
/// field dispatch's kind rides the OWNER's `closure_calls`, its
/// events mint under the owner's record at the ABSOLUTE base, and the
/// leaf record carries no shadow maps.
#[test]
fn h12_nested_dispatch_rides_the_outer_owner_pin() {
    let source = "\
local function MakeAdder(seed)
    local function Apply(x) return x + seed end
    return Apply
end
local box = { op = MakeAdder(5) }
local acc = 0
local function F()
    local q
    local n = 0
    while n < 2 do
        n = n + 1
        acc = box.op(acc)
    end
    return acc
end
F()
F()
print(acc)
";
    let ll = compiled("property.lua".to_string(), source.to_string(), true).unwrap_or_else(
        |(stage, diags)| {
            panic!(
                "the nested dispatch program must lower clean at {}: {diags}",
                stage.name()
            )
        },
    );
    assert!(
        ll.contains("@alm_print_int"),
        "the Int accumulator's print rides the scalar boundary"
    );

    let shape = analyze(&parse_parts(source));
    assert_eq!(
        shape.instances.len(),
        6,
        "ROOT + MakeAdder + two F events + two Apply events"
    );

    let root = &shape.instances[&InstanceId::ROOT];
    assert_eq!(
        root.children.len(),
        3,
        "MakeAdder's call and the two F calls mint ROOT's children"
    );
    assert!(root.closure_calls.is_empty(), "ROOT dispatches nothing");
    assert!(root.creation_envs.is_empty(), "a callee read never mints");

    let mut f_events = Vec::new();
    for set in root.children.values() {
        let kid = *set.iter().next().unwrap();
        let rec = &shape.instances[&kid];
        if !rec.children.is_empty() {
            let f_call = rec.call.expect("F's record names its own call expr");
            let boxop = *rec.children.keys().next().unwrap();
            f_events.push((f_call, kid, boxop));
        }
    }
    assert_eq!(f_events.len(), 2, "two F events, each owning the dispatch");
    let (f1_call, f1_inst, boxop) = f_events[0];
    let (f2_call, _, _) = f_events[1];
    assert_ne!(f1_call, f2_call, "two F calls, two sites");

    let apply1 = *shape.instances[&f1_inst].children[&boxop]
        .iter()
        .next()
        .unwrap();
    let apply_lit = shape.instances[&apply1]
        .fn_node
        .expect("the dispatch inlines Apply");
    assert!(
        shape.fn_defs.contains_key(&apply_lit),
        "the dispatch's callee is a real fn literal"
    );

    for (_f_call, f_inst, boxop) in &f_events {
        let f_rec = &shape.instances[f_inst];
        assert_eq!(
            f_rec.children.len(),
            1,
            "the dispatch call is the extent's only child key"
        );
        assert!(
            f_rec.closure_calls.contains(boxop),
            "the dispatch's kind rides the OWNER's closure_calls set"
        );
        assert!(
            f_rec.children.contains_key(boxop),
            "the dispatch's events mint under F's record — the OUTERMOST \
             extent, never the immediate enclosure"
        );
        let apply_inst = *f_rec.children[boxop].iter().next().unwrap();
        let apply_rec = &shape.instances[&apply_inst];
        assert!(
            apply_rec.closure_calls.is_empty()
                && apply_rec.children.is_empty()
                && apply_rec.creation_envs.is_empty(),
            "the dispatch's own record carries no shadow maps — the site law"
        );
        assert_eq!(
            apply_rec.break_base, 1,
            "the dispatch expands at ABSOLUTE base 1 — inside F's loop"
        );
        let face = apply_rec
            .env_face
            .as_ref()
            .expect("the dispatch records its call-through env face");
        assert_eq!(
            face.get("seed"),
            Some(&Ty::Int),
            "the env face names Apply's capture"
        );
        assert_eq!(
            apply_rec.fn_node,
            Some(apply_lit),
            "both events inline the same literal — pair-monomorphic"
        );
    }
}

/// `h12_recursion_guard_reads_the_instance_chain_pin`: the
/// guard's input read off the records alone — the chain's fn_nodes
/// are exactly the active fn set, the chain pops LIFO, and the owner
/// is the OUTERMOST extent's instance.
#[test]
fn h12_recursion_guard_reads_the_instance_chain_pin() {
    let source = "\
local function H()
    return 1
end
local function G()
    return H()
end
local function F()
    local n = 0
    while n < 2 do
        n = n + 1
        local b = G()
    end
    return n
end
print(F())
";
    let ll = compiled("property.lua".to_string(), source.to_string(), true).unwrap_or_else(
        |(stage, diags)| {
            panic!(
                "the deep chain program must lower clean at {}: {diags}",
                stage.name()
            )
        },
    );
    assert!(
        !ll.contains("@alm_tbl_get_any"),
        "the chain program touches no tables at all"
    );

    let ast = parse_parts(source);
    let shape = analyze(&ast);

    let h_lit = fn_lit(&ast, 0);
    let g_lit = fn_lit(&ast, 1);
    let f_lit = fn_lit(&ast, 2);
    let f_call = match &ast[3] {
        Stmt::Print { exprs, .. } => exprs[0].id(),
        _ => panic!("the statement prints one call"),
    };
    let g_call = match &fn_body(&ast, 2)[1] {
        Stmt::While { body, .. } => match &body[1] {
            Stmt::LocalDecl { exprs, .. } => exprs[0].id(),
            _ => panic!("F's loop calls G in a value position"),
        },
        _ => panic!("F's body carries the while"),
    };
    let h_call = match &fn_body(&ast, 1)[0] {
        Stmt::Return {
            value: Some(call @ Expr::Call { .. }),
            ..
        } => call.id(),
        _ => panic!("G's body is one H call"),
    };

    let mut chain: Vec<InstanceId> = Vec::new();
    let mut cursor: std::collections::BTreeMap<(InstanceId, NodeId), usize> =
        std::collections::BTreeMap::new();

    let owner = chain.first().copied().unwrap_or(InstanceId::ROOT);
    let kids = &shape.instances[&owner].children[&f_call];
    let pair_fn: std::collections::BTreeSet<_> =
        kids.iter().map(|k| shape.instances[k].fn_node).collect();
    assert_eq!(
        pair_fn,
        std::collections::BTreeSet::from([Some(f_lit)]),
        "the pair tier answers identically off any kid (level F)"
    );
    let k = *cursor.entry((owner, f_call)).or_insert(0);
    let k_f = *kids.iter().nth(k).expect("the cursor picks in mint order");
    *cursor.get_mut(&(owner, f_call)).unwrap() += 1;
    chain.push(k_f);
    assert_eq!(
        shape.instances[&k_f].break_base, 0,
        "the event tier: F's record carries the top level's base"
    );
    let guard_input: std::collections::BTreeSet<_> =
        chain.iter().map(|i| shape.instances[i].fn_node).collect();
    assert_eq!(
        guard_input,
        std::collections::BTreeSet::from([Some(f_lit)]),
        "the guard's input off the records: exactly the active fn set"
    );

    let owner = chain.first().copied().unwrap_or(InstanceId::ROOT);
    let kids = &shape.instances[&owner].children[&g_call];
    let pair_fn: std::collections::BTreeSet<_> =
        kids.iter().map(|k| shape.instances[k].fn_node).collect();
    assert_eq!(
        pair_fn,
        std::collections::BTreeSet::from([Some(g_lit)]),
        "the pair tier answers identically off any kid (level G)"
    );
    let k = *cursor.entry((owner, g_call)).or_insert(0);
    let k_g = *kids.iter().nth(k).expect("the cursor picks in mint order");
    *cursor.get_mut(&(owner, g_call)).unwrap() += 1;
    chain.push(k_g);
    assert_eq!(
        shape.instances[&k_g].break_base, 1,
        "the event tier: G's record carries F's while's absolute base"
    );
    let guard_input: std::collections::BTreeSet<_> =
        chain.iter().map(|i| shape.instances[i].fn_node).collect();
    assert_eq!(
        guard_input,
        std::collections::BTreeSet::from([Some(f_lit), Some(g_lit)]),
        "the guard's input off the records: exactly the active fn set"
    );

    let owner = chain.first().copied().unwrap_or(InstanceId::ROOT);
    assert_eq!(
        owner, k_f,
        "the owner is the OUTERMOST extent's instance, never the \
         immediate enclosure (kG)"
    );
    assert!(
        shape.instances[&k_g].children.is_empty(),
        "the immediate enclosure owns nothing — the site law"
    );
    let kids = &shape.instances[&owner].children[&h_call];
    let pair_fn: std::collections::BTreeSet<_> =
        kids.iter().map(|k| shape.instances[k].fn_node).collect();
    assert_eq!(
        pair_fn,
        std::collections::BTreeSet::from([Some(h_lit)]),
        "the pair tier answers identically off any kid (level H)"
    );
    let k = *cursor.entry((owner, h_call)).or_insert(0);
    let k_h = *kids.iter().nth(k).expect("the cursor picks in mint order");
    *cursor.get_mut(&(owner, h_call)).unwrap() += 1;
    chain.push(k_h);
    assert_eq!(
        shape.instances[&k_h].break_base, 1,
        "the event tier: H's record inherits G's absolute base"
    );
    let guard_input: std::collections::BTreeSet<_> =
        chain.iter().map(|i| shape.instances[i].fn_node).collect();
    assert_eq!(
        guard_input,
        std::collections::BTreeSet::from([Some(f_lit), Some(g_lit), Some(h_lit)]),
        "the no-re-derivation law, stated at the deepest level: the \
         chain's fn_nodes are exactly the active fn set the old \
         inline_stack would have held — a recursive call to F, G, or H \
         from H's body would fire the guard reading these records alone"
    );

    for expected in [k_h, k_g, k_f] {
        assert_eq!(chain.pop(), Some(expected), "the chain pops in LIFO order");
    }
    assert!(chain.is_empty(), "back at top level, the chain is empty");
}

/// `h12_three_events_mint_in_body_order_pin`: three events
/// over one pair, three depths, ascending ids = mint order = body
/// order — the ordered cursor's exact law.
#[test]
fn h12_three_events_mint_in_body_order_pin() {
    let source = "\
local t = { [0] = 7 }
local function H()
    local m
    return t[0]
end
local function G()
    return H()
end
local function F()
    local q
    local a = G()
    local n = 0
    while n < 9 do
        n = n + 1
        local b = G()
        local p = 0
        while p < 9 do
            p = p + 1
            local c = G()
        end
    end
    return a
end
local z
F()
";
    let ll = compiled("property.lua".to_string(), source.to_string(), true).unwrap_or_else(
        |(stage, diags)| {
            panic!(
                "the three-event program must lower clean at {}: {diags}",
                stage.name()
            )
        },
    );
    assert!(
        !ll.contains("@alm_tbl_get_any"),
        "the Int table's reads stay scalar through the three extents"
    );

    let ast = parse_parts(source);
    let shape = analyze(&ast);
    assert_eq!(
        shape.instances.len(),
        8,
        "ROOT + F + three G events + three H events"
    );

    let root = &shape.instances[&InstanceId::ROOT];
    let f_inst = *root
        .children
        .values()
        .next()
        .unwrap()
        .iter()
        .next()
        .unwrap();
    let f_rec = &shape.instances[&f_inst];
    assert_eq!(
        f_rec.children.len(),
        4,
        "F's extent minted g_a, g_b, g_c, and the shared h — four call exprs"
    );

    let (h_expr, h_kids) = f_rec
        .children
        .iter()
        .find(|(_, s)| s.len() == 3)
        .expect("the shared body's call minted three events over one pair");
    assert!(
        f_rec.children.contains_key(h_expr),
        "the three-event pair's events mint under the OUTERMOST extent's \
         record (children is the owner's map)"
    );
    let bases: Vec<_> = h_kids
        .iter()
        .map(|k| shape.instances[k].break_base)
        .collect();
    assert_eq!(
        bases,
        vec![0, 1, 2],
        "three events, three depths, ascending ids = mint order = body \
         order — the ordered cursor's exact law; a wrong pick reads the \
         wrong event's base at the Break arm"
    );

    let mut g_bases = Vec::new();
    for (key, set) in f_rec.children.iter() {
        if set.len() == 1 {
            let g_inst = *set.iter().next().unwrap();
            assert_ne!(
                key, h_expr,
                "the G keys are distinct call exprs — one pair per site"
            );
            g_bases.push(shape.instances[&g_inst].break_base);
            assert!(
                shape.instances[&g_inst].children.is_empty(),
                "G's extent minted H, but H rides the OUTERMOST owner's \
                 children — the immediate enclosure stays empty"
            );
        }
    }
    g_bases.sort();
    assert_eq!(
        g_bases,
        vec![0, 1, 2],
        "the three G events mint at the three loop depths too"
    );

    let h_lit = shape.instances[h_kids.iter().next().unwrap()].fn_node;
    let rets: Vec<_> = h_kids
        .iter()
        .map(|k| shape.instances[k].ret.clone())
        .collect();
    assert_eq!(rets[0], rets[1], "one truth pair — the events agree");
    assert_eq!(rets[1], rets[2], "one truth pair — the events agree");
    for k in h_kids {
        assert_eq!(
            shape.instances[k].fn_node, h_lit,
            "every H event inlines the same literal"
        );
    }
    assert!(
        f_rec.children[h_expr].len() == 3,
        "one truth pair, three events — the events are the mint's truth"
    );
}
