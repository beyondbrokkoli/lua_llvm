//! The pre-analyzer census pins: the identity census trips on a
//! cloned subtree, the desugar attribution censuses trip on drift,
//! `fn_touched` rides the pass across two fn boundaries, and the H9
//! provenance census trips on a dangling origin while the pipeline's
//! Mint-hosted origins map every value-forwarding temp to the exact
//! initializer it forwards.

mod common;

use alm::analysis;
use alm::ast::{BinOp, Expr, Loc, Mint, NodeId, Stmt};
use alm::pipeline;
use alm::source::SourceFile;
use alm::surface::Surface;
use alm::visit::{self, Visitor};
use std::collections::BTreeMap;
use std::convert::Infallible;

#[test]
#[should_panic(expected = "identity census")]
fn h6_id_census_pin() {
    let at = Loc { line: 1, col: 1 };
    let mut mint = Mint::new();
    let orig = Stmt::Break {
        loc: at,
        id: mint.mint(),
    };
    let ast = vec![
        Stmt::Break {
            loc: at,
            id: mint.mint(),
        },
        orig.clone(),
        orig,
    ];
    analysis::build_context(&ast);
}

#[test]
#[should_panic(expected = "attribution drift")]
fn h5_census_trips_on_right_count_wrong_line() {
    let at = |line: u32| Loc { line, col: 1 };
    let mut mint = Mint::new();
    let ast = vec![Stmt::Do {
        body: vec![
            Stmt::LocalDecl {
                names: vec!["i".into()],
                exprs: vec![Expr::Integer {
                    value: 0,
                    id: mint.mint(),
                }],
                loc: at(2),
                id: mint.mint(),
            },
            Stmt::LocalDecl {
                names: vec!["for$limit".into()],
                exprs: vec![Expr::Integer {
                    value: 4,
                    id: mint.mint(),
                }],
                loc: at(2),
                id: mint.mint(),
            },
            Stmt::While {
                condition: Expr::BinaryOp {
                    op: BinOp::LessThan,
                    left: Box::new(Expr::Identifier {
                        name: "i".into(),
                        id: mint.mint(),
                    }),
                    right: Box::new(Expr::Identifier {
                        name: "for$limit".into(),
                        id: mint.mint(),
                    }),
                    id: mint.mint(),
                },
                body: vec![
                    Stmt::Do {
                        body: vec![Stmt::Print {
                            exprs: vec![Expr::Identifier {
                                name: "i".into(),
                                id: mint.mint(),
                            }],
                            loc: at(4),
                            id: mint.mint(),
                        }],
                        loc: at(4),
                        id: mint.mint(),
                    },
                    Stmt::Assignment {
                        name: "i".into(),
                        expr: Expr::BinaryOp {
                            op: BinOp::Add,
                            left: Box::new(Expr::Identifier {
                                name: "i".into(),
                                id: mint.mint(),
                            }),
                            right: Box::new(Expr::Integer {
                                value: 1,
                                id: mint.mint(),
                            }),
                            id: mint.mint(),
                        },
                        // drift: the synthetic increment reports a line
                        // the header never saw
                        loc: at(5),
                        id: mint.mint(),
                    },
                ],
                loc: at(3),
                id: mint.mint(),
            },
        ],
        loc: at(2),
        id: mint.mint(),
    }];
    analysis::build_context(&ast);
}

#[test]
fn h7_fn_touched_rides_the_pass_pin() {
    let source = "\
local outer = 1
local t = {}
local g = function()
    outer = outer + 1
    local inner = 2
    t[0] = inner
    local h = function()
        outer = outer + 2
    end
end
";
    let ast = common::parse_parts(source);
    let ctx = analysis::build_context(&ast);
    let Stmt::LocalDecl { exprs: g_exprs, .. } = &ast[2] else {
        panic!("the third statement declares g");
    };
    let Expr::Function { body: g_body, .. } = &g_exprs[0] else {
        panic!("g's initializer is the fn literal");
    };
    let Stmt::LocalDecl { exprs: h_exprs, .. } = &g_body[3] else {
        panic!("g's fourth body statement declares h");
    };
    let Expr::Function { .. } = &h_exprs[0] else {
        panic!("h's initializer is the nested fn literal");
    };
    let want = ["outer", "t"];
    let touched = ctx
        .fn_touched
        .get(&(g_exprs[0].id()))
        .expect("the pass records the fn literal's touched set");
    assert_eq!(
        touched.iter().map(|s| s.as_str()).collect::<Vec<_>>(),
        want,
        "g touches outer (assigned) and t (stored through) — its own local inner is not touched"
    );
    let h_touched = ctx
        .fn_touched
        .get(&(h_exprs[0].id()))
        .expect("nested fns get their own entry");
    assert_eq!(
        h_touched.iter().map(|s| s.as_str()).collect::<Vec<_>>(),
        vec!["outer"],
        "h touches outer across two fn boundaries"
    );
    assert!(!touched.contains("inner"));
}

#[test]
#[should_panic(expected = "provenance census (H9)")]
fn h9_dangling_origin_panics() {
    // An origin the surviving tree never saw (a minted-but-unattached
    // id) is a dangling provenance: the census fails loud before the
    // map can relocate a fact through a node the walk would never
    // reach (dump.rs's line_of among them). build_context — the
    // bridge's no-Mint entry — runs no H9 at all, by design.
    let at = Loc { line: 1, col: 1 };
    let mut mint = Mint::new();
    let ast = vec![Stmt::Break {
        loc: at,
        id: mint.mint(),
    }];
    let dangling = mint.mint(); // minted, never attached to the tree
    let mut origins = BTreeMap::new();
    origins.insert(ast[0].id(), dangling);
    analysis::build_context_with_origins(&ast, origins);
}

#[test]
fn h9_tuple_latches_and_values_mapped() {
    // BOTH latches live: the base `a` and the key `i` are both rebound
    // by the same assignment, so the desugar latches tuple$o0 and
    // tuple$k0 beside the three value temps — and analyze_stage's
    // Mint-hosted origins must map every store read to the EXACT
    // initializer it forwards (H9's exact-target law, observed through
    // the value_origin surface).
    let source = "local a = {1, 2}\nlocal b = {3, 4}\nlocal i = 0\n\
                  a[i], a, i = 9, b, 1\nprint(a[0], i)\n";
    let src = SourceFile::new("pin.lua", source);
    let out = pipeline::analyze_stage(&src, &Surface::default(), None, true, true)
        .expect("the latched tuple assignment analyzes clean");
    let Stmt::Do { body, .. } = &out.ast[3] else {
        panic!("the tuple desugar rides a Do block");
    };
    let Stmt::LocalDecl { names, exprs, .. } = &body[0] else {
        panic!("desugar shape: the block opens with the temp decl");
    };
    let mut reads: Vec<(&str, NodeId)> = Vec::new();
    for stmt in &body[1..] {
        match stmt {
            Stmt::IndexAssign {
                obj, key, value, ..
            } => {
                for (what, e) in [("obj", obj), ("key", key), ("value", value)] {
                    let Expr::Identifier { name, id } = e else {
                        panic!("the store's {what} is a plain identifier read");
                    };
                    reads.push((name.as_str(), *id));
                }
            }
            Stmt::Assignment { expr, .. } => {
                let Expr::Identifier { name, id } = expr else {
                    panic!("the name store is a plain identifier read");
                };
                reads.push((name.as_str(), *id));
            }
            _ => panic!("desugar shape: a store is neither kind"),
        }
    }
    assert_eq!(reads.len(), 5, "two latches + three value temps are read");
    assert_eq!(names.len(), 5, "the decl carries all five temps");
    for (name, expr) in names.iter().zip(exprs) {
        let id = reads
            .iter()
            .find(|(n, _)| *n == name.as_str())
            .unwrap_or_else(|| panic!("{name} is read by a store"))
            .1;
        assert_eq!(
            out.facts.value_origin(id),
            expr.id(),
            "{name} resolves to the exact initializer"
        );
        assert_eq!(
            out.facts.origins.get(&id).copied(),
            Some(expr.id()),
            "{name}'s origin pair is recorded exactly"
        );
    }

    // The p26 leg: chain.base's `function Base.id(x) return x end`
    // rides the hoist (the body never names the table, so the sugar
    // guard passes) — the ctor-entry `mod$sugar$0` identifier must
    // carry the hoisted fn expr's NodeId as its origin.
    let src = SourceFile::new(
        "pin.lua",
        "local Base = require(\"chain.base\")\nprint(Base.id(2))\n",
    );
    let root = common::module_root();
    let out = pipeline::analyze_stage(&src, &Surface::default(), Some(&root), true, true)
        .expect("the p26 module program analyzes clean");
    let mut found = FindSugar::default();
    let _ = visit::walk_stmts(&mut found, &out.ast);
    let ctor_read = found.ctor_read.expect("the ctor reads mod$sugar$0");
    let hoisted_fn = found.decl_init.expect("the hoist decls the fn expr");
    assert_eq!(
        out.facts.value_origin(ctor_read),
        hoisted_fn,
        "mod$sugar$0 carries the hoisted fn expr's value provenance"
    );
}

/// Finds the p26 hoist pair: the hoisted `mod$sugar$N` decl's fn-expr
/// initializer (the origin) and the ctor-entry identifier read (the
/// temp whose origin the Mint recorded).
#[derive(Default)]
struct FindSugar {
    decl_init: Option<NodeId>,
    ctor_read: Option<NodeId>,
}

impl Visitor for FindSugar {
    type Break = Infallible;

    fn enter_stmt(&mut self, stmt: &Stmt) -> Result<(), Self::Break> {
        if let Stmt::LocalDecl { names, exprs, .. } = stmt
            && names.len() == 1
            && names[0].starts_with("mod$sugar$")
        {
            self.decl_init = Some(exprs[0].id());
        }
        Ok(())
    }

    fn enter_expr(&mut self, expr: &Expr) -> Result<(), Self::Break> {
        if let Expr::Identifier { name, id } = expr
            && name.starts_with("mod$sugar$")
        {
            self.ctor_read = Some(*id);
        }
        Ok(())
    }
}
