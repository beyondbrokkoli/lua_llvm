use crate::ast::{BinOp, Expr, Loc, Mint, NodeId, Stmt, UnOp};
use std::collections::{BTreeMap, BTreeSet};

pub fn desugar_numeric_for(
    mint: &mut Mint,
    at: Loc,
    var: String,
    start: Expr,
    limit: Expr,
    body: Vec<Stmt>,
    inclusive: bool,
) -> Stmt {
    let limit_slot = "for$limit".to_string();
    let latched_limit = if inclusive {
        Expr::BinaryOp {
            op: BinOp::Add,
            left: Box::new(limit),
            right: Box::new(Expr::Integer {
                value: 1,
                id: mint.mint(),
            }),
            id: mint.mint(),
        }
    } else {
        limit
    };
    let increment = Stmt::Assignment {
        name: var.clone(),
        expr: Expr::BinaryOp {
            op: BinOp::Add,
            left: Box::new(Expr::Identifier {
                name: var.clone(),
                id: mint.mint(),
            }),
            right: Box::new(Expr::Integer {
                value: 1,
                id: mint.mint(),
            }),
            id: mint.mint(),
        },
        loc: at,
        id: mint.mint(),
    };
    Stmt::Do {
        body: vec![
            Stmt::LocalDecl {
                names: vec![var.clone()],
                exprs: vec![start],
                loc: at,
                id: mint.mint(),
            },
            Stmt::LocalDecl {
                names: vec![limit_slot.clone()],
                exprs: vec![latched_limit],
                loc: at,
                id: mint.mint(),
            },
            Stmt::While {
                condition: Expr::BinaryOp {
                    op: BinOp::LessThan,
                    left: Box::new(Expr::Identifier {
                        name: var,
                        id: mint.mint(),
                    }),
                    right: Box::new(Expr::Identifier {
                        name: limit_slot,
                        id: mint.mint(),
                    }),
                    id: mint.mint(),
                },
                body: vec![
                    Stmt::Do {
                        body,
                        loc: at,
                        id: mint.mint(),
                    },
                    increment,
                ],
                loc: at,
                id: mint.mint(),
            },
        ],
        loc: at,
        id: mint.mint(),
    }
}

#[derive(Debug)]
pub enum TupleTarget {
    Cell { obj: Expr, key: Expr },
    Name(String),
}

fn prefix_needs_latch(e: &Expr, rebound: &BTreeSet<&str>) -> bool {
    match e {
        Expr::Identifier { name, .. } => rebound.contains(name.as_str()),
        Expr::Index { .. }
        | Expr::Field { .. }
        | Expr::Call { .. }
        | Expr::TableCtor { .. }
        | Expr::SysAllocCount { .. }
        | Expr::SysExecCount { .. } => true,
        Expr::UnaryOp { op: UnOp::Len, .. } => true,
        Expr::UnaryOp { expr, .. } => prefix_needs_latch(expr, rebound),
        Expr::BinaryOp { left, right, .. } => {
            prefix_needs_latch(left, rebound) || prefix_needs_latch(right, rebound)
        }
        _ => false,
    }
}

pub fn desugar_tuple_assign(
    mint: &mut Mint,
    at: Loc,
    targets: Vec<TupleTarget>,
    values: Vec<Expr>,
) -> Stmt {
    debug_assert_eq!(
        targets.len(),
        values.len(),
        "tuple counts match (parser-enforced)"
    );
    debug_assert!(
        targets.len() >= 2,
        "single targets never ride the tuple path"
    );
    let n = targets.len();
    let mut latches = vec![(false, false); n];
    {
        let mut rebound: BTreeSet<&str> = BTreeSet::new();
        for (i, target) in targets.iter().enumerate().rev() {
            match target {
                TupleTarget::Cell { obj, key } => {
                    latches[i] = (
                        prefix_needs_latch(obj, &rebound),
                        prefix_needs_latch(key, &rebound),
                    );
                }
                TupleTarget::Name(name) => {
                    rebound.insert(name.as_str());
                }
            }
        }
    }
    enum Slot {
        Cell {
            obj: Option<Expr>,
            key: Option<Expr>,
        },
        Name(String),
    }
    let mut names: Vec<String> = Vec::with_capacity(2 * n + values.len());
    let mut exprs: Vec<Expr> = Vec::with_capacity(2 * n + values.len());
    let mut slots: Vec<Slot> = Vec::with_capacity(n);
    // Every temp the decl latches or carries records its origin — the
    // exact expr whose value it forwards — BEFORE that expr moves into
    // the decl's exprs (H9's exact-target law rides on these pairs).
    let mut temp_origins: BTreeMap<String, NodeId> = BTreeMap::new();
    for (i, target) in targets.into_iter().enumerate() {
        match target {
            TupleTarget::Cell { obj, key } => {
                let (latch_obj, latch_key) = latches[i];
                let obj = if latch_obj {
                    let name = format!("tuple$o{i}");
                    temp_origins.insert(name.clone(), obj.id());
                    names.push(name);
                    exprs.push(obj);
                    None
                } else {
                    Some(obj)
                };
                let key = if latch_key {
                    let name = format!("tuple$k{i}");
                    temp_origins.insert(name.clone(), key.id());
                    names.push(name);
                    exprs.push(key);
                    None
                } else {
                    Some(key)
                };
                slots.push(Slot::Cell { obj, key });
            }
            TupleTarget::Name(name) => slots.push(Slot::Name(name)),
        }
    }
    for (i, value) in values.into_iter().enumerate() {
        let name = format!("tuple$t{i}");
        temp_origins.insert(name.clone(), value.id());
        names.push(name);
        exprs.push(value);
    }
    fn temp(mint: &mut Mint, name: String, origins: &BTreeMap<String, NodeId>) -> Expr {
        let origin = origins[&name];
        Expr::Identifier {
            name,
            id: mint.mint_with_origin(origin),
        }
    }
    let mut body = vec![Stmt::LocalDecl {
        names,
        exprs,
        loc: at,
        id: mint.mint(),
    }];
    let stores = slots
        .into_iter()
        .enumerate()
        .rev()
        .map(|(i, slot)| match slot {
            Slot::Cell { obj, key } => {
                let obj = obj.unwrap_or_else(|| temp(mint, format!("tuple$o{i}"), &temp_origins));
                let key = key.unwrap_or_else(|| temp(mint, format!("tuple$k{i}"), &temp_origins));
                Stmt::IndexAssign {
                    obj,
                    key,
                    value: temp(mint, format!("tuple$t{i}"), &temp_origins),
                    loc: at,
                    id: mint.mint(),
                }
            }
            Slot::Name(name) => Stmt::Assignment {
                name,
                expr: temp(mint, format!("tuple$t{i}"), &temp_origins),
                loc: at,
                id: mint.mint(),
            },
        });
    body.extend(stores);
    Stmt::Do {
        body,
        loc: at,
        id: mint.mint(),
    }
}
