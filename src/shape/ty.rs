#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub enum Ty {
    #[default]
    Pending,
    Int,
    Flt,
    Bool,
    Str,
    Tbl(Box<Ty>),
    Ffi,
    FfiLib,
    Async,
    Any,
    Closure(NodeId),
    /// Card F6b Stage 2a (the W6 lift): the DIVERGENT closure join —
    /// two or more fn literals meeting at one value (an `if`/`else`
    /// pair of assignments, a loop-carried rebind). The vec is in
    /// MERGE ORDER (the order the targets joined — source order), not
    /// NodeId order (N1–N4): every verdict over it (signature
    /// enforcement, fact unions, dispatch) is order-independent, and
    /// dumps render the targets' source lines. The single-target
    /// `Closure(NodeId)` fast path is untouched — static mono calls
    /// never see this variant.
    ClosureSet(Vec<NodeId>),
    Unknown(usize),
    Conflict,
}

use crate::ast::NodeId;
use Ty::{Any, Bool, Conflict, Flt, Int, Pending, Str, Tbl};

pub fn pinned_scalar(t: &Ty) -> bool {
    matches!(t, Int | Flt | Bool | Str)
}

pub fn value_kind(t: &Ty) -> bool {
    matches!(t, Int | Flt | Bool | Str | Any)
}

pub fn contains_any(t: &Ty) -> bool {
    match t {
        Any => true,
        Tbl(inner) => contains_any(inner),
        _ => false,
    }
}

pub fn decided(t: &Ty) -> bool {
    match t {
        Pending | Conflict => false,
        Tbl(inner) => decided(inner),
        _ => true,
    }
}

pub fn join_ty(a: &Ty, b: &Ty) -> Ty {
    match (a, b) {
        (Pending, x) | (x, Pending) => x.clone(),
        (Conflict, _) | (_, Conflict) => Conflict,
        (Ty::Closure(x), Ty::Closure(y)) if x != y => Ty::ClosureSet(vec![*x, *y]),
        (Ty::ClosureSet(xs), Ty::Closure(y)) => {
            let mut out = xs.clone();
            if !xs.contains(y) {
                out.push(*y);
            }
            Ty::ClosureSet(out)
        }
        (Ty::Closure(y), Ty::ClosureSet(xs)) => {
            let mut out = xs.clone();
            if !xs.contains(y) {
                out.insert(0, *y);
            }
            Ty::ClosureSet(out)
        }
        (Ty::ClosureSet(xs), Ty::ClosureSet(ys)) => {
            let mut out = xs.clone();
            for y in ys {
                if !xs.contains(y) {
                    out.push(*y);
                }
            }
            Ty::ClosureSet(out)
        }
        (x, y) if x != y && value_kind(x) && value_kind(y) => Any,
        (Tbl(inner_a), Tbl(inner_b)) => {
            let merged = join_ty(inner_a, inner_b);
            if merged != Conflict {
                Tbl(Box::new(merged))
            } else {
                Conflict
            }
        }
        (x, y) if x == y => x.clone(),
        _ => Conflict,
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum AdoptKind {
    Mix(Ty, Ty),
    Propagate,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct AdoptWitness {
    pub line: usize,
    pub kind: AdoptKind,
}

pub fn adopt_kind_rank(kind: &AdoptKind) -> u8 {
    match kind {
        AdoptKind::Mix(..) => 0,
        AdoptKind::Propagate => 1,
    }
}

pub fn first_any_flip(cur: &Ty, incoming: &Ty) -> Option<AdoptKind> {
    if contains_any(cur) {
        return None;
    }
    if !contains_any(&join_ty(cur, incoming)) {
        return None;
    }
    match (cur, incoming) {
        (Tbl(a), Tbl(b)) => Some(first_any_flip(a, b).unwrap_or(AdoptKind::Propagate)),
        (x, y)
            if x != y
                && value_kind(x)
                && value_kind(y)
                && !matches!(x, Any)
                && !matches!(y, Any) =>
        {
            Some(AdoptKind::Mix(x.clone(), y.clone()))
        }
        _ => Some(AdoptKind::Propagate),
    }
}

pub fn arith_ty(a: Ty, b: Ty) -> Ty {
    if a == Pending || b == Pending {
        Pending
    } else if a == b && matches!(a, Int | Flt) {
        a
    } else {
        Conflict
    }
}
