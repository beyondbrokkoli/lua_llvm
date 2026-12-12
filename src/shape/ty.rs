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

/// What kind of implicit widening to `Any` a join performed at an
/// adopt-flip (Card 14, `--dynamic=minimal`). `Mix` names the two
/// scalar kinds that met; `Propagate` covers every adoption without a
/// scalar mix — a `Pending` site deciding onto `Any`, an `Any`-typed
/// value entering scalar-typed cells, or an `Any`-celled row adopting
/// into a site.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum AdoptKind {
    Mix(Ty, Ty),
    Propagate,
}

/// One adopt-flip's witness: the earliest line the flip was seen at,
/// and what kind of widening it was. Keyed per site in
/// `LatticeState::adopt_witness`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct AdoptWitness {
    pub line: usize,
    pub kind: AdoptKind,
}

/// `Mix` ranks before `Propagate` (0 vs 1): a same-line `Mix` always
/// wins the witness over a secondary `Propagate`.
pub fn adopt_kind_rank(kind: &AdoptKind) -> u8 {
    match kind {
        AdoptKind::Mix(..) => 0,
        AdoptKind::Propagate => 1,
    }
}

/// The first implicit widening to `Any` the join `cur ⊔ incoming`
/// performs, as a witness kind. `None` when `cur` is already dynamic
/// (no flip — adoption is name-global and single-shot) or the join
/// carries no `Any` at all (including `Conflict` escalations, which
/// the checker reports on its own). `(Tbl(a), Tbl(b))` pairs unwrap
/// recursively, so an inner scalar mix is named even when the
/// top-level join only reaches `Tbl(Any)` — the nested-table leak
/// Card 14 closes (`a = {{1}}; a = {{"s"}}`).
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
