use crate::ast::{BinOp, Expr, UnOp};

pub fn const_key_value(e: &Expr, index_base: i64) -> Option<i64> {
    const_key_raw(e).and_then(|v| v.checked_sub(index_base))
}

pub(crate) fn const_key_raw(e: &Expr) -> Option<i64> {
    match e {
        Expr::Integer { value: i, .. } => Some(*i),
        Expr::BinaryOp {
            op, left, right, ..
        } => {
            let (l, r) = (const_key_raw(left)?, const_key_raw(right)?);
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
                _ => None,
            }
        }
        Expr::UnaryOp {
            op: UnOp::Neg,
            expr,
            ..
        } => const_key_raw(expr).and_then(|v| v.checked_neg()),
        Expr::UnaryOp {
            op: UnOp::Not | UnOp::Len,
            ..
        }
        | Expr::Float { .. }
        | Expr::Boolean { .. }
        | Expr::String { .. }
        | Expr::Nil { .. }
        | Expr::TableCtor { .. }
        | Expr::Identifier { .. }
        | Expr::Index { .. }
        | Expr::SysAllocCount { .. }
        | Expr::SysExecCount { .. }
        | Expr::FfiModule { .. }
        | Expr::AsyncModule { .. }
        | Expr::Field { .. }
        | Expr::Function { .. }
        | Expr::Call { .. } => None,
    }
}

pub fn extract_guard(condition: &Expr) -> Option<(&str, &Expr)> {
    if let Expr::BinaryOp {
        op: BinOp::LessThan,
        left,
        right,
        ..
    } = condition
    {
        if let Expr::Identifier { name, .. } = left.as_ref() {
            Some((name.as_str(), right))
        } else {
            None
        }
    } else {
        None
    }
}

pub fn guard_key_shape(key: &Expr, guard: &str, index_base: i64) -> Option<crate::shape::KeyShape> {
    guard_key_shape_by(
        key,
        |e| matches!(e, Expr::Identifier { name, .. } if name == guard),
        index_base,
    )
}

// Card 48: the stencil with the guard face as a predicate — the lane
// resolves the guard BINDING through the walk's recorded keys instead
// of the name the key expression spells (a shadow's `i` in a key
// expression no longer shapes the store). The name-based
// `guard_key_shape` above is the walker's and the fallback's.
pub fn guard_key_shape_by(
    key: &Expr,
    mut is_guard: impl FnMut(&Expr) -> bool,
    index_base: i64,
) -> Option<crate::shape::KeyShape> {
    use crate::shape::KeyShape;
    let literal = |e: &Expr| match e {
        Expr::Integer { value, .. } => Some(*value),
        _ => None,
    };
    let fold = |k: i64| k.checked_sub(index_base).map(KeyShape::GuardOffset);
    match key {
        Expr::Identifier { .. } if is_guard(key) => Some(KeyShape::Guard),
        Expr::BinaryOp {
            op: BinOp::Add,
            left,
            right,
            ..
        } => {
            if is_guard(left) {
                literal(right).and_then(fold)
            } else {
                literal(left).filter(|_| is_guard(right)).and_then(fold)
            }
        }
        Expr::BinaryOp {
            op: BinOp::Sub,
            left,
            right,
            ..
        } => {
            if is_guard(left) {
                literal(right).and_then(|k| k.checked_neg()).and_then(fold)
            } else {
                None
            }
        }
        Expr::BinaryOp { .. }
        | Expr::Integer { .. }
        | Expr::Float { .. }
        | Expr::Boolean { .. }
        | Expr::String { .. }
        | Expr::Nil { .. }
        | Expr::TableCtor { .. }
        | Expr::Identifier { .. }
        | Expr::Index { .. }
        | Expr::UnaryOp { .. }
        | Expr::SysAllocCount { .. }
        | Expr::SysExecCount { .. }
        | Expr::FfiModule { .. }
        | Expr::AsyncModule { .. }
        | Expr::Field { .. }
        | Expr::Function { .. }
        | Expr::Call { .. } => None,
    }
}
