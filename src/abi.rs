pub use alm_abi::*;

use crate::shape::Ty;

pub fn elem_size(ty: &Ty) -> u32 {
    match ty {
        Ty::Bool => 1,
        Ty::Unknown(_) => 1,
        Ty::Any => 8,
        _ => 8,
    }
}

pub fn elem_kind_code(ty: &Ty) -> u8 {
    match ty {
        Ty::Int => ALM_ARG_INT as u8,
        Ty::Flt => ALM_ARG_FLOAT as u8,
        Ty::Bool => ALM_ARG_BOOL as u8,
        Ty::Str => ALM_ARG_STRING as u8,
        Ty::Any => ALM_ARG_ANY as u8,
        Ty::Tbl(_) => ALM_ELEM_TABLE,
        _ => ALM_ELEM_UNDECIDED,
    }
}
