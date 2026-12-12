mod analyzer;
mod core;
mod facts;
pub(crate) mod helpers;
mod ty;

pub use self::analyzer::analyze;
// Card 48: the binding key the plans, the seals and the fast-store
// facts speak — the lowerer resolves planned bindings through it.
// pub: ShapeFacts' keyed fields expose it at pub visibility (the
// analyzer module itself stays private — naming goes through here).
pub use self::analyzer::BindingKey;
pub use self::core::*;
pub use self::facts::*;
#[allow(unused_imports)]
pub use self::helpers::*;
#[allow(unused_imports)]
pub use self::ty::*;
