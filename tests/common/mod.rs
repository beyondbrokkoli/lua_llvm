//! Shared corpus idioms for the integration tests (each includes this
//! via `mod common;`). Each test crate compiles its own copy, so a
//! test that needs half the helpers would dead-code the rest — the
//! allowance below covers the whole tree. The helpers live in
//! cohesive submodules and are re-exported here, so every test keeps
//! naming `common::…` exactly as before. Each binary consumes a
//! different slice of that facade, so the re-exports carry their own
//! `unused_imports` allowance — the same phenomenon the tree-wide
//! `dead_code` allowance exists for.

#![allow(dead_code)]

mod census;
mod corpus;
mod generator;
mod goldens;
mod locks;
mod pins;
mod pipeline;
mod skeleton;
mod xfail;

#[allow(unused_imports)]
pub use census::check;
#[allow(unused_imports)]
pub use corpus::{
    FRONT_REFUSALS, alm_bin, alm_bin_beside_tests, case_path, case_text_of, cases_dir,
    collect_lua_files, is_front_refusal, lockable_cases, module_root, standalone_of,
    surface_flags_of,
};
#[allow(unused_imports)]
pub use generator::{Elem, Rng, fnv1a, gen_program};
#[allow(unused_imports)]
pub use goldens::{emit_receipt, mask_line_markers};
#[allow(unused_imports)]
pub use locks::{
    LEN_FAMILY_LOCKS, assert_lock_store_census, lock_names, lock_skeleton, lock_skeleton_lenient,
    locks_dir, normalize_lock_ir, read_lock_text,
};
#[allow(unused_imports)]
pub use pins::{
    ExitCounts, count_exit_families, facts_of, facts_with_diagnostics, own_facts_of, parse_parts,
    section, site_of,
};
#[allow(unused_imports)]
pub use pipeline::{analyze_with_lever, compiled, emitted, lowered, parse_on_big_stack};
#[allow(unused_imports)]
pub use skeleton::{Skeleton, ll_skeleton};
#[allow(unused_imports)]
pub use xfail::xfail;

/// The alm side of the skeleton, re-defined (I-45, D9): the backend's
/// real emission, read by the one reader the locks go through — the
/// test-side double is retired. The datums ride the emitted text, the
/// way the reader reads them off a lock: `arg_kind` is what
/// `@alm_arg_kind` answers, `strreg` the `.alm_strreg` pool the
/// emission carries. Strict, like the census: a shape the reader has
/// never seen is a stop, not a lenient flag.
pub fn ir_skeleton(program: &alm::ir::IrProgram) -> Skeleton {
    ll_skeleton(&emitted(program))
}
