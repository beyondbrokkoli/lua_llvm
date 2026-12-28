//! The IR goldens: the locked cases — lowered with the case's own
//! flags, rendered, and compared against `tests/goldens/ir/<name>.ir`.
//! `ALM_BLESS=1` writes the missing or moved files (the one-time
//! blessing is the only write); a red run names every differing file,
//! and a re-bless is never the answer (law 9).
//!
//! `ALM_BLESS_NEW=1` is the mint-new switch (I-39): it writes only an
//! absent golden and stays red on a differing one — a held golden's
//! drift is a full re-bless's business, never a silent overwrite. It
//! is what `lua run.lua --pin` rides; `ALM_BLESS=1` keeps its full
//! contract, so the fresh-clone flow is unchanged.

mod common;

use alm::pipeline::Stage;
use common::{case_text_of, lock_names, lowered};
use std::path::PathBuf;

fn goldens_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/goldens/ir")
}

fn blessing() -> bool {
    !std::env::var("ALM_BLESS").unwrap_or_default().is_empty()
}

/// The mint-new switch: writes only an absent golden, stays red on a
/// differing one (see the module doc).
fn bless_new() -> bool {
    !std::env::var("ALM_BLESS_NEW")
        .unwrap_or_default()
        .is_empty()
}

#[test]
fn every_locked_cases_dump_is_frozen() {
    let names = lock_names();
    common::assert_lock_store_census(&names);
    let (bless, bless_new) = (blessing(), bless_new());

    let mut born = 0usize;
    let mut missing: Vec<String> = Vec::new();
    let mut moved: Vec<String> = Vec::new();
    for name in &names {
        let text = case_text_of(name);
        let program = match lowered(name.clone(), text, true) {
            Ok(program) => program,
            Err((Stage::Panicked, msg)) => {
                panic!("{name}: the lowerer panicked ({msg}) — panics must be 0")
            }
            Err((stage, msg)) => panic!("{name}: a locked case refused at {stage:?}: {msg}"),
        };
        let dump = program.render();

        let path = goldens_dir().join(format!("{name}.ir"));
        if bless {
            std::fs::create_dir_all(goldens_dir()).expect("the goldens directory");
            std::fs::write(&path, &dump)
                .unwrap_or_else(|e| panic!("{} unwritable: {e}", path.display()));
            born += 1;
        } else if bless_new {
            match std::fs::read_to_string(&path) {
                Err(_) => {
                    std::fs::create_dir_all(goldens_dir()).expect("the goldens directory");
                    std::fs::write(&path, &dump)
                        .unwrap_or_else(|e| panic!("{} unwritable: {e}", path.display()));
                    born += 1;
                }
                Ok(want) if want != dump => moved.push(name.clone()),
                Ok(_) => {}
            }
        } else {
            match std::fs::read_to_string(&path) {
                Ok(want) => {
                    if want != dump {
                        moved.push(name.clone());
                    }
                }
                Err(_) => missing.push(name.clone()),
            }
        }
    }
    if bless {
        println!("IR goldens born: {born}");
    } else if bless_new {
        common::emit_receipt(&format!("IR goldens born (new-only): {born}"));
        assert!(
            moved.is_empty(),
            "ALM_BLESS_NEW writes only an absent golden — a held golden \
             that differs is drift, and a re-bless is never the answer \
             (law 9): {moved:?}"
        );
    } else {
        assert!(
            missing.is_empty() && moved.is_empty(),
            "the IR goldens moved — a red run names every file, and a \
             re-bless is never the answer (law 9):\n  missing: {missing:?}\n  \
             moved:  {moved:?}"
        );
    }
}
