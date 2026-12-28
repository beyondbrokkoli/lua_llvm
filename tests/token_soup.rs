//! The token-soup sweep: the mutation sweep's driver shape over
//! the corpus's token streams — splice a token out, duplicate one, or
//! swap two neighbors — then analyze, lower, and assert the same two
//! invariants: never `Panicked`, and no checker-accepted mutant dead
//! at `Lower`. A mutant may be refused at any stage; refusals are the
//! classification, not failures.
//!
//! The floor was measured once and pinned here; it is not a
//! re-derivation of the mutation sweep's 2,925 (different mutation
//! space, different count). The case's header comment lines ride
//! along so the mutant is analyzed under its own flags.

mod common;

use alm::lexer;
use alm::source::SourceFile;
use common::{Rng, analyze_with_lever, cases_dir, collect_lua_files, fnv1a, lowered};

#[test]
fn token_mutants_never_desync_the_walks() {
    const PER_OP: usize = 3;
    let mut checked = 0usize;
    let mut walk_accepted = 0usize;
    let mut lower_accepted = 0usize;

    let mut files = Vec::new();
    collect_lua_files(&cases_dir(), &mut files);
    files.sort();

    for path in &files {
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or_default()
            .to_string();
        let original = std::fs::read_to_string(path)
            .unwrap_or_else(|e| panic!("{} unreadable: {e}", path.display()));
        if !analyze_with_lever(name.clone(), original.clone(), true).is_ok() {
            continue;
        }
        // The header block — leading blank and `--` comment lines —
        // rides along, so the mutant keeps its `-- FLAGS:` surface.
        let header_len = original
            .lines()
            .take_while(|l| l.is_empty() || l.starts_with("--"))
            .count();
        let header: Vec<&str> = original.lines().take(header_len).collect();

        let src = SourceFile::new(name.clone(), original.clone());
        let out = lexer::lex(&src);
        if out.tokens.is_empty() {
            continue;
        }
        let slice = |i: usize| src.text()[out.tokens[i].1.clone()].to_string();

        let mut rng = Rng::new(fnv1a(name.as_bytes()));
        for op in 0..3 {
            for _ in 0..PER_OP {
                let n = out.tokens.len();
                let mutant_tokens: Vec<String> = match op {
                    0 => {
                        let i = rng.below(n);
                        (0..n).filter(|&j| j != i).map(slice).collect()
                    }
                    1 => {
                        let i = rng.below(n);
                        let mut m: Vec<String> = (0..n).map(slice).collect();
                        m.insert(i.min(m.len()), slice(i));
                        m
                    }
                    _ => {
                        let i = rng.below(n);
                        let mut m: Vec<String> = (0..n).map(slice).collect();
                        if i + 1 < m.len() {
                            m.swap(i, i + 1);
                        }
                        m
                    }
                };
                let mutant = {
                    let mut parts: Vec<String> = header.iter().map(|l| l.to_string()).collect();
                    parts.push(mutant_tokens.join(" "));
                    parts.join("\n")
                };
                match analyze_with_lever(name.clone(), mutant.clone(), true) {
                    Ok(_) => {
                        walk_accepted += 1;
                        match lowered(name.clone(), mutant.clone(), true) {
                            Ok(_) => lower_accepted += 1,
                            Err((alm::pipeline::Stage::Panicked, msg)) => panic!(
                                "the lowerer crashed — token mutant of {name}\n\
                                 mutation: op {op}\ndiagnostics: {msg}\nmutant:\n{}",
                                indent(&mutant),
                            ),
                            Err((stage, msg)) => panic!(
                                "a checker-accepted token mutant died at \
                                 {stage:?} — a spurious lowerer diagnostic: \
                                 {msg}\nmutant:\n{}",
                                indent(&mutant),
                            ),
                        }
                    }
                    Err((alm::pipeline::Stage::Panicked, diags)) => panic!(
                        "the compiler crashed — token mutant of {name}\n\
                         mutation: op {op}\ndiagnostics: {diags}\nmutant:\n{}",
                        indent(&mutant),
                    ),
                    Err(_) => {}
                }
                checked += 1;
            }
        }
    }
    assert!(
        checked >= 2_925,
        "the token-soup census moved below its birth floor — {checked} \
         mutants over the frozen corpus (the birth measured 2,925: nine \
         mutants over each of the 325 accepted cases)"
    );
    assert!(
        walk_accepted >= 1,
        "0/{checked} token mutants survived the walk — the accepted leg \
         was never actually exercised"
    );
    assert_eq!(
        lower_accepted, walk_accepted,
        "a checker-accepted token mutant died at Lower"
    );
    eprintln!(
        "token soup coverage: checked={checked} walk_accepted={walk_accepted} \
         (all {lower_accepted} lowered)"
    );
}

fn indent(text: &str) -> String {
    text.lines()
        .map(|l| format!("  {l}"))
        .collect::<Vec<_>>()
        .join("\n")
}
