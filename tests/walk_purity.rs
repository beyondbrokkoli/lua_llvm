//! The walk-pins purity law (`walk_pins_are_a_pure_subset_over_the_corpus`):
//! the pins may only refine internals — acceptance, refusal stage,
//! diagnostics, and the rendered facts must be identical with the lever
//! on or off. Both the rendered program and the emitted `.ll` are
//! compared, identical lever on/off.

mod common;

use alm::pipeline::Stage;

use common::{Rng, analyze_with_lever, cases_dir, collect_lua_files, gen_program, lowered};

#[test]
fn walk_pins_are_a_pure_subset_over_the_corpus() {
    let mut bases: Vec<(String, String)> = Vec::new();
    let mut rng = Rng::new(0xA11_5EED);
    for i in 0..16 {
        bases.push((format!("generated#{i}"), gen_program(&mut rng)));
    }
    let mut files = Vec::new();
    collect_lua_files(&cases_dir(), &mut files);
    for path in files {
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or_default()
            .to_string();
        let text = std::fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("{} unreadable: {e}", path.display()));
        bases.push((name, text));
    }
    assert!(
        bases.len() > 16,
        "the corpus pool did not load — only {} bases",
        bases.len()
    );

    let mut accepted = 0usize;
    for (label, source) in &bases {
        let on = analyze_with_lever(label.clone(), source.clone(), true);
        let off = analyze_with_lever(label.clone(), source.clone(), false);
        match (on, off) {
            (Ok(dump_on), Ok(dump_off)) => {
                accepted += 1;
                assert!(
                    facts_equal_modulo_pin_refinement(&dump_on, &dump_off),
                    "walk pins changed the facts for {label}:\n  pins on : {dump_on}\n  \
                     pins off: {dump_off}"
                );
                // The IR half: on the accepted set the rendered IR
                // text is identical lever on/off.
                // A divergence here is a lowerer read of a fact the
                // pin lever refines — the lowerer sees none of it.
                let ir_on = lowered(label.clone(), source.clone(), true);
                let ir_off = lowered(label.clone(), source.clone(), false);
                match (ir_on, ir_off) {
                    (Ok(program_on), Ok(program_off)) => {
                        assert_eq!(
                            program_on.render(),
                            program_off.render(),
                            "walk pins moved the rendered IR for {label}"
                        );
                        // The `.ll` lever: on the accepted set the
                        // emitted text is identical lever on/off. Both
                        // sides carry one source path, so the comparison
                        // is byte for byte, `!DIFile` included.
                        let (ll_on, ll_off) = (
                            alm::pipeline::backend_stage(&program_on),
                            alm::pipeline::backend_stage(&program_off),
                        );
                        match (ll_on, ll_off) {
                            (Ok(on), Ok(off)) => {
                                assert_eq!(on, off, "walk pins moved the emitted `.ll` for {label}")
                            }
                            (Err((stage, msg)), _) | (_, Err((stage, msg))) => panic!(
                                "an accepted base refused at {stage:?} under one lever \
                                 position for {label}: {}",
                                msg.iter()
                                    .map(|d| d.render())
                                    .collect::<Vec<_>>()
                                    .join("\n")
                            ),
                        }
                    }
                    (Err((Stage::Panicked, m)), _) | (_, Err((Stage::Panicked, m))) => {
                        panic!("the lowerer crashed on accepted base {label}: {m}")
                    }
                    (Err((stage, msg)), _) | (_, Err((stage, msg))) => {
                        panic!("an accepted base died at the lowerer: {stage:?}: {msg}")
                    }
                }
            }
            (Err((stage_on, diags_on)), Err((stage_off, diags_off))) => {
                assert_eq!(
                    stage_on.name(),
                    stage_off.name(),
                    "walk pins moved the refusal stage for {label}"
                );
                assert_eq!(
                    diags_on, diags_off,
                    "walk pins changed diagnostics for {label}"
                );
            }
            (on, off) => {
                panic!(
                    "walk pins flipped acceptance for {label}:\n  pins on : {}\n  pins off: {}",
                    outcome(&on),
                    outcome(&off)
                );
            }
        }
    }
    assert!(
        accepted >= 10,
        "only {accepted} bases reached the walk — the accepted leg never exercised"
    );
    eprintln!(
        "walk-pin differential: {} bases, {accepted} accepted (identical facts)",
        bases.len()
    );
}

fn outcome(r: &Result<String, (alm::pipeline::Stage, String)>) -> String {
    match r {
        Ok(_) => "accepted".to_string(),
        Err((s, d)) => format!("{}: {}", s.name(), d),
    }
}

/// The subset law at the facts tier: identical lines, with an
/// `Unknown(n)` elem on one side refining to a scalar on the other —
/// the sanctioned refinement, and the only permitted difference. Every
/// other fact family (sites, layouts, ownership, ghosts, fn faces)
/// must match byte-for-byte.
fn facts_equal_modulo_pin_refinement(on: &str, off: &str) -> bool {
    let mut on = on.lines().filter(|l| !l.is_empty());
    let mut off = off.lines().filter(|l| !l.is_empty());
    loop {
        match (on.next(), off.next()) {
            (None, None) => return true,
            (Some(a), Some(b)) => {
                if a == b {
                    continue;
                }
                let is_elem = |l: &str| l.starts_with("  site ") && l.contains(" elem ");
                let refinee = |l: &str| -> (String, String) {
                    // "  site N @line L elem TY layout V" keeps its
                    // identity prefix and its layout; only TY may refine.
                    let (prefix, rest) = l.split_once(" elem ").unwrap_or((l, ""));
                    let layout = rest.split_once(" layout ").map(|x| x.1).unwrap_or("");
                    (prefix.to_string(), layout.to_string())
                };
                if is_elem(a) && is_elem(b) && refinee(a) == refinee(b) {
                    continue;
                }
                return false;
            }
            (None, Some(_)) | (Some(_), None) => return false,
        }
    }
}

#[test]
fn walk_pin_len_deferral_rejects_identically_pin() {
    // The pin's law, now that the checker owns the rejection: the
    // case REJECTS at the analyzer — not panics — with the deferred
    // '#' diagnostic, identically on both lever positions.
    let source = "print(#arg[0])\nlocal n = arg[0] + 1\n";
    let on = analyze_with_lever("len_deferral".into(), source.into(), true);
    let off = analyze_with_lever("len_deferral".into(), source.into(), false);
    match (&on, &off) {
        (Err((stage_on, diags_on)), Err((stage_off, diags_off))) => {
            assert_eq!(
                stage_on.name(),
                "shape analyzer + checker (one walk)",
                "the incident case must reject at the analyzer, not panic"
            );
            assert_eq!(stage_on.name(), stage_off.name());
            assert_eq!(diags_on, diags_off);
            assert!(
                diags_on.contains("'#' requires a Table, String, or Any operand, got Integer"),
                "the len-deferral diagnostic changed: {}",
                diags_on
            );
        }
        _ => panic!(
            "the len-deferral incident case must reject on both lever positions:\n  \
             pins on : {}\n  pins off: {}",
            outcome(&on),
            outcome(&off)
        ),
    }
}

#[test]
fn walk_pin_computed_scalars_stay_legal_pin() {
    let source = "local n = arg[0] + 1\n\
                  local m = n + 1\n\
                  local copy = m\n\
                  local t = { x = arg[0] + 1 }\n\
                  print(m + copy + t.x)\n";
    let on = analyze_with_lever("computed_scalars".into(), source.into(), true);
    let off = analyze_with_lever("computed_scalars".into(), source.into(), false);
    match (&on, &off) {
        (Ok(a), Ok(b)) => assert_eq!(
            a, b,
            "the computed-scalar pins changed the facts — the subset discipline broke"
        ),
        _ => panic!(
            "the computed-scalar program must stay legal on both lever positions:\n  \
             pins on : {}\n  pins off: {}",
            outcome(&on),
            outcome(&off)
        ),
    }
}

#[test]
fn walk_pin_unary_neg_scalar_stays_legal_pin() {
    let source = "local k = -arg[0]\nprint(k)\n";
    let on = analyze_with_lever("unary_neg".into(), source.into(), true);
    let off = analyze_with_lever("unary_neg".into(), source.into(), false);
    match (&on, &off) {
        (Ok(a), Ok(b)) => assert_eq!(
            a, b,
            "the unary-neg pin changed the facts — the subset discipline broke"
        ),
        _ => panic!(
            "the unary-neg program must stay legal on both lever positions:\n  \
             pins on : {}\n  pins off: {}",
            outcome(&on),
            outcome(&off)
        ),
    }
}

#[test]
fn generated_programs_walk_clean() {
    // The generator's base law: every generated program walks
    // (accepts or refuses at Analyze, never panics, never refuses at
    // the front — the generator's grammar is the dialect's subset).
    let mut rng = Rng::new(0xBEEF);
    for i in 0..64 {
        let source = gen_program(&mut rng);
        let out = analyze_with_lever(format!("gen#{i}"), source, true);
        assert!(
            !matches!(&out, Err((s, _)) if matches!(s, alm::pipeline::Stage::Panicked)),
            "a generated program crashed the walk"
        );
        assert!(
            !matches!(&out, Err((s, d)) if s.name() == "front (lexer/parser)" && !d.is_empty()),
            "a generated program failed the front end"
        );
    }
}
