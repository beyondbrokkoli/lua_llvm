//! [surface] The compat presets' corpus equivalence: compiling through
//! `--compat=lua5.4` / `--compat=luajit` must be byte-identical to
//! compiling with the explicit flag spellings, and `--compat=alm`
//! byte-identical to the default surface — across every locked case
//! the flags apply to. The expansion rides the same `Flag` law, so the
//! emitted module cannot know which spelling chose it.

use alm::pipeline;
use alm::presets::Preset;
use alm::source::SourceFile;
use alm::surface::{Flag, Surface};
use std::path::{Path, PathBuf};

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

/// A locked case's `-- FLAGS:` words (run.lua `parse_pins`' grammar).
fn flags_of(text: &str) -> Vec<String> {
    text.lines()
        .find_map(|l| l.strip_prefix("-- FLAGS:"))
        .into_iter()
        .flat_map(str::split_whitespace)
        .map(str::to_string)
        .collect()
}

/// The surface the case's explicit flags build (the driver's parse,
/// minus the non-surface words `--exe`/`--module-root=`). Every
/// surface flag the corpus can carry parses here, `--div=` and
/// `--floor-div=` included — a flag the filter drops would silently
/// compile the case on a surface its header does not name.
fn explicit_surface(flags: &[String]) -> Surface {
    let mut surface = Surface::default();
    for word in flags {
        if word.starts_with("--index-base=")
            || word.starts_with("--for-limit=")
            || word.starts_with("--len=")
            || word.starts_with("--div=")
            || word.starts_with("--floor-div=")
        {
            Flag::parse(word)
                .expect("a corpus surface flag")
                .apply(&mut surface);
        }
    }
    surface
}

/// The module root the case anchors (`--module-root=DIR`, relative to
/// the repo root, the way the harness passes it).
fn module_root_of(flags: &[String]) -> Option<PathBuf> {
    flags.iter().find_map(|w| {
        w.strip_prefix("--module-root=")
            .filter(|raw| !raw.is_empty())
            .map(|raw| root().join(raw))
    })
}

/// One locked case compiled through `surface`: the exact LLVM IR text
/// a build would link.
fn compile_locked(
    case: &Path,
    text: &str,
    surface: &Surface,
    standalone: bool,
    module_root: Option<&Path>,
) -> String {
    let src = SourceFile::new(case.display().to_string(), text.to_string());
    pipeline::compile_to_llvm(&src, surface, module_root, case, standalone).unwrap_or_else(
        |diags| {
            panic!(
                "{} refused: {}",
                case.display(),
                diags
                    .iter()
                    .map(|d| d.render())
                    .collect::<Vec<_>>()
                    .join(" | ")
            )
        },
    )
}

/// Across every locked case the flags apply to: the
/// `--index-base=1 --for-limit=inclusive` cases compile byte-identically
/// through `--compat=lua5.4` and `--compat=luajit` as through the
/// explicit spellings; the base-0 cases that the default surface
/// accepts compile byte-identically through `--compat=alm` as through
/// the default surface.
#[test]
fn compat_presets_are_byte_identical_to_their_explicit_flags() {
    let mut both = 0usize;
    let mut base0 = 0usize;
    let mut runtime_lane = 0usize;
    let locks = std::fs::read_dir(root().join("lock")).expect("the lock observatory");
    let mut stems: Vec<String> = locks
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| n.ends_with(".ll"))
        .map(|n| n.trim_end_matches(".ll").to_string())
        .collect();
    stems.sort();

    for stem in &stems {
        let case = root().join("cases").join(format!("{stem}.lua"));
        let text =
            std::fs::read_to_string(&case).unwrap_or_else(|e| panic!("{}: {e}", case.display()));
        let flags = flags_of(&text);
        let standalone = flags.iter().any(|w| w == "--exe");
        let module_root = module_root_of(&flags);
        let has_base1 = flags.iter().any(|w| w == "--index-base=1");
        let has_inclusive = flags.iter().any(|w| w == "--for-limit=inclusive");

        if has_base1 && has_inclusive {
            both += 1;
            // The preset's full explicit spelling: the case's own flags
            // plus the preset's own toggles — `--compat=lua5.4` expands
            // to `--index-base=1 --for-limit=inclusive --len=run
            // --div=runtime` since I-44 gave div-mode its family, and
            // the pin's explicit side carries the same four.
            let mut explicit = explicit_surface(&flags);
            Flag::parse("--len=run").unwrap().apply(&mut explicit);
            Flag::parse("--div=runtime").unwrap().apply(&mut explicit);
            let golden =
                compile_locked(&case, &text, &explicit, standalone, module_root.as_deref());
            for name in ["lua5.4", "luajit"] {
                let preset = Preset::parse(name).expect("a named preset");
                let mut surface = Surface::default();
                for flag in preset.flags() {
                    flag.apply(&mut surface);
                }
                let via_preset =
                    compile_locked(&case, &text, &surface, standalone, module_root.as_deref());
                assert_eq!(
                    golden, via_preset,
                    "{stem}: --compat={name} drifted from the explicit flags"
                );
            }
        } else if flags
            .iter()
            .any(|w| w == "--div=runtime" || w.starts_with("--compat="))
        {
            // The runtime div lane's carriers (I-44): their runtime
            // divisors refuse under the default surface — which is
            // exactly what `--compat=alm` expands to — so the preset
            // has no program to agree with here, and no preset expands
            // to a base-0 runtime-div surface at all. The case's own
            // surface is pinned by its lock. (The `--compat=` clause
            // is for any future locked compat-carrier; the five
            // `*_luajit_rejected` twins are negatives, never locked,
            // and never in this population.)
            runtime_lane += 1;
        } else if flags.iter().any(|w| w.starts_with("--nil=")) {
            // The nil-surface carriers (Card 23): a case whose FLAGS name
            // an explicit `--nil` surface does not ride the default
            // surface the base-0 population compares against —
            // `--compat=alm` expands to the default's nil law, and a
            // case pinned to the other polarity has no program under it
            // (measured on strkey_one_empty — RETIRED 12-14 as a Card 62
            // consequence, the lead's ruling: the one-empty law was the
            // zero surface's, its mechanical coverage rides the
            // record_strkey_* / strkey_repr_chokepoints family). The arm
            // stays for any future nil carrier; its FLAGS pin the case's
            // own surface, and run.lua holds its EXPECT pins at those
            // flags.
            runtime_lane += 1;
        } else if !has_base1 {
            base0 += 1;
            let golden = compile_locked(
                &case,
                &text,
                &Surface::default(),
                standalone,
                module_root.as_deref(),
            );
            let mut surface = Surface::default();
            for flag in Preset::Alm.flags() {
                flag.apply(&mut surface);
            }
            let via_preset =
                compile_locked(&case, &text, &surface, standalone, module_root.as_deref());
            assert_eq!(
                golden, via_preset,
                "{stem}: --compat=alm drifted from the default surface"
            );
        }
    }

    assert!(
        both >= 5,
        "the both-flags group shrank to {both} — the preset pin's population is the corpus's"
    );
    assert!(
        base0 >= 100,
        "the base-0 group shrank to {base0} — the alm-preset pin's population is the corpus's"
    );
    assert!(
        runtime_lane >= 8,
        "the runtime-lane skip shrank to {runtime_lane} — the eight I-44 carriers \
         plus the nil-surface carrier (Card 23) are the locked cases the default \
         surface refuses"
    );
    println!("preset_pins: {both} both-flags cases + {base0} base-0 cases, all byte-identical");
}
