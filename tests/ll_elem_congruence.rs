//! The `.ll` element-congruence law (the pins that compile and then
//! read the emitted LLVM IR text): every `alm_tbl_new` names the
//! walk's element verdict in its esize and flags byte, every access
//! face rides the matching family, and every scalar cell seam
//! allocates the matching storage. The helpers this file owns: the
//! `Elem` lattice the generator tracks, the elem-aware program
//! generator, and the congruence reader — kept here, not in `common`,
//! because only the congruence pins need them.

mod common;

use common::{Rng, compiled};

/// The element verdict a program's table carries.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Elem {
    Int,
    Flt,
    Bool,
    Str,
    Any,
}

impl Elem {
    fn esize(self) -> u64 {
        match self {
            Elem::Bool => 1,
            // Any is the 64-bit NaN-boxed word: one esize with every
            // scalar, the kind flag carries the dynamism.
            Elem::Any => 8,
            _ => 8,
        }
    }

    fn kind_flag(self) -> u8 {
        match self {
            Elem::Int => 0,
            Elem::Flt => 2,
            Elem::Bool => 4,
            Elem::Str => 6,
            Elem::Any => 8,
        }
    }

    fn storage(self) -> Option<&'static str> {
        match self {
            Elem::Int => Some("i64"),
            Elem::Flt => Some("double"),
            Elem::Bool => Some("i8"),
            Elem::Str => Some("ptr"),
            Elem::Any => None,
        }
    }

    fn is_any(self) -> bool {
        self == Elem::Any
    }

    fn join(self, other: Elem) -> Elem {
        if self == other { self } else { Elem::Any }
    }

    fn lit(self, rng: &mut Rng) -> &'static str {
        match self {
            Elem::Int => ["3", "7"][rng.below(2)],
            Elem::Flt => ["2.5", "0.5"][rng.below(2)],
            Elem::Bool => ["true", "false"][rng.below(2)],
            Elem::Str => ["\"s\"", "\"w\""][rng.below(2)],
            Elem::Any => unreachable!("literals are per-kind, Any only arises by joining"),
        }
    }
}

fn elem_name(elem: Elem) -> &'static str {
    match elem {
        Elem::Int => "Int",
        Elem::Flt => "Flt",
        Elem::Bool => "Bool",
        Elem::Str => "Str",
        Elem::Any => "Any",
    }
}

fn witness_kind(rng: &mut Rng) -> Elem {
    [Elem::Int, Elem::Flt, Elem::Bool, Elem::Str][rng.below(4)]
}

fn pick_witness_kind(rng: &mut Rng, locked: Option<Elem>) -> Elem {
    locked.unwrap_or_else(|| witness_kind(rng))
}

fn record_witness(kind: Elem, elem: &mut Option<Elem>) {
    *elem = Some(match *elem {
        Some(e) => e.join(kind),
        None => kind,
    });
}

fn report(source: &str, expected: Elem, detail: String) -> String {
    format!(
        "{detail}\nexpected elem: {}\nprogram:\n{}",
        elem_name(expected),
        source
            .lines()
            .enumerate()
            .map(|(i, l)| format!("  {:2}| {}", i + 1, l))
            .collect::<Vec<_>>()
            .join("\n"),
    )
}

/// The elem-aware generator: every program is valid by construction
/// and carries its expected verdict.
fn gen_program(rng: &mut Rng) -> (String, Elem) {
    let mut elem: Option<Elem> = None;
    let mut lines: Vec<String> = Vec::new();

    let locked: Option<Elem> = if rng.below(20) < 9 {
        Some(witness_kind(rng))
    } else {
        None
    };

    if rng.below(5) == 0 {
        lines.push("local t = {}".to_string());
        let k0 = pick_witness_kind(rng, locked);
        record_witness(k0, &mut elem);
        lines.push(format!("t[{}] = {}", rng.below(8), k0.lit(rng)));
    } else {
        let mixed = locked.is_none() && rng.below(4) == 0;
        let n = 1 + rng.below(2);
        let k0 = pick_witness_kind(rng, locked);
        let entries: Vec<String> = (0..n)
            .map(|i| {
                let k = if mixed && i == 1 {
                    pick_witness_kind(rng, locked)
                } else {
                    k0
                };
                record_witness(k, &mut elem);
                k.lit(rng).to_string()
            })
            .collect();
        lines.push(format!("local t = {{{}}}", entries.join(", ")));
    }

    let stmts = 2 + rng.below(6);
    for _ in 0..stmts {
        match rng.below(11) {
            0 => {
                let k = pick_witness_kind(rng, locked);
                record_witness(k, &mut elem);
                lines.push(format!("t[{}] = {}", rng.below(8), k.lit(rng)));
            }
            1 | 2 => lines.push(format!("print(t[{}])", rng.below(8))),
            3 => lines.push("print(#t)".to_string()),
            4 | 5 => {
                lines.push(ctor_line(rng, locked, &mut elem));
            }
            6 => {
                lines.push("t = nil".to_string());
                lines.push(ctor_line(rng, locked, &mut elem));
            }
            7 => {
                let body = branch_body(rng, locked, &mut elem);
                if rng.below(2) == 0 {
                    let cond = ["true", "false"][rng.below(2)];
                    lines.push(format!("if {cond} then\n{body}\nend"));
                } else {
                    lines.push(format!("do\n{body}\nend"));
                }
            }
            8 | 9 => {
                let cond = ["true", "false"][rng.below(2)];
                let then_body = branch_body(rng, locked, &mut elem);
                let else_body = branch_body(rng, locked, &mut elem);
                lines.push(format!(
                    "if {cond} then\n{then_body}\nelse\n{else_body}\nend"
                ));
            }
            _ => {
                let bound = 2 + rng.below(4);
                match rng.below(3) {
                    0 => {
                        let k = pick_witness_kind(rng, locked);
                        record_witness(k, &mut elem);
                        lines.push(format!(
                            "for i = 0, {bound} do\n  t[i] = {}\nend",
                            k.lit(rng)
                        ));
                    }
                    1 => lines.push(format!("for i = 0, {bound} do\n  print(t[i])\nend")),
                    _ => {
                        let k = pick_witness_kind(rng, locked);
                        record_witness(k, &mut elem);
                        let cond = ["true", "false"][rng.below(2)];
                        lines.push(format!(
                            "while {cond} do\n  t[{}] = {}\n  break\nend",
                            rng.below(8),
                            k.lit(rng)
                        ));
                    }
                }
            }
        }
    }

    lines.push(format!("print(t[{}])", rng.below(8)));

    (
        lines.join("\n") + "\n",
        elem.expect("the opening sequence always witnesses at least one kind"),
    )
}

fn branch_body(rng: &mut Rng, locked: Option<Elem>, elem: &mut Option<Elem>) -> String {
    match rng.below(4) {
        0 => {
            let k = pick_witness_kind(rng, locked);
            record_witness(k, elem);
            format!("t[{}] = {}", rng.below(8), k.lit(rng))
        }
        1 => format!("print(t[{}])", rng.below(8)),
        2 => ctor_line(rng, locked, elem),
        _ => {
            let rebind = ctor_line(rng, locked, elem);
            format!("t = nil\n{rebind}")
        }
    }
}

fn ctor_line(rng: &mut Rng, locked: Option<Elem>, elem: &mut Option<Elem>) -> String {
    let n = rng.below(3);
    if n == 0 {
        return "t = {}".to_string();
    }
    let k0 = pick_witness_kind(rng, locked);
    let entries: Vec<String> = (0..n)
        .map(|i| {
            let k = if i == 1 && locked.is_none() && rng.below(2) == 0 {
                pick_witness_kind(rng, locked)
            } else {
                k0
            };
            record_witness(k, elem);
            k.lit(rng).to_string()
        })
        .collect();
    format!("t = {{{}}}", entries.join(", "))
}

/// The congruence reader: the artifact's allocations, access faces
/// and cell seams all name the expected element.
fn assert_elem_congruence(ll: &str, expected: Elem, context: &str) {
    let mut news = 0usize;
    let mut accesses = 0usize;
    let mut seams = 0usize;
    for line in ll.lines() {
        if line.contains("ptrtoint") {
            continue;
        }
        if let Some(rest) = line.split("@alm_tbl_new(i64 ").nth(1) {
            news += 1;
            let esize: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
            let esize: u64 = esize.parse().unwrap_or(u64::MAX);
            assert_eq!(
                esize,
                expected.esize(),
                "{context}: alm_tbl_new allocated esize {esize}, expected {} for elem {}\
                 \noffending line: {line}",
                expected.esize(),
                elem_name(expected),
            );
            let flags: String = rest
                .split(", i8 ")
                .nth(1)
                .unwrap_or("missing")
                .chars()
                .take_while(|c| c.is_ascii_digit())
                .collect();
            let flags: u8 = flags.trim().parse().unwrap_or(u8::MAX);
            assert_eq!(
                (flags >> 1) & 0x07,
                expected.kind_flag() >> 1,
                "{context}: alm_tbl_new flags byte names elem kind {}, expected {} for elem {}\
                 \noffending line: {line}",
                (flags >> 1) & 0x07,
                expected.kind_flag() >> 1,
                elem_name(expected),
            );
            assert_eq!(
                flags & 0x80,
                0,
                "{context}: flat scalar program allocated a nested-table ctor\
                 \noffending line: {line}"
            );
        }
        if line.contains("call") && line.contains("@alm_tbl_") {
            let sym_start = line.find("@alm_tbl_").expect("checked above");
            let tail = &line[sym_start..];
            let sym: &str = &tail[..tail.find('(').unwrap_or(tail.len())];
            if sym.starts_with("@alm_tbl_get") || sym.starts_with("@alm_tbl_set") {
                accesses += 1;
                assert_eq!(
                    sym.contains("_any"),
                    expected.is_any(),
                    "{context}: access face {sym} is {} family, expected {} for elem {}\
                     \noffending line: {line}",
                    if sym.contains("_any") {
                        "an Any"
                    } else {
                        "a scalar"
                    },
                    if expected.is_any() {
                        "the Any"
                    } else {
                        "the scalar"
                    },
                    elem_name(expected),
                );
                if sym == "@alm_tbl_get" {
                    let tail_size: String = line
                        .rsplit("i64 ")
                        .next()
                        .unwrap_or("missing")
                        .chars()
                        .take_while(|c| c.is_ascii_digit())
                        .collect();
                    let tail_size: u64 = tail_size.trim().parse().unwrap_or(u64::MAX);
                    assert_eq!(
                        tail_size,
                        expected.esize(),
                        "{context}: scalar alm_tbl_get names cell size {tail_size}, expected {} \
                         for elem {}\noffending line: {line}",
                        expected.esize(),
                        elem_name(expected),
                    );
                }
            }
        }
        if line.contains(" = alloca ") && (line.contains(".dst") || line.contains(".valp")) {
            seams += 1;
            let storage = line.rsplit("alloca ").next().unwrap_or("").trim();
            match expected.storage() {
                Some(want) => assert_eq!(
                    storage,
                    want,
                    "{context}: cell seam allocates `{storage}`, expected `{want}` for elem {}\
                     \noffending line: {line}",
                    elem_name(expected),
                ),
                None => panic!(
                    "{context}: scalar cell seam under an Any expectation — Any cells ride \
                     i64 register faces and must never touch a cell seam\
                     \noffending line: {line}"
                ),
            }
        }
    }
    assert!(
        news >= 1,
        "{context}: the artifact contains no alm_tbl_new — the ctor never lowered"
    );
    assert!(
        accesses >= 1,
        "{context}: the artifact contains no @alm_tbl_get*/@alm_tbl_set* calls — \
         table accesses never lowered"
    );
    if !expected.is_any() {
        assert!(
            seams >= 1,
            "{context}: the artifact contains no scalar cell seams for elem {} — \
             the accesses never touched a cell",
            elem_name(expected)
        );
    }
}

/// `generated_programs_keep_one_elem_truth`: 400 generated programs,
/// each valid by construction, each artifact congruent with its
/// expected element — and the generator's own distribution pinned so
/// the sweep cannot silently narrow.
#[test]
fn generated_programs_keep_one_elem_truth() {
    const SEED: u64 = 0x2026_1021;
    const PROGRAMS: usize = 400;
    let mut rng = Rng::new(SEED);
    let mut any_expected = 0usize;
    let mut bool_expected = 0usize;

    for _ in 0..PROGRAMS {
        let (source, expected) = gen_program(&mut rng);
        any_expected += usize::from(expected.is_any());
        bool_expected += usize::from(expected == Elem::Bool);
        match compiled("property.lua".to_string(), source.clone(), true) {
            Ok(ll) => assert_elem_congruence(&ll, expected, "generated program"),
            Err((stage, diags)) => panic!(
                "{}",
                report(
                    &source,
                    expected,
                    format!(
                        "valid-by-construction program was rejected at {}: {}",
                        stage.name(),
                        diags
                    ),
                )
            ),
        }
    }

    assert!(
        (PROGRAMS / 4..=PROGRAMS * 3 / 4).contains(&any_expected),
        "skewed Elem::Any distribution: {any_expected}/{PROGRAMS} generated programs \
         expected Any (expected between 25% and 75%)"
    );
    assert!(
        bool_expected >= PROGRAMS / 20,
        "only {bool_expected}/{PROGRAMS} generated programs stayed homogeneous Elem::Bool \
         (esize 1 path under-exercised)"
    );
}

/// `generator_sweep_survives_fresh_seeds`: 32 fresh seeds ×
/// 125 programs each — the generator never runs out of Any adoptions
/// or esize-1 Bool shapes.
#[test]
fn generator_sweep_survives_fresh_seeds() {
    const SEEDS: u64 = 32;
    const PROGRAMS_PER_SEED: usize = 125;
    let mut any_expected = 0usize;
    let mut bool_expected = 0usize;
    let mut total = 0usize;

    for seed in 0..SEEDS {
        let mut rng = Rng::new(0x5EED_0000 ^ (seed << 32) ^ seed);
        for _ in 0..PROGRAMS_PER_SEED {
            let (source, expected) = gen_program(&mut rng);
            any_expected += usize::from(expected.is_any());
            bool_expected += usize::from(expected == Elem::Bool);
            total += 1;
            match compiled("property.lua".to_string(), source.clone(), true) {
                Ok(ll) => {
                    assert_elem_congruence(&ll, expected, &format!("seed sweep (seed {seed})"))
                }
                Err((stage, diags)) => panic!(
                    "{}",
                    report(
                        &source,
                        expected,
                        format!(
                            "valid-by-construction program (sweep seed {seed}) was rejected \
                             at {}: {}",
                            stage.name(),
                            diags
                        ),
                    )
                ),
            }
        }
    }

    assert_eq!(total, SEEDS as usize * PROGRAMS_PER_SEED);
    assert!(
        any_expected >= total / 8,
        "sweep never exercised Any adoption: {any_expected}/{total}"
    );
    assert!(
        bool_expected >= total / 20,
        "sweep under-exercised the esize-1 Bool path: {bool_expected}/{total}"
    );
}

/// `hand_pinned_shapes_match_the_any_law`: the fourteen
/// hand-pinned shapes (rebinds, branches, loops, mixed ctor entries)
/// each carry their judged element verdict into the artifact.
#[test]
fn hand_pinned_shapes_match_the_any_law() {
    let cases: &[(&str, Elem)] = &[
        (
            "local t = {1}\nt = nil\nt = {}\nt[0] = 2.5\nprint(t[0])\n",
            Elem::Any,
        ),
        ("local t = {1}\nt[0] = 2.5\nprint(t[0])\n", Elem::Any),
        (
            "local t = {1}\nt = {}\nt[0] = 2.5\nprint(t[0])\n",
            Elem::Any,
        ),
        ("local t = {}\nt[0] = 2.5\nprint(t[0])\n", Elem::Flt),
        (
            "local t = {}\nt[0] = 1\nt[1] = 2.5\nprint(t[0])\n",
            Elem::Any,
        ),
        (
            "local t = {1}\nif true then\n  t = nil\n  t = {2.5}\nend\nprint(t[0])\n",
            Elem::Any,
        ),
        (
            "local t = {1}\nprint(t[0])\nt[0] = 2.5\nprint(t[0])\n",
            Elem::Any,
        ),
        ("local t = {1}\nt[0] = 2\nt = {3}\nprint(t[0])\n", Elem::Int),
        ("local t = {true}\nt[1] = false\nprint(t[1])\n", Elem::Bool),
        ("local t = {\"s\"}\nt[0] = 2.5\nprint(t[0])\n", Elem::Any),
        (
            "local t = {1}\nif false then\n  t[0] = 2.5\nend\nprint(t[0])\n",
            Elem::Any,
        ),
        (
            "local t = {}\nfor i = 0, 3 do\n  t[i] = 2.5\nend\nprint(t[0])\n",
            Elem::Flt,
        ),
        (
            "local t = {1}\nfor i = 0, 3 do\n  t[i] = 2.5\nend\nprint(t[0])\n",
            Elem::Any,
        ),
        (
            "local t = {true}\nwhile true do\n  t[0] = false\n  break\nend\nprint(t[0])\n",
            Elem::Bool,
        ),
    ];
    for (source, expected) in cases {
        match compiled("property.lua".to_string(), source.to_string(), true) {
            Ok(ll) => assert_elem_congruence(&ll, *expected, "hand-pinned shape"),
            Err((stage, diags)) => panic!(
                "{}",
                report(
                    source,
                    *expected,
                    format!("hand-pinned shape rejected at {}: {diags}", stage.name()),
                )
            ),
        }
    }
}

/// `monomorphic_blocks_keep_one_elem_truth`: generated
/// monomorphic blocks behind closure fences keep their element — no
/// block degrades the whole program to Any.
#[test]
fn monomorphic_blocks_keep_one_elem_truth() {
    const SEED: u64 = 0xCAFE_BABE_2026;
    let mut rng = Rng::new(SEED);

    let types = [Elem::Int, Elem::Flt, Elem::Bool];

    for iteration in 0..50 {
        let mut script_lines = Vec::new();
        let num_blocks = 2 + rng.below(4);

        for block_idx in 0..num_blocks {
            let elem = types[rng.below(types.len())];
            let lit0 = elem.lit(&mut rng);
            let lit1 = elem.lit(&mut rng);

            script_lines.push("do".to_string());
            script_lines.push(format!(
                "  local tbl_{block_idx} = {{ [0] = {lit0}, [1] = {lit1} }}"
            ));
            script_lines.push(format!(
                "  local idx_map_{block_idx} = {{ [0] = 0, [1] = 1 }}"
            ));
            script_lines.push(format!("  local function Fetch_{block_idx}(k)"));
            script_lines.push(format!(
                "    return tbl_{block_idx}[idx_map_{block_idx}[k]]"
            ));
            script_lines.push("  end".to_string());
            script_lines.push(format!("  local function Wrap_{block_idx}(k)"));
            script_lines.push(format!("    return Fetch_{block_idx}(k)"));
            script_lines.push("  end".to_string());
            script_lines.push(format!("  print(Wrap_{block_idx}(0))"));
            script_lines.push("end".to_string());
        }

        let full_program = script_lines.join("\n") + "\n";

        match compiled("property.lua".to_string(), full_program.clone(), true) {
            Ok(ll) => {
                assert!(
                    !ll.contains("@alm_tbl_get_any"),
                    "iteration {iteration}: monomorphic blocks degraded to Any\n{full_program}"
                );
            }
            Err((stage, diags)) => {
                panic!(
                    "iteration {iteration}: valid monomorphic blocks rejected \
                     at {}: {}\n{full_program}",
                    stage.name(),
                    diags
                );
            }
        }
    }
}

/// `rebind_adoption_probes_stay_pinned`: the rebind adoption
/// probes keep their element through the rebind, and the nested
/// adoption probes mint the inner table packed for Any at esize 8
/// (the nested case's own count, excluding the ptrtoint lanes).
#[test]
fn rebind_adoption_probes_stay_pinned() {
    let flat: &[(&str, Elem)] = &[
        (
            "local t = {1}\nlocal u = t\nt = {2.5}\nprint(t[0])\nprint(u[0])\n",
            Elem::Any,
        ),
        (
            "local t = {1}\nlocal u = t\nt = nil\nprint(u[0])\n",
            Elem::Int,
        ),
    ];
    for (source, expected) in flat {
        match compiled("property.lua".to_string(), source.to_string(), true) {
            Ok(ll) => assert_elem_congruence(&ll, *expected, "rebind adoption probe"),
            Err((stage, diags)) => panic!(
                "{}",
                report(
                    source,
                    *expected,
                    format!("adoption probe was rejected at {}: {diags}", stage.name()),
                )
            ),
        }
    }
    for source in [
        "local t = {{1}}\nt = {{2.5}}\nprint(t[0][0])\n",
        "local t = {{1}}\nt = nil\nt = {{2.5}}\nprint(t[0][0])\n",
    ] {
        let ll = compiled("property.lua".to_string(), source.to_string(), true).unwrap_or_else(
            |(stage, diags)| {
                panic!(
                    "{}",
                    report(
                        source,
                        Elem::Any,
                        format!(
                            "nested adoption probe was rejected at {}: {diags}",
                            stage.name()
                        ),
                    )
                )
            },
        );
        let inner_any = ll
            .lines()
            .filter(|l| !l.contains("ptrtoint"))
            .filter(|l| l.contains("@alm_tbl_new(i64 8, i8 8)"))
            .count();
        assert_eq!(
            inner_any, 2,
            "nested adoption probe: expected both inner ctors packed for Any at esize 8 \
             (retroactive packing)\nprogram:\n{source}"
        );
        assert!(
            ll.lines()
                .any(|l| l.contains("@alm_tbl_get_any") || l.contains("@alm_tbl_set_any")),
            "nested adoption probe: no Any face in the artifact — the packed cells lost \
             their dynamic faces\nprogram:\n{source}"
        );
    }
    assert!(
        compiled(
            "property.lua".to_string(),
            "local f = function() return 1 end\ndo\n  f = function() return 2 end\nend\nprint(f())\n"
                .to_string(),
            true
        )
        .is_ok(),
        "block-scoped fn rebind must compile (the rebind takes effect)"
    );
    let (_, diags) = compiled(
        "property.lua".to_string(),
        "local t = {1}\nlocal u = t\nprint(t[0])\n".to_string(),
        true,
    )
    .expect_err("a read through a moved name must reject");
    assert!(
        diags.contains("may be moved here"),
        "moved read rejected with the wrong diagnostic: {diags}"
    );
}
