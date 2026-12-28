//! The Lua differential judge: `lua5.4` and `luajit` run every corpus
//! case real Lua can run; where the two runtimes agree, alm must agree
//! too. The judge never guesses — a runtime pair it cannot arbitrate is
//! its own verdict, never a pass.
//!
//! Four lanes per judged or catalogued-divergent case, each from its
//! own scratch cwd (alm's build drops artifacts into its working
//! directory):
//!
//! | lane   | binary                | invocation |
//! |---|---|---|
//! | 5.4    | `lua5.4`              | `lua5.4 <case>` |
//! | jit    | `luajit`              | `luajit <case>` |
//! | alm    | alm's release binary  | `alm -o libalm_out.so <case>` — the lib lane; the banner `script_stdout` strips is stripped here too |
//! | compat | alm's release binary  | `alm --compat=lua5.4 -o libalm_out.so <case>` — divergence entries only: does the Lua compat preset close the divergence its default surface carries? |
//!
//! The verdict algebra is pure and unit-pinned: `judge` compares the
//! two Lua lanes first (they arbitrate each other) and alm against
//! their agreement. `consensus_pass_implies_both` is the load-bearing
//! law — a pass means alm agreed with both runtimes, not with either.
//!
//! The corpus splits five ways, and all five are frozen here so
//! every drift is a named failure, never a silent skip:
//!
//! * **judged** — both runtimes ran clean and agreed, alm agreed too.
//!   The judged set is the census partition's residual — the class
//!   totals must sum to the corpus the judge enumerated — so a case
//!   entering or leaving this set without a catalog move fails the
//!   partition assert.
//! * **`LUA_DIVERGENCES`** — real Lua runs the case clean and
//!   disagrees with the alm pins *by dialect law* (base-0 rows,
//!   zero-rendered absent reads, the exclusive for-limit). Each entry
//!   names its law and its `Compat` verdict, both frozen from
//!   observation: the entry re-verifies every run, the compat lane
//!   re-proves (or re-refutes) that `--compat=lua5.4` closes the
//!   divergence, and if the divergence ever closes on the default
//!   surface the test says "retire". Each entry's case carries
//!   `-- EXPECT_LUA54:` pins — the compat lane's own output, seeded
//!   mechanically (I-41b) — and the compat lane must print them line
//!   for line (H9: real Lua judges `--compat=lua5.4`, never the default
//!   surface); the quarantined exception is [`Compat::Silent`], and an
//!   entry that is neither pinned nor quarantined is a named failure.
//! * **`LUA_OUTSIDE`** — real Lua cannot run the case at all (alm
//!   census intrinsics, base-0 row reads that nil out). Each entry
//!   names its law, and the law's refusal signature is enforced, not
//!   assumed: both-refused laws must have both runtimes refuse,
//!   `Law::FillCollapse` must hit the 5.4 lane's cap. A case real Lua
//!   starts running must be promoted, not skipped. The `//` floor
//!   division split left this catalog in I-42: the `--floor-div`
//!   surface flag now carries it, the LuaJIT preset refuses at the
//!   front, and the five former entries' sources are pinned by their
//!   `*_luajit_rejected` twins in the negative lane.
//! * **skip classes** — panic/negative lanes, XFAIL pins, `-- ARGS:`,
//!   explicit `-- FLAGS:`, side-effect words, pinless positives —
//!   named per case in the snapshot `tests/census/judge_classes.txt`
//!   (the omni-watch census idiom, names not counts).
//! * **judge divergence / `LUA_SPLITS`** — `lua5.4` and `luajit`
//!   disagree where both ran clean. The corpus holds exactly one such
//!   split, and it is catalogued, never skipped: `main_diff` under
//!   `Law::IntRender` — lua5.4 prints the Phase Z checksum integer
//!   exactly, LuaJIT's doubles render `6.0047995030733e+15`, and alm's
//!   default surface sides with lua5.4, so the case's pins ride the
//!   lua5.4 side. The `//` split that used to be the flagged candidates'
//!   horizon landed in I-42 as the `--floor-div` surface flag; any
//!   further runtime split is the next flag that divides
//!   `Preset::Lua54` from `Preset::Luajit` (`presets.rs`).
//!
//! alm's **release** binary is judged (`ALM_BIN`, else
//! `target/release/alm`; `cargo test` does not rebuild it — the same
//! exposure `omni_watch` documents). The alm pins themselves stay
//! `run.lua`'s business: this judge reads them as the alm record for
//! divergence detection, it does not re-gate them.
//!
//! Runtime cost: ~125 alm compiles plus ~470 Lua spawns, about half a
//! minute — the price of judging the compiler against two live
//! runtimes on every battery.

mod common;

use common::{alm_bin, cases_dir};
use std::fs;
use std::io::Read;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

// ————————————————————————————————————————————————————————————————————————
// The verdict algebra: pure, no subprocess anywhere in this section.
// ————————————————————————————————————————————————————————————————————————

/// One lane's observable: the program's stdout, split the way
/// `conf.lua`'s `split_lines` splits — CRLF folded to LF, one trailing
/// newline dropped, every other newline a boundary (a bare trailing
/// blank line survives as an empty line, exactly as the pins see it).
type Out = Vec<String>;

/// The judge's verdict over one case's three lanes.
#[derive(Debug, PartialEq, Eq)]
enum Verdict {
    /// Both runtimes agree and alm agrees with them.
    Pass,
    /// `lua5.4` and `luajit` disagree: no alm verdict is possible. The
    /// judge refuses to arbitrate a runtime split — this is the
    /// surface law that must split the two Lua compat presets.
    JudgeDiverged { lua54: Out, luajit: Out },
    /// The runtimes agree; alm disagrees with their consensus.
    Mismatch { lua: Out, alm: Out },
}

/// Compare the Lua lanes first: they arbitrate each other, and alm is
/// judged only against their agreement — never against one of them.
fn judge(lua54: &Out, luajit: &Out, alm: &Out) -> Verdict {
    if lua54 != luajit {
        return Verdict::JudgeDiverged {
            lua54: lua54.clone(),
            luajit: luajit.clone(),
        };
    }
    if alm != lua54 {
        return Verdict::Mismatch {
            lua: lua54.clone(),
            alm: alm.clone(),
        };
    }
    Verdict::Pass
}

/// The diff wording names one line, one-based, both sides.
fn describe(v: Option<&String>) -> &str {
    match v {
        Some(s) => s,
        None => "<none>",
    }
}

/// The first line two observables disagree on, worded the way the
/// corpus battery words an EXPECT mismatch.
fn first_diff(want: &[String], got: &[String]) -> Option<String> {
    let n = want.len().max(got.len());
    let mut i = 0;
    while i < n {
        let w = want.get(i);
        let g = got.get(i);
        if w != g {
            return Some(format!(
                "line {}: want '{}', got '{}'",
                i + 1,
                describe(w),
                describe(g)
            ));
        }
        i += 1;
    }
    None
}

#[cfg(test)]
mod laws {
    use super::{Out, Verdict, first_diff, judge, parse_pins};

    fn out(lines: &[&str]) -> Out {
        lines.iter().map(|l| l.to_string()).collect()
    }

    /// The load-bearing law, over the shapes the corpus produces: a
    /// pass holds exactly when alm agreed with both runtimes — and the
    /// two runtimes agreed with each other.
    #[test]
    fn consensus_pass_implies_both() {
        // Full agreement passes.
        let three = out(&["3"]);
        assert_eq!(judge(&three, &three, &three), Verdict::Pass);
        // alm against one runtime only is not a pass: the other
        // runtime's vote is heard first.
        let a = out(&["3"]);
        let b = out(&["4"]);
        assert_eq!(
            judge(&a, &b, &a),
            Verdict::JudgeDiverged {
                lua54: a,
                luajit: b
            }
        );
        // The runtimes agree; alm does not.
        let lua = out(&["5"]);
        let alm = out(&["6"]);
        assert_eq!(judge(&lua, &lua, &alm), Verdict::Mismatch { lua, alm });
        // Empty stdout is an observable like any other.
        let empty: Out = Out::new();
        assert_eq!(judge(&empty, &empty, &empty), Verdict::Pass);
    }

    /// A runtime divergence is never a pass, whatever alm printed: the
    /// judge has no consensus to judge alm against.
    #[test]
    fn divergence_is_never_a_pass() {
        let lua54 = out(&["1", "2"]);
        let luajit = out(&["1"]);
        for alm in [&lua54, &luajit] {
            assert_ne!(judge(&lua54, &luajit, alm), Verdict::Pass);
        }
    }

    /// The mismatch is line-exact in both directions: an extra line, a
    /// missing line and a changed character are all mismatches — the
    /// same law `run.lua`'s `expect_mismatch` applies to the pins.
    #[test]
    fn mismatch_is_line_exact() {
        let lua = out(&["10", "20"]);
        for alm in [
            out(&["10"]),
            out(&["10", "20", "30"]),
            out(&["10", "2 "]),
            out(&["10", "20", ""]),
        ] {
            assert_ne!(judge(&lua, &lua, &alm), Verdict::Pass, "{alm:?}");
        }
    }

    /// The diff wording names one line, one-based, both sides.
    #[test]
    fn first_diff_is_one_based_and_complete() {
        let want = out(&["a", "b"]);
        assert_eq!(first_diff(&want, &want), None);
        assert_eq!(
            first_diff(&want, &out(&["a", "c"])),
            Some("line 2: want 'b', got 'c'".to_string())
        );
        assert_eq!(
            first_diff(&want, &out(&["a"])),
            Some("line 2: want 'b', got '<none>'".to_string())
        );
        assert_eq!(
            first_diff(&want, &out(&["a", "b", "c"])),
            Some("line 3: want '<none>', got 'c'".to_string())
        );
    }

    /// The XFAIL reason is the marker's text plus each immediately
    /// following comment line that carries no pin keyword, joined by
    /// one space — it stops at a blank line, a code line, or any pin
    /// line. The census behavior stays: xfail ⇔ marker present.
    #[test]
    fn xfail_reason_joins_until_it_must_stop() {
        // A three-line marker joins into one sentence.
        let pins = parse_pins(
            "-- EXPECT: 1\n-- XFAIL: the law waits\n-- for its lane\n-- to land\nlocal t = {}\n",
        );
        assert!(pins.xfail);
        assert_eq!(
            pins.xfail_reason.as_deref(),
            Some("the law waits for its lane to land")
        );
        // A blank line ends the reason; later prose is not absorbed.
        let pins = parse_pins("-- XFAIL: first paragraph\n\n-- prose of a new paragraph\n");
        assert!(pins.xfail);
        assert_eq!(pins.xfail_reason.as_deref(), Some("first paragraph"));
        // A pin line after the marker ends the reason and still parses.
        let pins = parse_pins("-- XFAIL: the reason\n-- FLAGS: --len=reserve\n-- more prose\n");
        assert!(pins.xfail);
        assert_eq!(pins.xfail_reason.as_deref(), Some("the reason"));
        assert_eq!(pins.flags.as_deref(), Some("--len=reserve"));
        // The marker alone carries the census: xfail ⇔ marker present.
        assert!(parse_pins("-- XFAIL:\n").xfail);
    }

    /// The grammar's second EXPECT prefix and its tripwire (I-41b): the
    /// default surface's pins and the compat surface's land in their
    /// own lists, an empty pin is a pin on an empty line, and a prefix
    /// outside the grammar is recorded in file order — never dropped.
    /// Digits are the EXPECT family's alone and a key opens on an
    /// uppercase letter (`conf.lua`'s two patterns, mirrored).
    #[test]
    fn expect_lua54_pins_and_unknown_prefixes_are_recorded() {
        let pins = parse_pins(
            "-- EXPECT: 1\n  --EXPECT: 2\n-- EXPECT_LUA54: 0\n-- EXPECT_LUA54:\n\
             -- EXPECT_LUA45: 9\n-- XFIAL: x\n",
        );
        assert_eq!(pins.expect, ["1", "2"]);
        assert_eq!(pins.expect_lua54, ["0", ""]);
        assert_eq!(pins.unknown, ["EXPECT_LUA45", "XFIAL"]);
        // A case never seeded carries no compat pins — and no tripwire.
        let pins = parse_pins("-- EXPECT: 1\nlocal x = 1\n");
        assert!(pins.expect_lua54.is_empty());
        assert!(pins.unknown.is_empty());
        // A compat pin line is a pin line: it ends an XFAIL reason.
        let pins = parse_pins("-- XFAIL: waits\n-- EXPECT_LUA54: 3\n-- more prose\n");
        assert_eq!(pins.xfail_reason.as_deref(), Some("waits"));
        assert_eq!(pins.expect_lua54, ["3"]);
        // Prose in both grammars, so never a tripwire: a digit outside
        // the EXPECT family, a key opening on an underscore, a lowercase
        // spelling.
        let pins = parse_pins("-- FLAGS2: --exe\n-- _XFAIL: x\n-- expect_lua54: 7\n");
        assert!(pins.flags.is_none());
        assert!(!pins.xfail);
        assert!(pins.unknown.is_empty());
        assert!(pins.expect_lua54.is_empty());
    }
}

// ————————————————————————————————————————————————————————————————————————
// The dialect laws. One entry, one law: the reason a case cannot ride
// the consensus judge, worded for the failure that names it.
// ————————————————————————————————————————————————————————————————————————

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Law {
    /// alm's default surface indexes rows from 0 (`--index-base=0`,
    /// `Preset::Alm`); Lua's rows start at 1, so the same reads land a
    /// slot apart. The default surface is the corpus's own — this law
    /// is the alm dialect, not a defect.
    BaseZeroRow,
    /// alm's default numeric for excludes the limit
    /// (`--for-limit=exclusive`, the desugar's latch); Lua trips the
    /// limit when reached, so trip counts differ by one.
    ForLimitExclusive,
    /// The case calls an alm census intrinsic (`sys_alloc_count`,
    /// `sys_exec_count`) real Lua does not define.
    CensusIntrinsic,
    /// alm's length law takes `#` of a scalar row value; Lua refuses
    /// `#` of a number.
    ScalarLen,
    /// alm lexes `#` as a line comment anywhere in the chunk; Lua
    /// honors a `#` shebang only on line 1.
    HashComment,
    /// Dotted function sugar (`function Deep.Nest.f`) auto-creates the
    /// global chain in alm; Lua indexes a nil global.
    DottedSugar,
    /// alm's fill law collapses a loop nest real Lua runs literally:
    /// the case terminates under alm within its pin, but the Lua lane
    /// is stopped by its timeout.
    FillCollapse,
    /// The corpus's one runtime-vs-runtime split: lua5.4 prints the
    /// large integer checksum exactly; LuaJIT's doubles render the
    /// same value `6.0047995030733e+15`. alm's default surface sides
    /// with lua5.4 — a law of the two runtimes, not an alm divergence.
    IntRender,
}

impl Law {
    fn reason(self) -> &'static str {
        match self {
            Law::BaseZeroRow => {
                "alm's default surface indexes rows from 0; Lua's start at 1 — the same reads land a slot apart"
            }
            Law::ForLimitExclusive => {
                "alm's default numeric for excludes the limit; Lua trips it — trip counts differ by one"
            }
            Law::CensusIntrinsic => {
                "the case calls an alm census intrinsic real Lua does not define"
            }
            Law::ScalarLen => {
                "alm's length law takes # of a scalar row value; Lua refuses # of a number"
            }
            Law::HashComment => {
                "alm lexes # as a line comment anywhere; Lua honors a shebang only on line 1"
            }
            Law::DottedSugar => {
                "dotted function sugar auto-creates the global chain in alm; Lua indexes a nil global"
            }
            Law::FillCollapse => {
                "alm's fill law collapses a loop nest real Lua runs literally; the Lua lane times out"
            }
            Law::IntRender => {
                "lua5.4 prints the integer exactly; LuaJIT's doubles render 6.0047995030733e+15"
            }
        }
    }
}

/// What alm's Lua-compat surface (`--compat=lua5.4`) does to the
/// divergence — frozen from the observed compat lane, not assumed
/// from the law. The distinction matters: the base-0 shift closes
/// under the compat surface wherever the case's reads all land on
/// keys Lua also defines, but a case that reads a slot Lua leaves
/// nil stays apart, because alm renders an absent scalar read as its
/// element's zero value and Lua renders `nil` — the zero-render law
/// rides on top of indexing and no preset flag addresses it today.
///
/// The verdicts are due to retire into the pins (I-41b): a seeded
/// case's `-- EXPECT_LUA54:` block is the compat lane's bytes, and a
/// `Closed` entry's are lua5.4's — `verify_divergence` holds the lane
/// to both, so the enum states what the pins already carry. `Silent`
/// is the exception that keeps its own weight: nothing to pin, so the
/// verdict is the record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Compat {
    /// The compat surface produces Lua's own output for the case; the
    /// divergence lives only on alm's default surface. The compat
    /// lane re-proves this every run.
    Closed,
    /// The compat surface shifts the writes onto Lua's keys but the
    /// divergence survives on zero-rendered absent reads. The compat
    /// lane re-proves the residual every run: the first wall between
    /// `--compat=lua5.4` and real Lua on this corpus.
    RidesOnZeroRender,
    /// The compat surface runs silent — the quarantine (I-41b, the
    /// lead's call). Here the zero-render wall does more than tint the
    /// output: an absent read renders its zero, that flips a branch,
    /// and the program returns before its first print. Nothing to pin
    /// until A1 (nil) decides what an absent read is; the lane
    /// re-proves the silence every run, so the law landing shows.
    Silent,
}

/// Cases real Lua runs clean but whose alm pins record the alm
/// dialect. Each entry carries its law and its observed `Compat`
/// verdict. The class re-verifies every run: both runtimes must still
/// run clean and still disagree with the pins, and the compat lane
/// must still sit where the entry says — a closed divergence is told
/// to retire, a moved compat verdict is told to flip, never silently
/// skipped. Each case carries `-- EXPECT_LUA54:` pins — the compat
/// lane's own output, seeded mechanically (I-41b) — save the entries
/// quarantined as [`Compat::Silent`]; a pinned case's compat lane
/// must print them line for line (H9: real Lua judges
/// `--compat=lua5.4`, never the default surface).
const LUA_DIVERGENCES: &[(&str, Law, Compat)] = &[
    (
        "24_pin_ctor_temp_lifetime.lua",
        Law::BaseZeroRow,
        Compat::Closed,
    ),
    // The quarantine (I-41b): the one entry with no `EXPECT_LUA54`
    // pins, by decision — the case file is untouched; the verdict
    // says why.
    (
        "25_pin_root_scope_exit.lua",
        Law::BaseZeroRow,
        Compat::Silent,
    ),
    (
        "26_pin_returned_outer_is_borrow.lua",
        Law::BaseZeroRow,
        Compat::Closed,
    ),
    (
        // The field-obj-arm-scan lease's retirement case: the ctor
        // under the Field read and the `and` arm's ctor both die
        // named (S1, Card 53). The arm's index literal rides the
        // base-0 row law; the compat lane prints lua5.4's `false`.
        "91_pin_field_obj_arm_scan.lua",
        Law::BaseZeroRow,
        Compat::Closed,
    ),
    ("ctor_basics.lua", Law::BaseZeroRow, Compat::Closed),
    ("ctor_explicit_keys.lua", Law::BaseZeroRow, Compat::Closed),
    (
        // The flip re-read this entry's law: the zero-render wall fell
        // (the compat lane now prints Lua's own bytes — Closed), and the
        // surviving default-surface divergence is TWO named laws: the
        // base-0 row collision (`pos[0], pos[1]`: the explicit key 0 and
        // the first positional slot land one slot apart) and the
        // in-span hole (`u[0]`: in-span, never-written, the amortized
        // ctor span answers PRESENT and loads the zeroed cell — the
        // compiler catalog's `in-span-hole`). BaseZeroRow carries the
        // entry; the hole's zero rides the case comment.
        "ctor_expr_keys.lua",
        Law::BaseZeroRow,
        Compat::Closed,
    ),
    (
        "ctor_int_float_mix_adopts_any.lua",
        Law::BaseZeroRow,
        Compat::Closed,
    ),
    (
        "ctor_int_str_mix_adopts_any.lua",
        Law::BaseZeroRow,
        Compat::Closed,
    ),
    ("exe_print_and_return.lua", Law::BaseZeroRow, Compat::Closed),
    (
        "fill_reserve_huge_bound_panic.lua",
        Law::BaseZeroRow,
        Compat::Closed,
    ),
    (
        "fill_reserve_offset_wrap_panic.lua",
        Law::BaseZeroRow,
        Compat::RidesOnZeroRender,
    ),
    (
        "fn_key_divergent_elem_face.lua",
        Law::BaseZeroRow,
        Compat::Closed,
    ),
    (
        "fn_key_divergent_key_lane.lua",
        Law::BaseZeroRow,
        Compat::Closed,
    ),
    (
        "for_limit_latched.lua",
        Law::ForLimitExclusive,
        Compat::Closed,
    ),
    ("move_rebind_adopt.lua", Law::BaseZeroRow, Compat::Closed),
    (
        "move_then_nil_release.lua",
        Law::BaseZeroRow,
        Compat::Closed,
    ),
    (
        "string_cell_into_dynamic.lua",
        Law::BaseZeroRow,
        Compat::Closed,
    ),
    (
        "string_elem_free_no_deepfree.lua",
        Law::BaseZeroRow,
        Compat::Closed,
    ),
    (
        "tuple_latch_swap_aliases.lua",
        Law::BaseZeroRow,
        Compat::Closed,
    ),
    (
        "tuple_mixed_targets.lua",
        Law::BaseZeroRow,
        Compat::RidesOnZeroRender,
    ),
    ("tuple_name_fib.lua", Law::ForLimitExclusive, Compat::Closed),
    (
        "tuple_name_swap_aliases.lua",
        Law::BaseZeroRow,
        Compat::Closed,
    ),
    (
        "tuple_rotate_three.lua",
        Law::BaseZeroRow,
        Compat::RidesOnZeroRender,
    ),
    ("tuple_table_rhs.lua", Law::BaseZeroRow, Compat::Closed),
];

/// Cases both runtimes run clean but disagree with each other — the
/// corpus's runtime splits, one entry per split with its law. The
/// class re-verifies every run via [`verify_split`]: both runtimes
/// must still run clean, must still disagree, and alm's default
/// surface must still side with lua5.4 and with the case's own pins.
/// A split is a law of the two runtimes, not an alm defect, so the
/// case's pins are re-authored to the lua5.4 side and the entry rides
/// here instead of an XFAIL marker.
const LUA_SPLITS: &[(&str, Law)] = &[("main_diff.lua", Law::IntRender)];

/// Cases real Lua cannot run at all, with the law that keeps them out
/// of the judge. Every entry re-verifies every run: the first runtime
/// that runs the case clean promotes it — to the judged set if it
/// passes, to `LUA_DIVERGENCES` if it diverges.
const LUA_OUTSIDE: &[(&str, Law)] = &[
    ("20_interop_alloc_floor.lua", Law::CensusIntrinsic),
    ("28_pin_retarg_named_borrow.lua", Law::CensusIntrinsic),
    ("29_pin_return_path_frees.lua", Law::CensusIntrinsic),
    ("30_pin_cond_arm_temps.lua", Law::CensusIntrinsic),
    ("31_pin_call_arg_fates.lua", Law::CensusIntrinsic),
    ("32_pin_return_row_keep_free.lua", Law::BaseZeroRow),
    ("38_pin_row_housing_origin_spare.lua", Law::CensusIntrinsic),
    ("39_pin_row_housing_claim.lua", Law::CensusIntrinsic),
    ("43_pin_monomorphic_rebind_matrix.lua", Law::CensusIntrinsic),
    ("any_mixed_ctor.lua", Law::ScalarLen),
    ("any_own_census.lua", Law::CensusIntrinsic),
    ("any_pool_exemption.lua", Law::ScalarLen),
    ("any_row_keep_not_cell.lua", Law::BaseZeroRow),
    ("bare_local_nil_release_loop.lua", Law::CensusIntrinsic),
    ("borrow_conflict_drop_rejected.lua", Law::BaseZeroRow),
    ("cell_move_deepfree_zero.lua", Law::CensusIntrinsic),
    (
        "closure_over_reserved_rows_outlives_scope.lua",
        Law::CensusIntrinsic,
    ),
    ("comment_shebang_lexing.lua", Law::HashComment),
    ("conditional_move_join.lua", Law::CensusIntrinsic),
    ("cross_arm_row_adoption.lua", Law::BaseZeroRow),
    ("ctor_expr_keys_tables.lua", Law::CensusIntrinsic),
    ("ctor_in_table_leak.lua", Law::CensusIntrinsic),
    ("ctor_lifecycle.lua", Law::CensusIntrinsic),
    ("ctor_nested.lua", Law::BaseZeroRow),
    ("ctor_nested_rows_adopt.lua", Law::BaseZeroRow),
    ("ctor_wildcard_adoption.lua", Law::BaseZeroRow),
    ("do_exit_alias_double_free_crash.lua", Law::CensusIntrinsic),
    ("do_exit_alias_join_double_free.lua", Law::CensusIntrinsic),
    ("do_exit_join_hazard_leak.lua", Law::CensusIntrinsic),
    ("do_exit_join_phi_free.lua", Law::CensusIntrinsic),
    ("do_exit_shadow_shared_dedup.lua", Law::CensusIntrinsic),
    ("escape_root_exit_free.lua", Law::CensusIntrinsic),
    ("explore_deep_free.lua", Law::CensusIntrinsic),
    ("explore_join_phi.lua", Law::CensusIntrinsic),
    ("explore_move_poison.lua", Law::CensusIntrinsic),
    ("fill_bound_cell_stability.lua", Law::BaseZeroRow),
    (
        "fill_entry_stale_across_enclosing_loop_declines.lua",
        Law::CensusIntrinsic,
    ),
    ("fill_key_shapes_group_reclaim.lua", Law::BaseZeroRow),
    ("fill_loop_carried_alias.lua", Law::FillCollapse),
    ("fill_loop_safety_gates.lua", Law::CensusIntrinsic),
    (
        "fill_param_guard_outer_shape_declines.lua",
        Law::CensusIntrinsic,
    ),
    (
        "fill_row_store_repeat_replace_reclaim.lua",
        Law::CensusIntrinsic,
    ),
    ("fn_sugar_dotns.lua", Law::DottedSugar),
    ("free_except_two_keeps.lua", Law::BaseZeroRow),
    (
        "guard_offset_cross_iteration_alias_frees.lua",
        Law::BaseZeroRow,
    ),
    ("if_arm_scope_free.lua", Law::CensusIntrinsic),
    // int_tables_gauntlet.lua retired from this catalog at Card 28
    // (D2-rulings.md): the split made its stride-2 fill's last
    // sum-loop read answer ABSENT and the arithmetic trap fires — the
    // same death, at the same iteration, for the same reason both Luas
    // die (nil * pa_i). The case is a panic-lane case now (the
    // classification order puts panic ahead of outside), so the judge
    // skips it entirely; the Luas-refuse fact is unchanged and stays
    // recorded in the case's own comment.
    ("len_row_read_border.lua", Law::ScalarLen),
    ("named_ctor_row_gates.lua", Law::BaseZeroRow),
    (
        "neg_key_store_refuses_and_reclaims.lua",
        Law::CensusIntrinsic,
    ),
    ("negative_reserve_sum_noop.lua", Law::CensusIntrinsic),
    ("nested_alias_row_decided.lua", Law::BaseZeroRow),
    ("nested_fill_ctor_row_reserve.lua", Law::BaseZeroRow),
    ("nested_inner_first_touch_sizing.lua", Law::BaseZeroRow),
    ("nested_rebind_adopt.lua", Law::BaseZeroRow),
    ("nested_rebind_nil_sever.lua", Law::BaseZeroRow),
    ("nil_free_lifecycle.lua", Law::CensusIntrinsic),
    ("nil_free_stale_redrop.lua", Law::CensusIntrinsic),
    ("null_host_inner_fill_base0.lua", Law::CensusIntrinsic),
    ("rebind_merge_union_double_free.lua", Law::CensusIntrinsic),
    ("row_alias_lifetime_gates.lua", Law::BaseZeroRow),
    ("row_alias_survivor_rejected.lua", Law::BaseZeroRow),
    ("row_borrow_same_scope.lua", Law::BaseZeroRow),
    (
        "row_displace_descendant_outlive_panic.lua",
        Law::BaseZeroRow,
    ),
    ("row_displace_fn_read_panic.lua", Law::BaseZeroRow),
    ("row_displace_keep.lua", Law::BaseZeroRow),
    ("row_displace_keep_arm.lua", Law::CensusIntrinsic),
    ("row_displace_keep_closure.lua", Law::BaseZeroRow),
    ("row_displace_keep_descendant.lua", Law::BaseZeroRow),
    ("row_displace_keep_descendant_held.lua", Law::BaseZeroRow),
    ("row_displace_keep_loop.lua", Law::BaseZeroRow),
    ("row_displace_keep_moved.lua", Law::BaseZeroRow),
    ("row_displace_keep_nested.lua", Law::BaseZeroRow),
    ("row_displace_keep_release.lua", Law::BaseZeroRow),
    ("row_displace_keep_tuple_name.lua", Law::BaseZeroRow),
    ("row_displace_param_panic.lua", Law::BaseZeroRow),
    ("runtime_far_store_between_fills.lua", Law::BaseZeroRow),
    ("runtime_far_store_fill_overlay.lua", Law::BaseZeroRow),
    (
        "runtime_park_dense_grow_replace_reclaim.lua",
        Law::BaseZeroRow,
    ),
    ("soundness_edge_gauntlet.lua", Law::BaseZeroRow),
    (
        "stored_ctor_deepfree_unconditional.lua",
        Law::CensusIntrinsic,
    ),
    ("sysalloc_binding.lua", Law::CensusIntrinsic),
    // table_basics.lua retired from this catalog at Card 28
    // (D2-rulings.md): the split made the fill's read-before-write at
    // i = 2 answer ABSENT and the arithmetic trap fires — the same
    // death, at the same iteration, for the same reason both Luas die
    // (nil * 2.0). The case is a panic-lane case now; the Luas-refuse
    // fact is unchanged and stays recorded in the case's own comment.
    ("tuple_ctor_prefix_order.lua", Law::BaseZeroRow),
    ("tuple_displace_keep.lua", Law::BaseZeroRow),
    ("tuple_dot_targets.lua", Law::BaseZeroRow),
    ("tuple_name_buffer_swap.lua", Law::BaseZeroRow),
    ("tuple_name_dup_target.lua", Law::CensusIntrinsic),
    ("tuple_name_obj_latch.lua", Law::CensusIntrinsic),
    ("tuple_name_row_swap.lua", Law::BaseZeroRow),
    ("tuple_nested_objs.lua", Law::BaseZeroRow),
    ("tuple_order_probe.lua", Law::BaseZeroRow),
    ("tuple_row_four.lua", Law::BaseZeroRow),
    ("tuple_swap_parallel.lua", Law::BaseZeroRow),
    ("while_body_cell_move_deepfree.lua", Law::CensusIntrinsic),
    ("while_body_move_out_rebind.lua", Law::CensusIntrinsic),
    ("while_body_scope_free.lua", Law::CensusIntrinsic),
    ("zero_trip_reserve_without_fill.lua", Law::CensusIntrinsic),
    ("zero_trip_row_housing_reserve.lua", Law::CensusIntrinsic),
];

// `JUDGE_DIVERGED` is the classes' one frozen law: the runtimes never
// split on a judged case — an uncatalogued split is the flag that
// divides the presets. The other classes are the snapshot
// `tests/census/judge_classes.txt` — names, grouped by class and
// sorted within it; a class move names the case twice, where a count
// said only "the census moved". The catalogs below stay the typed
// laws for the classes the judge does not arbitrate.
const JUDGE_DIVERGED: usize = 0;

#[derive(Default)]
struct Census {
    /// The judged classes' names, collected as the classification
    /// assigns them — the snapshot's groups; a count is the length.
    negative: Vec<String>,
    panic: Vec<String>,
    xfail: Vec<String>,
    args: Vec<String>,
    flagged: Vec<String>,
    side_effect: Vec<String>,
    pinless: Vec<String>,
    outside: usize,
    divergence: usize,
    splits: usize,
    judged_diverged: usize,
    pass: Vec<String>,
    /// Judged cases whose both Lua lanes returned — the counter
    /// against the judge skipping its own work: on a green run it
    /// equals the judged passes, because a judged pass ran its lanes.
    lanes_run: usize,
}

impl Census {
    /// The partition's size: every class total, summed. The judge's
    /// classes must partition the corpus it enumerated — a case that
    /// was skipped (a failure pushed without a class) or counted
    /// twice shows here, never in a class total.
    fn total(&self) -> usize {
        self.negative.len()
            + self.panic.len()
            + self.xfail.len()
            + self.args.len()
            + self.flagged.len()
            + self.side_effect.len()
            + self.pinless.len()
            + self.outside
            + self.divergence
            + self.splits
            + self.judged_diverged
            + self.pass.len()
    }
}

// ————————————————————————————————————————————————————————————————————————
// The pin grammar, mirrored from `conf.lua`'s `parse_pins`: optional
// leading whitespace, `--`, optional whitespace, a prefix, a colon,
// one optional space, the rest verbatim. A prefix is an ALLCAPS/
// underscore key opening on an uppercase letter — or a member of the
// EXPECT family, the one family that admits digits in its tail (the
// `54` of `EXPECT_LUA54` names a runtime). An XFAIL
// reason may run over several comment lines: the marker's text plus
// each immediately following comment line that carries no pin
// keyword, joined by one space — it ends at a blank line, a code
// line, or any pin line (`-- EXPECT…`, `-- FLAGS:`, `-- ARGS:`,
// `-- XFAIL:`). The census behavior stays exact: xfail ⇔ marker
// present; the joined reason rides along. `EXPECT_LUA54` is its own
// list — the compat surface's pins, never the default surface's — and
// a prefix outside the grammar is recorded in `unknown`: the tripwire
// `conf.lua`'s `pins.unknown` already has, mirrored (before it, a
// misspelled pin dropped here while the battery named it).
// ————————————————————————————————————————————————————————————————————————

#[derive(Default)]
struct Pins {
    expect: Vec<String>,
    /// The Lua-compat surface's pins (`-- EXPECT_LUA54:`): what
    /// `alm --compat=lua5.4` prints, one pin per stdout line, seeded
    /// mechanically on the `LUA_DIVERGENCES` cases. The battery never
    /// gates on them — this judge does ([`verify_divergence`]).
    expect_lua54: Vec<String>,
    build_fail: bool,
    panic: bool,
    xfail: bool,
    xfail_reason: Option<String>,
    args: bool,
    flags: Option<String>,
    /// Every pin prefix the grammar does not know, in file order.
    unknown: Vec<String>,
}

fn pin_line(line: &str) -> Option<(&str, &str)> {
    let s = line.trim_start().strip_prefix("--")?.trim_start();
    if !s.starts_with(|c: char| c.is_ascii_uppercase()) {
        return None;
    }
    let caps = |c: char| c.is_ascii_uppercase() || c == '_';
    let mut len = s.chars().take_while(|c| caps(*c)).count();
    // Only the EXPECT family admits digits, so the tripwire below sees
    // exactly the prefixes `conf.lua`'s two patterns see: a key like
    // `FLAGS2` is prose in both grammars, never an unknown pin.
    if s.starts_with("EXPECT") {
        len += s[len..]
            .chars()
            .take_while(|c| caps(*c) || c.is_ascii_digit())
            .count();
    }
    let (prefix, after) = s.split_at(len);
    let rest = after.strip_prefix(':')?;
    let rest = rest.strip_prefix(' ').unwrap_or(rest);
    Some((prefix, rest))
}

fn parse_pins(text: &str) -> Pins {
    let mut pins = Pins::default();
    let mut absorb = false;
    for raw in text.lines() {
        if let Some((prefix, rest)) = pin_line(raw) {
            absorb = false;
            match prefix {
                "EXPECT" => pins.expect.push(rest.to_string()),
                "EXPECT_LUA54" => pins.expect_lua54.push(rest.to_string()),
                "EXPECT_BUILD_FAIL" => pins.build_fail = true,
                "EXPECT_PANIC" => pins.panic = true,
                "FLAGS" => pins.flags = Some(rest.to_string()),
                "ARGS" => pins.args = true,
                "XFAIL" => {
                    pins.xfail = true;
                    if !rest.is_empty() {
                        pins.xfail_reason = Some(rest.to_string());
                        absorb = true;
                    }
                }
                other => pins.unknown.push(other.to_string()),
            }
            continue;
        }
        if !absorb {
            continue;
        }
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            absorb = false;
            continue;
        }
        let Some(body) = trimmed.strip_prefix("--") else {
            absorb = false;
            continue;
        };
        let body = body.trim();
        if body.is_empty() {
            continue;
        }
        match &mut pins.xfail_reason {
            Some(reason) => {
                reason.push(' ');
                reason.push_str(body);
            }
            None => pins.xfail_reason = Some(body.to_string()),
        }
    }
    pins
}

/// Words a case may not carry and still ride the Lua lanes: side
/// effects the judge cannot arbitrate. Spelling-based on purpose —
/// the frozen `SIDE_EFFECT` census keeps the filter honest.
const SIDE_EFFECT_WORDS: [&str; 7] = [
    "require",
    "ffi",
    "io.",
    "os.",
    "dofile",
    "loadstring",
    "collectgarbage",
];

// ————————————————————————————————————————————————————————————————————————
// The IO layer: one scratch cwd per child, the omni-watch discipline.
// ————————————————————————————————————————————————————————————————————————

static RUNS: AtomicU64 = AtomicU64::new(0);

/// The lanes' time caps. Lua lanes judge tiny programs; a case that
/// needs longer than [`LUA_LANE_CAP`] under real Lua is outside real
/// Lua's runtime law (`Law::FillCollapse`). The alm lane keeps the
/// battery's own 120s cap.
const LUA_LANE_CAP: Duration = Duration::from_secs(10);
const ALM_LANE_CAP: Duration = Duration::from_secs(120);

struct Run {
    /// The exit code, `None` when the cap killed the child.
    code: Option<i32>,
    stdout: String,
    stderr: String,
}

impl Run {
    fn refused_why(&self, interp: &str) -> String {
        let head = self
            .stderr
            .lines()
            .next()
            .unwrap_or("(no stderr)")
            .to_string();
        match self.code {
            Some(code) => format!("{interp} exited {code}: {head}"),
            None => format!("{interp} exceeded its lane cap: {head}"),
        }
    }

    fn clean(&self) -> bool {
        self.code == Some(0)
    }
}

/// One child process from its own scratch directory, removed once its
/// output has been read. Stdout and stderr are drained on threads
/// while the cap polls, so a chatty child cannot deadlock on a full
/// pipe, and the environment carries no watcher variables and no
/// inherited library path — the omni-watch discipline.
fn run_child(bin: &str, args: &[&str], cap: Duration) -> Run {
    let scratch = std::env::temp_dir().join(format!(
        "alm_lua_judge_{}_{}",
        std::process::id(),
        RUNS.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir_all(&scratch).expect("judge scratch dir");
    let mut child = Command::new(bin)
        .args(args)
        .current_dir(&scratch)
        .env_remove("LD_LIBRARY_PATH")
        .env_remove("ALM_OMNI")
        .env_remove("ALM_OMNI_STRICT")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("spawning {bin} failed: {e}"));
    let drain = |pipe: Option<Box<dyn Read + Send>>| {
        thread::spawn(move || {
            let mut buf = Vec::new();
            if let Some(mut pipe) = pipe {
                let _ = pipe.read_to_end(&mut buf);
            }
            buf
        })
    };
    let out_t = drain(child.stdout.take().map(|p| Box::new(p) as _));
    let err_t = drain(child.stderr.take().map(|p| Box::new(p) as _));
    let deadline = Instant::now() + cap;
    let code = loop {
        match child.try_wait().expect("polling judge child") {
            Some(status) => break status.code(),
            None => {
                if Instant::now() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                thread::sleep(Duration::from_millis(25));
            }
        }
    };
    let stdout = String::from_utf8_lossy(&out_t.join().unwrap_or_default()).into_owned();
    let stderr = String::from_utf8_lossy(&err_t.join().unwrap_or_default()).into_owned();
    let _ = fs::remove_dir_all(&scratch);
    Run {
        code,
        stdout,
        stderr,
    }
}

/// `conf.lua`'s `split_lines`, byte for byte: CRLF folded, one
/// trailing newline dropped, a bare trailing blank line kept as an
/// empty line — the shape the EXPECT pins were authored against.
fn split_lines(s: &str) -> Out {
    if s.is_empty() {
        return Out::new();
    }
    let folded = s.replace("\r\n", "\n").replace('\r', "\n");
    let stripped = folded.strip_suffix('\n').unwrap_or(&folded);
    stripped.split('\n').map(str::to_string).collect()
}

/// `conf.lua`'s `script_stdout`: the compiler's own success banners
/// leave the observable, the program's stdout stays.
fn script_stdout(raw: &Out) -> Out {
    raw.iter()
        .filter(|l| {
            !l.contains("Success! Shared library written")
                && !l.contains("Success! executable written")
        })
        .cloned()
        .collect()
}

/// One Lua lane's outcome: the observable on a clean run, the refusal
/// reason otherwise, and whether the lane's cap — not the program —
/// ended the run. The timed-out flag is load-bearing: `Law::
/// FillCollapse`'s contract is termination, not a diagnostic.
struct Lane {
    out: Option<Out>,
    why: String,
    timed_out: bool,
}

impl Lane {
    fn refused(&self) -> bool {
        self.out.is_none()
    }

    /// The lane's outcome, worded for the drift messages.
    fn state(&self) -> &'static str {
        if self.out.is_some() {
            "ran clean"
        } else if self.timed_out {
            "timed out"
        } else {
            "refused"
        }
    }
}

/// One Lua lane: the interpreter's stdout for a clean run, the refusal
/// reason otherwise.
fn lua_lane(interp: &str, case: &Path) -> Lane {
    let run = run_child(interp, &[case.to_string_lossy().as_ref()], LUA_LANE_CAP);
    match run.code {
        Some(0) => Lane {
            out: Some(split_lines(&run.stdout)),
            why: String::new(),
            timed_out: false,
        },
        _ => Lane {
            out: None,
            why: run.refused_why(interp),
            timed_out: run.code.is_none(),
        },
    }
}

/// An alm lane: the lib lane's compile-and-run under one surface
/// spelling, banner stripped — byte for byte what `run.lua`'s
/// `script_stdout` hands the pins. The judged set rides the default
/// surface; the compat lane rides `--compat=lua5.4`.
fn alm_lane(alm: &Path, case: &Path, surface: &[&str]) -> Result<Out, String> {
    let mut args: Vec<String> = surface.iter().map(|s| s.to_string()).collect();
    args.push("-o".to_string());
    args.push("libalm_out.so".to_string());
    args.push(case.to_string_lossy().into_owned());
    let refs: Vec<&str> = args.iter().map(String::as_str).collect();
    let run = run_child(alm.to_string_lossy().as_ref(), &refs, ALM_LANE_CAP);
    if run.clean() {
        Ok(script_stdout(&split_lines(&run.stdout)))
    } else {
        Err(run.refused_why("alm"))
    }
}

/// The runtime gates: the two arbiters must be the runtimes the laws
/// were frozen against. A major-line change is a new judge — the
/// census and the catalogs would need re-freezing against it, and the
/// refusal says so. Point releases ride.
fn gate_runtime(bin: &str, prefix: &str) {
    let run = run_child(bin, &["-v"], Duration::from_secs(10));
    let banner = format!("{}\n{}", run.stdout, run.stderr);
    let line = banner
        .lines()
        .find(|l| l.contains("Lua"))
        .unwrap_or("(no version banner)")
        .to_string();
    assert!(
        line.starts_with(prefix),
        "the judge's arbiter {bin} is not {prefix} — it reports: {line}\n\
         the dialect catalogs and the census are frozen against the \
         major line; re-freeze them before judging with a new runtime"
    );
}

// ————————————————————————————————————————————————————————————————————————
// The judge over the corpus of record.
// ————————————————————————————————————————————————————————————————————————

#[test]
fn judge_the_corpus() {
    gate_runtime("lua5.4", "Lua 5.4.");
    gate_runtime("luajit", "LuaJIT 2.1.");
    let alm = alm_bin();
    assert!(
        alm.is_file(),
        "alm's release binary is missing at {} — build it (or point ALM_BIN at it); \
         cargo test does not rebuild it",
        alm.display()
    );

    let dir = cases_dir();
    let mut names: Vec<String> = fs::read_dir(&dir)
        .expect("corpus dir")
        .map(|e| e.expect("corpus entry").path())
        .filter(|p| p.is_file() && p.extension().is_some_and(|e| e == "lua"))
        .map(|p| p.file_name().unwrap().to_string_lossy().into_owned())
        .collect();
    names.sort();

    let mut census = Census::default();
    let mut seen: Vec<String> = Vec::new();
    let mut failures: Vec<String> = Vec::new();

    for name in &names {
        seen.push(name.clone());
        let path = dir.join(name);
        let text =
            String::from_utf8_lossy(&fs::read(&path).expect("case is readable")).into_owned();
        let pins = parse_pins(&text);

        // The grammar's tripwire, class-independent as the battery's is:
        // a pin prefix the grammar does not know is a named failure,
        // never a silent drop (`conf.lua` reports it through
        // `pins.unknown`).
        if !pins.unknown.is_empty() {
            failures.push(format!(
                "[pin] {name} — pin prefix(es) outside the grammar: {} — \
                 fix the spelling; the battery reports the same",
                pins.unknown.join(", ")
            ));
        }

        // The classification order is part of the census: a case with
        // both FLAGS and side-effect words is flagged, not unsafe.
        if pins.build_fail {
            census.negative.push(name.clone());
        } else if pins.panic {
            census.panic.push(name.clone());
        } else if pins.xfail {
            census.xfail.push(name.clone());
        } else if pins.args {
            census.args.push(name.clone());
        } else if pins.flags.is_some_and(|f| !f.is_empty()) {
            census.flagged.push(name.clone());
        } else if SIDE_EFFECT_WORDS.iter().any(|w| text.contains(w)) {
            census.side_effect.push(name.clone());
        } else if pins.expect.is_empty() {
            census.pinless.push(name.clone());
        } else if let Some((entry, law)) = LUA_OUTSIDE.iter().find(|(n, _)| n == name) {
            census.outside += 1;
            verify_outside(entry, *law, &mut failures);
        } else if let Some((entry, law, compat)) = LUA_DIVERGENCES.iter().find(|(n, ..)| n == name)
        {
            census.divergence += 1;
            verify_divergence(
                entry,
                *law,
                *compat,
                &pins.expect,
                &pins.expect_lua54,
                &alm,
                &mut failures,
            );
        } else if let Some((entry, law)) = LUA_SPLITS.iter().find(|(n, _)| n == name) {
            census.splits += 1;
            verify_split(entry, *law, &pins.expect, &alm, &mut failures);
        } else {
            judge_case(&alm, &path, name, &mut census, &mut failures);
        }
    }

    // The catalogs name cases, not ghosts: every entry must sit on a
    // corpus case of the right class, and the classes must total the
    // frozen census.
    for (name, label) in [
        (
            LUA_DIVERGENCES.iter().map(|(n, ..)| *n).collect::<Vec<_>>(),
            "LUA_DIVERGENCES",
        ),
        (
            LUA_OUTSIDE.iter().map(|(n, _)| *n).collect::<Vec<_>>(),
            "LUA_OUTSIDE",
        ),
        (
            LUA_SPLITS.iter().map(|(n, _)| *n).collect::<Vec<_>>(),
            "LUA_SPLITS",
        ),
    ] {
        for name in name {
            assert!(
                seen.iter().any(|n| *n == name),
                "{label} entry {name} names no corpus case — retire the entry"
            );
        }
    }
    // The judge's own drift evidence outranks the census: a single
    // regression must name its case and its first differing line, not
    // hide behind a count that moved because of it.
    assert!(
        failures.is_empty(),
        "the Lua judge found {} drift event(s):\n{}",
        failures.len(),
        failures.join("\n")
    );
    // The eleven classes are a partition of the corpus the judge
    // enumerated: every case lands in exactly one class, so the
    // totals sum to the corpus. The judged-pass class has no frozen
    // constant of its own — it is this partition's residual.
    let counted = census.total();
    assert_eq!(
        counted,
        names.len(),
        "the classification is not a partition: {} cases unclassed or double-classed",
        names.len().abs_diff(counted)
    );
    // The counter against the judge skipping its own work: a judged
    // pass that ran no lane is not a pass.
    assert_eq!(
        census.lanes_run,
        census.pass.len(),
        "{} judged case(s) ran both Lua lanes but {} judged passes — a judged \
         pass that ran no lane is not a pass",
        census.lanes_run,
        census.pass.len()
    );
    // The judged classes are the snapshot: names, grouped by class and
    // sorted within it — a class move names the case twice, where a
    // count said only "the census moved".
    let mut snapshot = String::new();
    for (class, names) in [
        ("negative", &census.negative),
        ("panic", &census.panic),
        ("xfail", &census.xfail),
        ("args", &census.args),
        ("flagged", &census.flagged),
        ("side_effect", &census.side_effect),
        ("pinless", &census.pinless),
        ("judged_pass", &census.pass),
    ] {
        snapshot.push_str(class);
        snapshot.push('\n');
        let mut sorted: Vec<&str> = names.iter().map(String::as_str).collect();
        sorted.sort();
        for name in sorted {
            snapshot.push_str(name);
            snapshot.push('\n');
        }
    }
    common::check("judge_classes", &snapshot);
    assert_eq!(
        census.outside,
        LUA_OUTSIDE.len(),
        "the LUA_OUTSIDE census moved ({} ran vs {} catalogued)",
        census.outside,
        LUA_OUTSIDE.len()
    );
    assert_eq!(
        census.divergence,
        LUA_DIVERGENCES.len(),
        "the LUA_DIVERGENCES census moved ({} ran vs {} catalogued)",
        census.divergence,
        LUA_DIVERGENCES.len()
    );
    assert_eq!(
        census.splits,
        LUA_SPLITS.len(),
        "the LUA_SPLITS census moved ({} ran vs {} catalogued)",
        census.splits,
        LUA_SPLITS.len()
    );
    assert_eq!(
        census.judged_diverged, JUDGE_DIVERGED,
        "the Lua runtimes split on {} judged case(s) — \
         an uncatalogued runtime divergence is the flag that divides \
         Preset::Lua54 from Preset::Luajit; name it in presets.rs",
        census.judged_diverged
    );
}

/// An uncatalogued positive: the full three-lane judge. Every outcome
/// but a pass is a named failure — a divergence is classified, never
/// absorbed.
fn judge_case(
    alm: &Path,
    path: &Path,
    name: &str,
    census: &mut Census,
    failures: &mut Vec<String>,
) {
    let a = lua_lane("lua5.4", path);
    let b = lua_lane("luajit", path);
    // The counter against the judge skipping its own work: bumped only
    // now, after both Lua lanes returned.
    census.lanes_run += 1;
    if a.refused() || b.refused() {
        let why = if a.refused() { &a.why } else { &b.why };
        failures.push(format!(
            "[outside] {name} — real Lua cannot run this flagless positive: \
             {why} — classify it into LUA_OUTSIDE with its law"
        ));
        return;
    }
    let lua54 = a.out.unwrap();
    let luajit = b.out.unwrap();
    if lua54 != luajit {
        census.judged_diverged += 1;
        failures.push(format!(
            "[diverged] {name} — lua5.4 and luajit disagree: {} — \
             the Lua compat presets can no longer be one surface",
            first_diff(&lua54, &luajit).unwrap_or_else(|| "?(same length)".to_string())
        ));
        return;
    }
    // The corpus battery owns alm's compile health; a refusal here
    // means the judged case stopped compiling or running under alm's
    // own surface — say so with the lane's own evidence.
    let alm_out = match alm_lane(alm, path, &[]) {
        Ok(out) => out,
        Err(why) => {
            failures.push(format!("[alm] {name} — the alm lane refused: {why}"));
            return;
        }
    };
    match judge(&lua54, &luajit, &alm_out) {
        Verdict::Pass => census.pass.push(name.to_string()),
        Verdict::JudgeDiverged { .. } => unreachable!("the split was counted above"),
        Verdict::Mismatch { lua, alm: got } => failures.push(format!(
            "[mismatch] {name} — alm diverges from agreed Lua: {} — \
             classify it into LUA_DIVERGENCES with its law, or it is a defect",
            first_diff(&lua, &got).unwrap_or_else(|| "?(same length)".to_string())
        )),
    }
}

/// A catalogued outside case, verified against its law's refusal
/// signature — the `Law` enum as enforced contract, not documentation:
///
/// * the both-refused laws (base-0 rows, census intrinsics, scalar
///   len, `#` comments, dotted sugar) must have **both** runtimes
///   refuse — the case is outside real Lua entirely;
/// * `Law::FillCollapse` must hit the 5.4 lane's cap — its law is
///   termination, so a fast diagnostic is a moved signature, not a
///   pass.
///
/// A case both runtimes run clean has left the class — promote it,
/// never skip it.
fn verify_outside(name: &str, law: Law, failures: &mut Vec<String>) {
    let path = cases_dir().join(name);
    let a = lua_lane("lua5.4", &path);
    let b = lua_lane("luajit", &path);
    if a.out.is_some() && b.out.is_some() {
        failures.push(format!(
            "[outside] {name} — real Lua runs it clean now (law: {}) — \
             retire the LUA_OUTSIDE entry and let the judge arbitrate it",
            law.reason()
        ));
        return;
    }
    let holds = match law {
        Law::FillCollapse => a.timed_out && b.refused() && !b.timed_out,
        _ => a.refused() && b.refused(),
    };
    if !holds {
        failures.push(format!(
            "[outside] {name} — the {:?} refusal signature moved: \
             lua5.4 {}, luajit {} — re-classify the entry or fix the case",
            law,
            a.state(),
            b.state()
        ));
    }
}

/// A catalogued divergence: both runtimes must still run clean, still
/// agree with each other, and still disagree with the alm pins the
/// case carries — and the compat lane must still sit where the entry's
/// `Compat` verdict says. A closed divergence is told to retire; a
/// runtime split is told to split the presets; a moved compat verdict
/// is told to flip the entry.
///
/// A case seeded with `-- EXPECT_LUA54:` pins (I-41b, H9) is held to
/// them on top: the compat lane must print them line for line, and a
/// `Closed` entry's pins are lua5.4's own bytes. The verdicts freeze
/// the lane's *position* relative to Lua; the pins freeze its bytes.
/// The quarantine is a closed set: every entry carries its pins or is
/// [`Compat::Silent`] — an entry that is neither is named, never
/// skipped — and a silent entry's lane must still print nothing.
fn verify_divergence(
    name: &str,
    law: Law,
    compat: Compat,
    expect: &[String],
    expect_lua54: &[String],
    alm: &Path,
    failures: &mut Vec<String>,
) {
    if expect_lua54.is_empty() != (compat == Compat::Silent) {
        failures.push(if compat == Compat::Silent {
            format!(
                "[compat-pin] {name} — quarantined (Compat::Silent) yet carrying EXPECT_LUA54 \
                 pins — retire the verdict"
            )
        } else {
            format!(
                "[compat-pin] {name} — a catalogued divergence carries no EXPECT_LUA54 pins — \
                 seed them from the compat lane, or quarantine the entry as Compat::Silent"
            )
        });
    }
    let path = cases_dir().join(name);
    let a = lua_lane("lua5.4", &path);
    let b = lua_lane("luajit", &path);
    match (&a.out, &b.out) {
        (Some(lua54), Some(luajit)) => {
            if lua54 != luajit {
                failures.push(format!(
                    "[diverged] {name} — the runtimes split on a catalogued divergence: {} — \
                     the Lua compat presets can no longer be one surface",
                    first_diff(lua54, luajit).unwrap_or_else(|| "?(same length)".to_string())
                ));
            } else if lua54 == expect {
                failures.push(format!(
                    "[closed] {name} — Lua's output now matches the alm pins (law was: {}) — \
                     retire the LUA_DIVERGENCES entry; the case passes the judge now",
                    law.reason()
                ));
            }
            // The compat lane: alm under `--compat=lua5.4` against the
            // same Lua output — the live check of the preset surface
            // the entry's Compat verdict froze.
            match alm_lane(alm, &path, &["--compat=lua5.4"]) {
                Ok(out) => {
                    match compat {
                        Compat::Closed if out != *lua54 => failures.push(format!(
                            "[compat] {name} — --compat=lua5.4 no longer closes this divergence: \
                             {} — the preset surface moved",
                            first_diff(lua54, &out).unwrap_or_else(|| "?(same length)".to_string())
                        )),
                        Compat::RidesOnZeroRender if out == *lua54 => failures.push(format!(
                            "[compat] {name} — --compat=lua5.4 now closes it — the zero-render \
                             wall fell: flip the entry's Compat and re-read the default-surface \
                             divergence"
                        )),
                        Compat::Silent if !out.is_empty() => failures.push(format!(
                            "[compat] {name} — --compat=lua5.4 no longer runs silent: {} — \
                             the quarantine's premise moved: seed its pins and retire the verdict",
                            first_diff(&[], &out).unwrap_or_else(|| "?(same length)".to_string())
                        )),
                        _ => {}
                    }
                    // Real Lua judges `--compat=lua5.4`, never the
                    // default surface: a seeded case's compat lane
                    // prints its pins, line for line.
                    if !expect_lua54.is_empty() && out != expect_lua54 {
                        failures.push(format!(
                            "[compat-pin] {name} — --compat=lua5.4 no longer prints the case's \
                             EXPECT_LUA54 pins: {} — the preset surface moved; re-seed only if \
                             the move is the point",
                            first_diff(expect_lua54, &out)
                                .unwrap_or_else(|| "?(same length)".to_string())
                        ));
                    }
                }
                Err(why) => failures.push(format!(
                    "[compat] {name} — the compat lane refused: {why} — \
                     the compat surface must at least run its own dialect's cases"
                )),
            }
            // The Lua side of the same pins: a Closed entry's compat
            // surface prints Lua's output, so lua5.4 prints its pins
            // too; a RidesOnZeroRender entry's pins are the residual,
            // which lua5.4 by definition does not print.
            if !expect_lua54.is_empty() && compat == Compat::Closed && lua54 != expect_lua54 {
                failures.push(format!(
                    "[lua54-pin] {name} — lua5.4 does not print the EXPECT_LUA54 pins of a Closed \
                     entry: {} — they are lua5.4's own bytes; re-seed them, or the entry is no \
                     longer Closed",
                    first_diff(expect_lua54, lua54).unwrap_or_else(|| "?(same length)".to_string())
                ));
            }
        }
        _ => {
            let why = if a.refused() { &a.why } else { &b.why };
            failures.push(format!(
                "[outside] {name} — a catalogued divergence is now refused by real Lua: \
                 {why} — move it to LUA_OUTSIDE"
            ));
        }
    }
}

/// A catalogued runtime split: both runtimes must still run the case
/// clean, must still disagree with each other, and alm's default
/// surface must still side with lua5.4 and with the case's own pins —
/// the pins were re-authored to the lua5.4 side when the split was
/// catalogued, so a moved pin here is a moved pin, not a moved law.
/// Four named failures, never a silent skip: a refusal, a closed
/// split, an alm lane that left lua5.4's side, and pins that left alm.
fn verify_split(name: &str, law: Law, expect: &[String], alm: &Path, failures: &mut Vec<String>) {
    let path = cases_dir().join(name);
    let a = lua_lane("lua5.4", &path);
    let b = lua_lane("luajit", &path);
    let (lua54, luajit) = match (&a.out, &b.out) {
        (Some(lua54), Some(luajit)) => (lua54, luajit),
        _ => {
            let why = if a.refused() { &a.why } else { &b.why };
            failures.push(format!(
                "[outside] {name} — a catalogued split is now refused by real Lua: \
                 {why} — move it to LUA_OUTSIDE or re-classify the entry"
            ));
            return;
        }
    };
    if lua54 == luajit {
        failures.push(format!(
            "[closed] {name} — the runtimes now agree (law was: {}) — \
             retire the LUA_SPLITS entry; the case passes the judge now",
            law.reason()
        ));
        return;
    }
    // The split's law: alm's default surface sides with lua5.4. The
    // lane must still run, and what it prints must be lua5.4's bytes.
    let alm_out = match alm_lane(alm, &path, &[]) {
        Ok(out) if out == *lua54 => out,
        Ok(out) => {
            failures.push(format!(
                "[split] {name} — alm's default surface no longer equals lua5.4: {} — \
                 the IntRender law moved; re-read which runtime alm follows",
                first_diff(lua54, &out).unwrap_or_else(|| "?(same length)".to_string())
            ));
            return;
        }
        Err(why) => {
            failures.push(format!(
                "[split] {name} — alm's default surface no longer equals lua5.4: \
                 the alm lane refused: {why} — the IntRender law moved"
            ));
            return;
        }
    };
    if alm_out != expect {
        failures.push(format!(
            "[mismatch] {name} — alm still equals lua5.4 but the case's pins moved: {} — \
             re-author the EXPECT pin to lua5.4's side",
            first_diff(expect, &alm_out).unwrap_or_else(|| "?(same length)".to_string())
        ));
    }
}

/// The frozen tables' own invariants: sorted, unique, disjoint — a
/// catalog is a record, and a record with duplicates or disorder is
/// not one.
#[test]
fn catalogs_are_sorted_unique_and_disjoint() {
    fn sorted_unique(names: &[&str], label: &str) {
        assert!(
            names.windows(2).all(|w| w[0] < w[1]),
            "{label} is not sorted by case name"
        );
        for name in names {
            assert!(
                names.iter().filter(|n| *n == name).count() == 1,
                "{label} carries {name} twice"
            );
        }
    }
    let divergences: Vec<&str> = LUA_DIVERGENCES.iter().map(|(n, ..)| *n).collect();
    let outside: Vec<&str> = LUA_OUTSIDE.iter().map(|(n, _)| *n).collect();
    let splits: Vec<&str> = LUA_SPLITS.iter().map(|(n, _)| *n).collect();
    sorted_unique(&divergences, "LUA_DIVERGENCES");
    sorted_unique(&outside, "LUA_OUTSIDE");
    sorted_unique(&splits, "LUA_SPLITS");
    for divergence in &divergences {
        assert!(
            !outside.contains(divergence) && !splits.contains(divergence),
            "{divergence} sits in two catalogs"
        );
    }
    for split in &splits {
        assert!(!outside.contains(split), "{split} sits in two catalogs");
    }
}
