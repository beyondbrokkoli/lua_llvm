//! The in-process pin drivers: front-only and front+shape over inline
//! source on the big-stack thread, the shape-dump section reader, and
//! the exit-family census struct and counter.

use alm::analysis::build_context;
use alm::ast::{NodeId, Stmt};
use alm::pipeline::front;
use alm::shape::ShapeFacts;
use alm::source::SourceFile;
use alm::surface::Surface;

/// Parse helper for the in-process pins: a diagnostic-free parse or
/// the test dies.
pub fn parse_parts(source: &str) -> Vec<alm::ast::Stmt> {
    let src = SourceFile::new("pin.lua", source);
    let out = front(&src, &Surface::default());
    assert!(
        out.diagnostics.is_empty(),
        "pin source must parse clean: {:?}",
        out.diagnostics
    );
    out.ast
}

/// One program's exit-family counts. The fields follow the registry's
/// slot order; `count_exit_families` mints them from the facts.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ExitCounts {
    pub do_exit: u32,
    pub stmt_temp: u32,
    pub root_exit: u32,
    pub ret_path: u32,
    pub cond_temp: u32,
    pub arm_temp: u32,
    pub ret_keep: u32,
    pub arm_split: u32,
    /// No fact records a scalar skip — the field exists for the
    /// census's sake alone.
    pub scalar_skip: u32,
}

impl ExitCounts {
    /// Two programs' counts summed — the corpus totals.
    pub fn add(self, other: ExitCounts) -> ExitCounts {
        ExitCounts {
            do_exit: self.do_exit + other.do_exit,
            stmt_temp: self.stmt_temp + other.stmt_temp,
            root_exit: self.root_exit + other.root_exit,
            ret_path: self.ret_path + other.ret_path,
            cond_temp: self.cond_temp + other.cond_temp,
            arm_temp: self.arm_temp + other.arm_temp,
            ret_keep: self.ret_keep + other.ret_keep,
            arm_split: self.arm_split + other.arm_split,
            scalar_skip: self.scalar_skip + other.scalar_skip,
        }
    }
}

/// The exit-family counts over the facts, in census units — one key
/// per poke for the temp maps and the keep-temps. `DO_EXIT_FREE_SITE`
/// counts once per free of every scope-death plan, the root drain's
/// included; `RET_PATH_FREE_SITE` once per free of the two plain edge
/// lists, and `RET_KEEP_FREE_SITE` once per keep-free and once per
/// keep-temp key; and `JOIN_ARM_SPLIT` once per arm-split entry across
/// its four maps.
pub fn count_exit_families(facts: &ShapeFacts) -> ExitCounts {
    ExitCounts {
        do_exit: (facts.root_exit_frees.len()
            + facts.do_exit_frees.values().map(Vec::len).sum::<usize>()) as u32,
        stmt_temp: facts.stmt_temp_frees.len() as u32,
        root_exit: facts.root_exit_frees.len() as u32,
        // O5: the merged edge map — the plain lane rows count as
        // ret_path, the keep-lane rows as ret_keep (the derived rows'
        // lists arbitrated into one; the lane rides the row now).
        ret_path: facts
            .exit_edge_frees
            .values()
            .flat_map(|v| v.iter())
            .filter(|f| !f.keep_lane)
            .count() as u32,
        cond_temp: facts.cond_temp_frees.len() as u32,
        arm_temp: facts.arm_temp_frees.len() as u32,
        ret_keep: (facts
            .exit_edge_frees
            .values()
            .flat_map(|v| v.iter())
            .filter(|f| f.keep_lane)
            .count()) as u32,
        arm_split: (facts
            .arm_do_exit_frees
            .values()
            .chain(facts.arm_free_sites.values())
            .map(Vec::len)
            .sum::<usize>()
            + facts.arm_root_exit_frees.len()) as u32,
        scalar_skip: 0,
    }
}

/// The entry lines of one section of the rendered shape dump — the
/// indented children under its `name:` header, in dump order; empty
/// when the section is absent (a section prints only when it has an
/// entry). Facts are addressed through lines, never raw ids:
/// `NodeId`s are minted per parse, so two analyses of one source
/// compare under the dump.
pub fn section<'a>(dump: &'a str, name: &str) -> Vec<&'a str> {
    let header = format!("{name}:");
    dump.lines()
        .skip_while(|line| *line != header.as_str())
        .skip(1)
        .take_while(|line| line.starts_with(' '))
        .collect()
}

/// The pins' driver: `front` → `build_context` → `shape::analyze`
/// at base 0 with no splice, the walk-pins lever on. The program must
/// come out diagnostic-free or the pin dies; the run takes the sweep's
/// big-stack thread.
pub fn facts_of(source: &str) -> (Vec<Stmt>, ShapeFacts) {
    let source = source.to_string();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || {
            let surface = Surface::default();
            let src = SourceFile::new("pin.lua", source);
            let out = front(&src, &surface);
            assert!(
                out.diagnostics.is_empty(),
                "pin source must parse clean: {:?}",
                out.diagnostics
            );
            let ctx = build_context(&out.ast);
            let facts = alm::shape::analyze(&ctx, true, &surface);
            assert!(
                facts.diagnostics.is_empty(),
                "pin source must analyze clean: {:?}",
                facts.diagnostics
            );
            (out.ast, facts)
        })
        .expect("spawn pin thread")
        .join()
        .expect("pin thread panicked")
}

/// `facts_of` with the ownership builder's transport: `analyze_with_own`
/// runs the same walk and adds the converged `OwnFacts` (O3b's keep
/// derivation reads them, so the keep pins name the verdicts, not the
/// retired legacy `ShapeFacts` family).
pub fn own_facts_of(source: &str) -> (Vec<Stmt>, ShapeFacts, alm::shape::own_facts::OwnFacts) {
    let source = source.to_string();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || {
            let surface = Surface::default();
            let src = SourceFile::new("pin.lua", source);
            let out = front(&src, &surface);
            assert!(
                out.diagnostics.is_empty(),
                "pin source must parse clean: {:?}",
                out.diagnostics
            );
            let ctx = build_context(&out.ast);
            let (facts, own) = alm::shape::analyze_with_own(&ctx, true, &surface);
            assert!(
                facts.diagnostics.is_empty(),
                "pin source must analyze clean: {:?}",
                facts.diagnostics
            );
            (out.ast, facts, own)
        })
        .expect("spawn pin thread")
        .join()
        .expect("pin thread panicked")
}

/// The refused program's driver: `facts_of`'s
/// run, keeping the diagnostics instead of refusing them. The exit
/// planners run on whatever the walk got through — a scope-exit claim
/// that refuses a later read is minted before it refuses, and
/// `analyze_stage` would drop both the facts and this path.
pub fn facts_with_diagnostics(source: &str) -> (Vec<Stmt>, ShapeFacts) {
    let source = source.to_string();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || {
            let surface = Surface::default();
            let src = SourceFile::new("pin.lua", source);
            let out = front(&src, &surface);
            assert!(
                out.diagnostics.is_empty(),
                "pin source must parse clean: {:?}",
                out.diagnostics
            );
            let ctx = build_context(&out.ast);
            let facts = alm::shape::analyze(&ctx, true, &surface);
            (out.ast, facts)
        })
        .expect("spawn pin thread")
        .join()
        .expect("pin thread panicked")
}

/// The site a ctor was minted, for the pins that destructure a
/// statement to its ctor nodes by hand.
pub fn site_of(facts: &ShapeFacts, ctor: NodeId) -> usize {
    *facts
        .sites
        .get(&ctor)
        .unwrap_or_else(|| panic!("no site was minted for ctor {ctor:?}"))
}
