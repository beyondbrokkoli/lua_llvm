use crate::analysis;
use crate::ast::{Mint, Stmt};
use crate::diag::Diagnostic;
use crate::ir;
use crate::lexer;
use crate::parser::Parser;
use crate::require;
use crate::shape;
use crate::source::SourceFile;
use crate::surface::Surface;
use std::path::Path;

pub struct FrontOutput {
    pub ast: Vec<Stmt>,
    pub diagnostics: Vec<Diagnostic>,
}

impl FrontOutput {
    pub fn is_ok(&self) -> bool {
        self.diagnostics.is_empty()
    }
}

#[derive(Debug)]
pub enum Stage {
    Panicked,
    Front,
    Modules,
    Ffi,
    Analyze,
    Lower,
    Backend,
}

impl Stage {
    pub fn name(&self) -> &'static str {
        match self {
            Stage::Panicked => "panicked",
            Stage::Front => "front (lexer/parser)",
            Stage::Modules => "require splice (module amalgamation)",
            Stage::Ffi => "ffi gate (ffi.load is --exe-only)",
            Stage::Analyze => "shape analyzer + checker (one walk)",
            Stage::Lower => "lowerer",
            Stage::Backend => "backend",
        }
    }
}

const FFI_LOAD_EXE_ONLY: &str = "alm compiler error: ffi.load is --exe-only — a shared object \
                                 may not load shared objects (the callee seam: a .so exposes \
                                 alm_arg_kind/alm_exec, it never loads)";

pub fn front(src: &SourceFile, surface: &Surface) -> FrontOutput {
    front_with_mint(src, surface, &mut Mint::new())
}

/// The bridge-facing `front` keeps its signature; a `front()`-only
/// caller compiles one chunk, so the counter starts at 0 and the
/// numbers are identical to the pre-Mint eras. `analyze_stage` owns
/// its Mint so the same counter flows into the require splice.
fn front_with_mint(src: &SourceFile, surface: &Surface, mint: &mut Mint) -> FrontOutput {
    let out = lexer::lex(src);
    let mut diagnostics = Vec::new();
    if let Some(err) = &out.error {
        diagnostics.push(Diagnostic::syntax(err.text.clone()).with_site(Some(err.line)));
    }
    let tokens = out
        .tokens
        .into_iter()
        .map(|(t, span)| (t, span.start))
        .collect();
    let mut parser = Parser::new(tokens, src, surface, mint);
    let ast = parser.parse_program();
    diagnostics.extend(parser.diagnostics);
    FrontOutput { ast, diagnostics }
}

pub struct Analyzed {
    pub ast: Vec<Stmt>,
    pub facts: shape::ShapeFacts,
    pub own_facts: shape::own_facts::OwnFacts,
}

pub fn analyze_stage(
    src: &SourceFile,
    surface: &Surface,
    module_root: Option<&Path>,
    walk_pins: bool,
    standalone: bool,
) -> Result<Analyzed, (Stage, Vec<Diagnostic>)> {
    let plan = crate::surface::CompilePlan::of_surface(surface);
    analyze_stage_with_plan(src, surface, module_root, walk_pins, standalone, &plan)
}

/// Card F6a Stage 2: the plan-bearing analyze — `CompilePlan.overrides`
/// reaches the marking pass.
pub fn analyze_stage_with_plan(
    src: &SourceFile,
    surface: &Surface,
    module_root: Option<&Path>,
    walk_pins: bool,
    standalone: bool,
    plan: &crate::surface::CompilePlan,
) -> Result<Analyzed, (Stage, Vec<Diagnostic>)> {
    crate::alm_dbgln!("[surface] {surface:?}");
    let mut mint = Mint::new();
    let front = front_with_mint(src, surface, &mut mint);
    if !front.is_ok() {
        return Err((Stage::Front, front.diagnostics));
    }
    let ast = require::expand(front.ast, surface, module_root, &mut mint)
        .map_err(|d| (Stage::Modules, d))?;
    let ctx = analysis::build_context_with_origins(&ast, mint.into_origins());
    let (facts, own_facts) = shape::analyze_with_own_plan(&ctx, walk_pins, surface, plan);
    if !facts.diagnostics.is_empty() {
        return Err((Stage::Analyze, facts.diagnostics));
    }
    if !standalone
        && facts
            .ffi_verbs
            .values()
            .any(|verb| matches!(verb, crate::shape::FfiVerb::Load))
    {
        return Err((Stage::Ffi, vec![Diagnostic::bare(FFI_LOAD_EXE_ONLY)]));
    }
    Ok(Analyzed {
        ast,
        facts,
        own_facts,
    })
}

pub fn lower_stage(
    analyzed: &Analyzed,
    surface: &Surface,
    source_file: &Path,
    standalone: bool,
) -> Result<ir::IrProgram, (Stage, Vec<Diagnostic>)> {
    let mut ir_lowerer =
        crate::lowerer::IrLowerer::new(&analyzed.facts, &analyzed.own_facts, surface);
    let mut ir_program = ir_lowerer.lower_program(&analyzed.ast);
    if !ir_lowerer.diagnostics.is_empty() {
        return Err((Stage::Lower, ir_lowerer.diagnostics));
    }

    ir_program.source_file = source_file.to_path_buf();
    if standalone {
        ir_program.entry = ir::EntryKind::Exe {
            args: references_arg(&analyzed.ast),
        };
    }

    Ok(ir_program)
}

pub fn compile_to_llvm(
    src: &SourceFile,
    surface: &Surface,
    module_root: Option<&Path>,
    source_file: &Path,
    standalone: bool,
) -> Result<String, Vec<Diagnostic>> {
    let source_file =
        std::fs::canonicalize(source_file).unwrap_or_else(|_| source_file.to_path_buf());
    let analyzed =
        analyze_stage(src, surface, module_root, true, standalone).map_err(|(_, diags)| diags)?;
    let program =
        lower_stage(&analyzed, surface, &source_file, standalone).map_err(|(_, diags)| diags)?;
    backend_stage(&program).map_err(|(_, diags)| diags)
}

pub fn backend_stage(program: &ir::IrProgram) -> Result<String, (Stage, Vec<Diagnostic>)> {
    crate::backend::generate_llvm_ir(program).map_err(|d| (Stage::Backend, d))
}

fn references_arg(stmts: &[Stmt]) -> bool {
    use crate::ast::NodeId;
    use crate::visit::{Visitor, walk_stmts};
    use std::convert::Infallible;

    struct ArgRef(bool);
    impl Visitor for ArgRef {
        type Break = Infallible;
        fn visit_identifier(&mut self, name: &str, _id: NodeId) -> Result<(), Self::Break> {
            self.0 |= name == "arg";
            Ok(())
        }
    }
    let mut v = ArgRef(false);
    let _ = walk_stmts(&mut v, stmts);
    v.0
}
