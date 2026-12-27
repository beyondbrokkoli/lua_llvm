use crate::surface::{Flag, FloatRender, Surface};
use std::path::PathBuf;

pub const HELP: &str = "\
Usage: alm [--compat=alm|lua5.4|luajit] [--len=reserve|run] [--index-base=0|1] [--for-limit=exclusive|inclusive] [--div=const|runtime] [--floor-div=allow|refuse] [--nil=minimal] [--dynamic=any|minimal] [--module-root=DIR] [--compile=auto|inline|compiled] [--exe|--lib] [-o <path>] [mode] <file.lua> [args...]

Modes:
  (none)          check the whole compile: the front end, the require
                  splice, the shape walk + checker, the ffi gate, the
                  lowerer and the backend. Nothing is written. Failures
                  render the diagnostics on stderr, exit 1; a clean
                  compile exits 0 silently.
  --dump-tokens   lex only; one token per line as `<kind> <start>..<end>`
                  (byte spans).
  --dump-ast      parse and print the post-desugar AST, one node per
                  line: statement `@line` attribution, constructor
                  slots with positional/explicit provenance, and the
                  desugar latches (`for$limit`, tuple temps).
  --dump-shape    walk and print the shape facts: one site per line with
                  its element type and layout verdict, plus the
                  ownership, ghost, fn-face, and checker fact families.
  --dump-own      run the ownership builder (Card O1) and print its
                  typed verdicts: per instance, the capture
                  classifications, the summary's param and upvalue
                  effects, the exit states and points-to — every key
                  source-anchored (@line, bind(name, depth, gen),
                  ctor@line), never a raw id.
  --dump-ir       lower and print the IR program: one instruction per
                  line as `<family> <operands>`, registers raw as `%vN`
                  and blocks as `bN`. The dump prints what an
                  instruction does — never the Rust variant that
                  carried it — and no source line or node id rides a
                  dump line.
  --dump-llvm     lower and emit the LLVM IR: the module the backend
                  writes — declares, `@alm_exec`, the metadata — to
                  stdout, byte for byte the text a build would link.

Flags must come before the source file; they resolve once into the
surface and are read at named seams only. --module-root anchors the
module tree for dotted requires (require(\"a.b\") resolves to
DIR/a/b.lua) — pipeline configuration, not a surface law. --exe links
a standalone executable and --lib a shared library (the default; the
linking arrives with `-o`, the build trigger — the ffi gate reads the
mode now: ffi.load is --exe-only). A dump prints to stdout and writes
nothing.

--compile sets the compilation mode (pipeline configuration, like
--module-root — not a surface law). --compile=auto (the default) keeps
every sealed monomorphic non-recursive call inline-expanded
byte-for-byte; --compile=inline keeps the existing recursion walls;
--compile=compiled forces compiled emission for user functions (the
Card F6a lever — its gate opens with Stage 2; until then the analyze
stage refuses non-auto modes rather than silently ignoring them).

--nil sets the absent-read law. --nil=minimal (the default) types a
read the shape walk proved absent (every site it can name proves the
key never written and the table never escaped) as the nil value: it
prints nil like the Luas, its scalar comparisons fold onto constants
(a side-effecting operand still evaluates, in source order), and
arithmetic, ordering, and widening stores on it refuse at compile
time. --nil=zero is retired (Card 62): the zero-total surface is
deprecated, not maintained — the value parses only to name its
refusal; absent reads render nil on every surface.
A read the walk cannot prove absent lowers the runtime presence
call: under --nil=minimal an absent answer renders the nil value
(nil, exactly the Luas — table-has, then the typed load or
ALM_ANY_NIL). The static proof needs a
pure base: a name read like t[2], or a dot read of a valued record —
both fold and refuse like any proven-absent read; an inline
constructor base rides the runtime presence call, and an ffi.new
mint never proves absence (its memory is zero-filled, never absent).
The compat presets imply --nil=minimal.

--dynamic sets the adopt-flip law. --dynamic=any (the default) lets a
table's cells widen to the dynamic Any value when a store or a
constructor mixes scalar kinds or adopts an Any value.
--dynamic=minimal refuses every such implicit widening at compile
time, naming the line and the kinds that met ('mixes Integer and
Float — pass --dynamic=any'); a cell that adopts an Any value without
a scalar mix refuses as 'adopts a dynamic Any value — pass
--dynamic=any'. A site that later escalates to a Conflict reports the
Conflict, not the dynamic tax. The boundary 'arg' table's element is
single-typed: the first consuming read fixes it (an arg no read
consumes concretely stays Any). The compat presets imply
--dynamic=any; an explicit --dynamic=minimal beside one refuses.

--debug and --verbose are build-stage flags, read by the -o link step
only: --debug links at -O0 with frame pointers kept and inlining off
(the surface laws and the runtime are untouched), --verbose lets the
linker's own output through to the terminal. A check or a dump parses
and ignores them.";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DumpKind {
    Tokens,
    Ast,
    Shape,
    Own,
    Ir,
    Llvm,
}

impl DumpKind {
    pub const ALL: [DumpKind; 6] = [
        DumpKind::Tokens,
        DumpKind::Ast,
        DumpKind::Shape,
        DumpKind::Own,
        DumpKind::Ir,
        DumpKind::Llvm,
    ];

    pub fn flag(self) -> &'static str {
        match self {
            DumpKind::Tokens => "--dump-tokens",
            DumpKind::Ast => "--dump-ast",
            DumpKind::Shape => "--dump-shape",
            DumpKind::Own => "--dump-own",
            DumpKind::Ir => "--dump-ir",
            DumpKind::Llvm => "--dump-llvm",
        }
    }

    pub fn of(word: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|kind| word == kind.flag())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Check,
    Dump(DumpKind),
    Build,
}

#[derive(Debug)]
pub struct Invocation {
    pub surface: Surface,
    pub mode: Mode,
    pub module_root: Option<PathBuf>,
    pub standalone: bool,
    pub source: String,
    pub words: Vec<String>,
    pub debug: bool,
    pub verbose: bool,
    pub output: Option<PathBuf>,
}

#[derive(Debug)]
pub enum Parsed {
    Help,
    Run(Invocation),
}

pub fn parse(args: &[String]) -> Result<Parsed, String> {
    let mut surface = Surface::default();
    let mut preset_state = crate::presets::PresetState::default();
    let mut dump: Option<DumpKind> = None;
    let mut module_root: Option<PathBuf> = None;
    let mut standalone = false;
    let mut debug = false;
    let mut verbose = false;
    let mut output: Option<PathBuf> = None;
    let mut source: Option<&str> = None;
    let mut words: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if source.is_some() {
            words.push(arg.to_string());
            i += 1;
            continue;
        }
        if arg == "--help" || arg == "-h" {
            return Ok(Parsed::Help);
        }
        if let Some(kind) = DumpKind::of(arg) {
            if dump.is_some() {
                return Err(format!("alm compiler error: pick one of {}", listed_or()));
            }
            dump = Some(kind);
            i += 1;
            continue;
        }
        if arg == "--exe" {
            standalone = true;
            i += 1;
            continue;
        }
        if arg == "--lib" {
            standalone = false;
            i += 1;
            continue;
        }
        if arg == "--debug" {
            debug = true;
            i += 1;
            continue;
        }
        if arg == "--verbose" {
            verbose = true;
            i += 1;
            continue;
        }
        if arg == "-o" || arg == "--output" {
            let Some(p) = args.get(i + 1) else {
                return Err("alm compiler error: --output requires a file path argument".into());
            };
            if std::path::Path::new(p.as_str()).is_dir() {
                return Err(format!(
                    "alm compiler error: --output must be a file path, not a directory: {p}"
                ));
            }
            output = Some(p.into());
            i += 2;
            continue;
        }
        if let Some(raw) = arg.strip_prefix("--output=") {
            if raw.is_empty() {
                return Err("alm compiler error: --output requires a file path argument".into());
            }
            if std::path::Path::new(raw).is_dir() {
                return Err(format!(
                    "alm compiler error: --output must be a file path, not a directory: {raw}"
                ));
            }
            output = Some(raw.into());
            i += 1;
            continue;
        }
        if let Some(raw) = arg.strip_prefix("--compat=") {
            let preset = crate::presets::Preset::parse(raw)?;
            preset_state.add_preset(preset)?;
            surface.float_render = match preset {
                crate::presets::Preset::Alm => FloatRender::Default,
                crate::presets::Preset::Lua54 => FloatRender::Lua54,
                crate::presets::Preset::Luajit => FloatRender::Luajit,
            };
            for flag in preset.flags() {
                flag.apply(&mut surface);
            }
            i += 1;
            continue;
        }
        if let Some(raw) = arg.strip_prefix("--module-root=") {
            if raw.is_empty() {
                return Err(
                    "alm compiler error: --module-root requires a directory path \
                     (require(\"a.b\") resolves to DIR/a/b.lua — the flag anchors the tree)"
                        .into(),
                );
            }
            module_root = Some(raw.into());
            i += 1;
            continue;
        }
        if let Some(raw) = arg.strip_prefix("--compile=") {
            // Card F6a: the compilation-mode seam — pipeline
            // configuration (like --module-root), not a surface law.
            surface.compile_mode = match raw {
                "auto" => crate::surface::CompileMode::Auto,
                "inline" => crate::surface::CompileMode::Inline,
                "compiled" => crate::surface::CompileMode::Compiled,
                _ => {
                    return Err(format!(
                        "alm compiler error: --compile must be 'auto', 'inline', \
                         or 'compiled', got '{raw}' (auto is the standing default: \
                         monomorphic non-recursive calls stay inline-expanded)"
                    ));
                }
            };
            i += 1;
            continue;
        }
        if arg.starts_with('-') {
            let flag = Flag::parse(arg)?;
            preset_state.add_explicit(flag)?;
            flag.apply(&mut surface);
            i += 1;
            continue;
        }
        source = Some(arg);
        i += 1;
    }

    if dump.is_some() && output.is_some() {
        return Err(
            "alm compiler error: a --dump-* mode prints and writes nothing — \
             --output has nothing to name"
                .into(),
        );
    }

    let Some(source) = source else {
        return Err(format!(
            "alm compiler error: Usage: alm [flags] [{}] <file.lua> (see --help)",
            listed_either_or()
        ));
    };

    Ok(Parsed::Run(Invocation {
        surface,
        mode: match (dump, output.is_some()) {
            (Some(kind), _) => Mode::Dump(kind),
            (None, true) => Mode::Build,
            (None, false) => Mode::Check,
        },
        module_root,
        standalone,
        source: source.to_string(),
        words,
        debug,
        verbose,
        output,
    }))
}

pub fn listed_or() -> String {
    let flags: Vec<&str> = DumpKind::ALL.iter().map(|k| k.flag()).collect();
    let (last, head) = flags.split_last().expect("at least one dump kind");
    format!("{} or {last}", head.join(", "))
}

fn listed_either_or() -> String {
    DumpKind::ALL
        .iter()
        .map(|k| k.flag())
        .collect::<Vec<_>>()
        .join(" | ")
}
