//! The case-level pipeline drivers: analyze, lower and backend over a
//! corpus case's text, on a thread with the sweep's stack headroom and
//! under `catch_unwind`, the case's `-- FLAGS:` riding along.

use super::corpus::{module_root, standalone_of, surface_flags_of};
use alm::ir::IrProgram;
use alm::pipeline::front;
use alm::source::SourceFile;
use std::path::PathBuf;

/// The analyze driver: front + splice + walk + checker with
/// the `walk_pins` lever, on a thread with the sweep's stack headroom.
/// A panic maps to `Stage::Panicked` through `catch_unwind`. The
/// case's `--exe`/`--lib` FLAGS ride along (the ffi gate's law).
pub fn analyze_with_lever(
    path: String,
    text: String,
    walk_pins: bool,
) -> Result<String, (alm::pipeline::Stage, String)> {
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || {
            let surface = surface_flags_of(&text);
            let standalone = standalone_of(&text);
            let src = SourceFile::new(path, text);
            let root = module_root();
            match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                alm::pipeline::analyze_stage(&src, &surface, Some(&root), walk_pins, standalone)
            })) {
                Ok(Ok(out)) => Ok(alm::dump::render_shape(&out.facts, &out.ast)),
                Ok(Err((stage, diags))) => {
                    let text = diags
                        .iter()
                        .map(|d| d.render())
                        .collect::<Vec<_>>()
                        .join("\n");
                    Err((stage, text))
                }
                Err(_) => Err((alm::pipeline::Stage::Panicked, String::new())),
            }
        })
        .expect("spawn sweep thread")
        .join()
        .unwrap_or_else(|_| Err((alm::pipeline::Stage::Panicked, "thread panicked".into())))
}

/// Front-parses `text` on a thread with explicit stack headroom: the
/// depth-guard cases recurse ~10 frames per nesting level to the
/// MAX_EXPR_DEPTH limit (1024) — comfortable on release frames or an
/// 8 MiB main thread, but not on a libtest worker's debug frames. The
/// guard is the dialect's, not the harness's; this changes no parser
/// behavior.
pub fn parse_on_big_stack(path: PathBuf, text: String) -> alm::pipeline::FrontOutput {
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || {
            let src = SourceFile::new(path.display().to_string(), text);
            front(&src, &surface_flags_of(src.text()))
        })
        .expect("spawn sweep thread")
        .join()
        .expect("sweep thread panicked")
}

/// The lowering driver: front + splice + walk + checker + lowerer on
/// the sweep's 64 MiB thread, under `catch_unwind` — a panic maps to
/// `Stage::Panicked` exactly as the analyze helper's does. The case's
/// FLAGS ride along, and `module_root()` anchors the splice as always.
pub fn lowered(
    path: String,
    text: String,
    walk_pins: bool,
) -> Result<alm::ir::IrProgram, (alm::pipeline::Stage, String)> {
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || {
            let surface = surface_flags_of(&text);
            let standalone = standalone_of(&text);
            let source_path = PathBuf::from(&path);
            let src = SourceFile::new(path, text);
            let root = module_root();
            match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let analyzed = alm::pipeline::analyze_stage(
                    &src,
                    &surface,
                    Some(&root),
                    walk_pins,
                    standalone,
                )?;
                alm::pipeline::lower_stage(&analyzed, &surface, &source_path, standalone)
            })) {
                Ok(Ok(program)) => Ok(program),
                Ok(Err((stage, diags))) => {
                    let text = diags
                        .iter()
                        .map(|d| d.render())
                        .collect::<Vec<_>>()
                        .join("\n");
                    Err((stage, text))
                }
                Err(_) => Err((alm::pipeline::Stage::Panicked, String::new())),
            }
        })
        .expect("spawn sweep thread")
        .join()
        .unwrap_or_else(|_| Err((alm::pipeline::Stage::Panicked, "thread panicked".into())))
}

/// The emission driver: the lowered program through the backend
/// (`alm::pipeline::backend_stage`), so the `.ll` readers see the text
/// the CLI would write. `path` is the program's `source_file` — pass the
/// case's real path, the way the CLI resolves it, and the `!DIFile`
/// line names the case. The emitter is flat (no recursion), so it runs
/// on the caller's thread once `lowered` returns; a refusal renders its
/// diagnostics and names its stage.
pub fn compiled(
    path: String,
    text: String,
    walk_pins: bool,
) -> Result<String, (alm::pipeline::Stage, String)> {
    let program = lowered(path, text, walk_pins)?;
    alm::pipeline::backend_stage(&program).map_err(|(stage, diags)| {
        (
            stage,
            diags
                .iter()
                .map(|d| d.render())
                .collect::<Vec<_>>()
                .join("\n"),
        )
    })
}

/// The backend over an already-lowered program: the `.ll` text the CLI
/// would write, so `ir_skeleton` reads what the backend really emits —
/// the one projection (D9). A refusal panics with the program's name,
/// the way `lower_locked` does: a pin's program must lower and emit
/// cleanly, and a refusal here is a bug, not a lane.
pub fn emitted(program: &IrProgram) -> String {
    let name = program.source_file.display().to_string();
    match alm::pipeline::backend_stage(program) {
        Ok(text) => text,
        Err((stage, diags)) => {
            let msg = diags
                .iter()
                .map(|d| d.render())
                .collect::<Vec<_>>()
                .join("\n");
            panic!("{name}: a locked case refused at {stage:?}: {msg}")
        }
    }
}
