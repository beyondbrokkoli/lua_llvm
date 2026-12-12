mod host;
mod link;

use alm::cli::{self, Invocation, Mode, Parsed};
use alm::pipeline;
use alm::source::SourceFile;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("{message}");
            ExitCode::FAILURE
        }
    }
}

fn run(args: &[String]) -> Result<(), String> {
    let inv = match cli::parse(args)? {
        Parsed::Help => {
            println!("{}", cli::HELP);
            return Ok(());
        }
        Parsed::Run(inv) => inv,
    };
    let src = SourceFile::read(&inv.source).map_err(|e| e.render())?;
    let source_file =
        std::fs::canonicalize(&inv.source).unwrap_or_else(|_| PathBuf::from(&inv.source));
    match inv.mode {
        Mode::Check => match compile(&src, &inv, &source_file) {
            Ok(_) => Ok(()),
            Err(diags) => Err(render_diags(&diags)),
        },
        Mode::Dump(kind) => {
            let text = alm::dump::run_dump(
                kind,
                &src,
                &inv.surface,
                inv.module_root.as_deref(),
                &source_file,
                inv.standalone,
            )
            .map_err(|diags| render_diags(&diags))?;
            print!("{text}");
            Ok(())
        }
        Mode::Build => build(&inv, &src, &source_file),
    }
}

fn compile(
    src: &SourceFile,
    inv: &Invocation,
    source_file: &Path,
) -> Result<String, Vec<alm::diag::Diagnostic>> {
    pipeline::compile_to_llvm(
        src,
        &inv.surface,
        inv.module_root.as_deref(),
        source_file,
        inv.standalone,
    )
}

fn build(inv: &Invocation, src: &SourceFile, source_file: &Path) -> Result<(), String> {
    let llvm_ir = compile(src, inv, source_file).map_err(|diags| render_diags(&diags))?;
    let standalone = inv.standalone;
    let output_file = inv.output.clone().unwrap_or_else(|| {
        PathBuf::from(if standalone {
            "alm_out"
        } else {
            "libalm_out.so"
        })
    });
    let output = output_file.display().to_string();

    let out_dir = output_file
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .map(|p| p.to_string_lossy().to_string())
        .unwrap_or_else(|| ".".to_string());
    std::fs::create_dir_all(&out_dir).map_err(|e| format!("alm driver error: {e}"))?;
    let stem = output_file
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("alm_out");
    let ll_name = format!("{out_dir}/{stem}.ll");
    let _ = std::fs::remove_file(&ll_name);
    std::fs::remove_file(&output_file).ok();
    std::fs::write(&ll_name, llvm_ir).map_err(|e| format!("alm driver error: {e}"))?;

    link::link(&ll_name, &output, inv.debug, inv.verbose, standalone)?;

    let link_kind = if standalone {
        "executable"
    } else {
        "Shared library"
    };
    println!("Success! {link_kind} written to {output}");

    if standalone {
        return Ok(());
    }
    let words: Vec<String> = inv.words.clone();
    if let Err(e) = unsafe { host::run_boundary(&words, &output) } {
        return Err(format!("alm host error: {e}"));
    }
    Ok(())
}

fn render_diags(diags: &[alm::diag::Diagnostic]) -> String {
    diags
        .iter()
        .map(|d| d.render())
        .collect::<Vec<_>>()
        .join("\n")
}
