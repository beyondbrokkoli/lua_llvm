//! The census snapshot (D8, rule 12): what the battery measures over
//! the corpus, frozen as text under `tests/census/<kind>.txt`. A
//! census is never hand-typed: the snapshot's diff is the receipt, and
//! only its own switch rewrites it — the golden bless and the
//! fresh-clone flow cannot touch a snapshot.

use std::io::Write;
use std::path::{Path, PathBuf};

/// The snapshot directory: `tests/census/` beside the tests, or the
/// `ALM_CENSUS_DIR` override (an external runner's relocation).
fn census_dir() -> PathBuf {
    if let Some(dir) = std::env::var_os("ALM_CENSUS_DIR") {
        return PathBuf::from(dir);
    }
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/census")
}

/// The switch is its own: a census bless reads `ALM_CENSUS_BLESS`,
/// never `ALM_BLESS` — a stray golden bless must never act as a
/// census bless (I-39). The reader is injected so the law is measured
/// in the unit test without touching the process environment, whose
/// globals are shared with the golden binaries' switch reads.
fn switch_from(read: impl Fn(&str) -> Result<String, std::env::VarError>) -> bool {
    read("ALM_CENSUS_BLESS").is_ok_and(|v| !v.is_empty())
}

fn bless_switch() -> bool {
    switch_from(|key| std::env::var(key))
}

/// The census check. A missing snapshot births under the switch and
/// prints its receipt; a moved line reds naming the first want/got
/// pair and, under the switch, rewrites with the `− old` / `+ new`
/// receipt; an equal snapshot is a silent pass. The receipts go to
/// the real stderr — the test harness captures `println!`, and the
/// receipt must land in the console on a passing bless too.
pub fn check(kind: &str, measured: &str) {
    let mut emit = stderr_receipts();
    match check_in(&census_dir(), kind, measured, bless_switch(), &mut emit) {
        Ok(()) => {}
        Err(message) => panic!("{message}"),
    }
}

fn stderr_receipts() -> impl FnMut(&str) {
    |text: &str| {
        let mut err = std::io::stderr().lock();
        let _ = err.write_all(text.as_bytes());
        let _ = err.write_all(b"\n");
    }
}

/// The core, parameterized for the unit test: directory, switch,
/// measured text and receipt sink explicit. The `Err` carries the
/// full panic text.
fn check_in(
    dir: &Path,
    kind: &str,
    measured: &str,
    bless: bool,
    emit: &mut dyn FnMut(&str),
) -> Result<(), String> {
    let path = dir.join(format!("{kind}.txt"));
    let want = normalize(measured);
    let Some(old) = std::fs::read_to_string(&path).ok().map(|t| normalize(&t)) else {
        if !bless {
            return Err(format!(
                "census '{kind}': no snapshot — ALM_CENSUS_BLESS=1 births it ({})",
                path.display()
            ));
        }
        let lines = write_snapshot(dir, &path, &want)
            .map_err(|e| format!("census '{kind}': the birth failed: {e}"))?;
        emit(&format!("census {kind}: {lines} lines moved"));
        for line in want.lines() {
            emit(&format!("+ {line}"));
        }
        return Ok(());
    };
    if old == want {
        return Ok(());
    }
    let diff = line_diff(&old, &want);
    let moved: usize = diff.iter().map(Diff::moved).sum();
    let receipt = receipt_lines(&diff);
    if bless {
        write_snapshot(dir, &path, &want)
            .map_err(|e| format!("census '{kind}': the rewrite failed: {e}"))?;
        emit(&format!("census {kind}: {moved} lines moved"));
        for line in &receipt {
            emit(line);
        }
        return Ok(());
    }
    let (line, want_line, got_line) = first_difference(&diff);
    Err(format!(
        "census '{kind}' moved: {moved} line(s) — ALM_CENSUS_BLESS=1 accepts it; \
         tests/census/{kind}.txt's diff is the receipt\n  first difference at line {line} \
         — want '{want_line}', got '{got_line}'\n{}",
        receipt.join("\n")
    ))
}

/// One trailing newline, whatever the caller's text ended with.
fn normalize(text: &str) -> String {
    let mut out = text.trim_end_matches('\n').to_string();
    out.push('\n');
    out
}

fn write_snapshot(dir: &Path, path: &Path, want: &str) -> std::io::Result<usize> {
    std::fs::create_dir_all(dir)?;
    std::fs::write(path, want)?;
    Ok(want.lines().count())
}

/// One aligned line of the snapshot diff.
enum Diff {
    Same,
    Del(String),
    Add(String),
}

impl Diff {
    /// The receipt lines a diff line contributes: a moved line is a
    /// removal or an addition.
    fn moved(&self) -> usize {
        match self {
            Diff::Same => 0,
            Diff::Del(_) | Diff::Add(_) => 1,
        }
    }
}

/// The receipt: every moved pair in walk order, `− old` / `+ new`.
fn receipt_lines(diff: &[Diff]) -> Vec<String> {
    diff.iter()
        .filter_map(|d| match d {
            Diff::Same => None,
            Diff::Del(line) => Some(format!("− {line}")),
            Diff::Add(line) => Some(format!("+ {line}")),
        })
        .collect()
}

/// The line diff, LCS-aligned — a snapshot's edit is a handful of
/// lines, so the quadratic table is cheap at these sizes.
fn line_diff(old: &str, new: &str) -> Vec<Diff> {
    let a: Vec<&str> = old.lines().collect();
    let b: Vec<&str> = new.lines().collect();
    let (n, m) = (a.len(), b.len());
    let width = m + 1;
    let mut lcs = vec![0usize; (n + 1) * width];
    for i in (0..n).rev() {
        for j in (0..m).rev() {
            lcs[i * width + j] = if a[i] == b[j] {
                lcs[(i + 1) * width + j + 1] + 1
            } else {
                lcs[(i + 1) * width + j].max(lcs[i * width + j + 1])
            };
        }
    }
    let mut out = Vec::new();
    let (mut i, mut j) = (0usize, 0usize);
    while i < n && j < m {
        if a[i] == b[j] {
            out.push(Diff::Same);
            i += 1;
            j += 1;
        } else if lcs[(i + 1) * width + j] >= lcs[i * width + j + 1] {
            out.push(Diff::Del(a[i].to_string()));
            i += 1;
        } else {
            out.push(Diff::Add(b[j].to_string()));
            j += 1;
        }
    }
    out.extend(a[i..].iter().map(|l| Diff::Del((*l).to_string())));
    out.extend(b[j..].iter().map(|l| Diff::Add((*l).to_string())));
    out
}

/// The first differing line, named as want/got: the snapshot's line
/// number (one-based) and the first hunk's first old/new line.
fn first_difference(diff: &[Diff]) -> (usize, String, String) {
    let mut old_line = 0usize;
    let mut i = 0usize;
    while i < diff.len() {
        if matches!(diff[i], Diff::Same) {
            old_line += 1;
            i += 1;
            continue;
        }
        let start = old_line + 1;
        let (mut want, mut got) = (None, None);
        while i < diff.len() && !matches!(diff[i], Diff::Same) {
            match &diff[i] {
                Diff::Same => unreachable!("exited on Same above"),
                Diff::Del(line) => {
                    if want.is_none() {
                        want = Some(line.clone());
                    }
                }
                Diff::Add(line) => {
                    if got.is_none() {
                        got = Some(line.clone());
                    }
                }
            }
            i += 1;
        }
        return (
            start,
            want.unwrap_or_else(|| "<none>".to_string()),
            got.unwrap_or_else(|| "<none>".to_string()),
        );
    }
    (old_line + 1, "<none>".to_string(), "<none>".to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// One `check_in` call with a collecting sink: the outcome plus
    /// the receipt the real census would have printed. The laws are
    /// proved on the transcript, so a self-test's synthetic census
    /// never dresses up as a real one on the console.
    fn run(dir: &Path, measured: &str, bless: bool) -> (Result<(), String>, Vec<String>) {
        let mut transcript: Vec<String> = Vec::new();
        let result = {
            let mut emit = |line: &str| transcript.push(line.to_string());
            check_in(dir, "t", measured, bless, &mut emit)
        };
        (result, transcript)
    }

    /// The snapshot laws, on a temp dir with the switch and directory
    /// passed explicitly — no process-environment windows, no gate:
    /// births, passes on identical, red on a moved line naming it,
    /// red on missing, and the switch reads `ALM_CENSUS_BLESS` alone.
    #[test]
    fn census_snapshot_laws() {
        // The switch law (I-39): `ALM_BLESS=1` in the environment is
        // never a census bless, and an empty value switches nothing.
        let read = |name: &str| {
            if name == "ALM_BLESS" {
                Ok("1".to_string())
            } else {
                Err(std::env::VarError::NotPresent)
            }
        };
        assert!(!switch_from(read), "ALM_BLESS acted as the census switch");
        let read = |name: &str| {
            if name == "ALM_CENSUS_BLESS" {
                Ok(String::new())
            } else {
                Err(std::env::VarError::NotPresent)
            }
        };
        assert!(!switch_from(read), "an empty value acted as a bless");
        let read = |name: &str| {
            if name == "ALM_CENSUS_BLESS" {
                Ok("1".to_string())
            } else {
                Err(std::env::VarError::NotPresent)
            }
        };
        assert!(switch_from(read), "ALM_CENSUS_BLESS=1 did not bless");

        let tmp = std::env::temp_dir().join(format!("alm_census_laws_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).expect("temp census dir");

        // Red on missing — nothing written, nothing printed.
        let (result, transcript) = run(&tmp, "a\nb\n", false);
        assert_eq!(
            result.unwrap_err(),
            format!(
                "census 't': no snapshot — ALM_CENSUS_BLESS=1 births it ({})",
                tmp.join("t.txt").display()
            )
        );
        assert!(transcript.is_empty(), "{transcript:?}");
        assert!(!tmp.join("t.txt").exists());

        // Births under its own switch, one trailing newline; the
        // receipt is the transcript.
        let (result, transcript) = run(&tmp, "a\nb\n", true);
        result.unwrap();
        assert_eq!(
            std::fs::read_to_string(tmp.join("t.txt")).unwrap(),
            "a\nb\n"
        );
        assert_eq!(transcript, ["census t: 2 lines moved", "+ a", "+ b"]);

        // Passes on identical — and prints nothing.
        let (result, transcript) = run(&tmp, "a\nb\n", false);
        result.unwrap();
        assert!(transcript.is_empty(), "{transcript:?}");

        // Red on a moved line, naming it as want/got — the panic text
        // carries the diff; the receipt channel stays silent.
        let (result, transcript) = run(&tmp, "a\nB\n", false);
        let err = result.unwrap_err();
        assert!(
            err.starts_with(
                "census 't' moved: 2 line(s) — ALM_CENSUS_BLESS=1 accepts it; \
                 tests/census/t.txt's diff is the receipt"
            ),
            "{err}"
        );
        assert!(err.contains("want 'b'"), "{err}");
        assert!(err.contains("got 'B'"), "{err}");
        assert!(transcript.is_empty(), "{transcript:?}");

        // Red on a line the snapshot lacks.
        let (result, _) = run(&tmp, "a\nb\nc\n", false);
        assert!(result.unwrap_err().contains("got 'c'"));

        // Blessing accepts a moved snapshot and rewrites it; the
        // receipt names the moved pair.
        let (result, transcript) = run(&tmp, "a\nB\n", true);
        result.unwrap();
        assert_eq!(
            std::fs::read_to_string(tmp.join("t.txt")).unwrap(),
            "a\nB\n"
        );
        assert_eq!(transcript, ["census t: 2 lines moved", "− b", "+ B"]);

        let _ = std::fs::remove_dir_all(&tmp);
    }
}
