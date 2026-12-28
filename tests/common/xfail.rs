//! The lease helper.

/// The lease helper. A known defect is never
/// a passing pin of the buggy behaviour: `body` asserts the *correct*
/// behaviour and is expected to fail. A pass fails the run and names
/// the lease (`known_lease/<name>`, a namespace of its own) — a
/// passing `cargo test` is the only signal the next session acts on.
/// The analysis runs outside the body, so its panic is an ordinary
/// failure; the default panic hook is silenced only around the
/// expected one.
///
/// A lease that held — the body failed, the defect is still there —
/// leaves an empty marker at `target/leases/<lease>`: the leases ride
/// `cargo test` and were invisible in the battery's summary line
/// (LOG 32), so `run.lua` counts the markers after a green cargo-test
/// leg (`leases N (target/leases/)`) and lists them under `--verbose`.
/// The path is built from `CARGO_MANIFEST_DIR` the way `locks_dir`
/// does, never from the process cwd. One file per lease, not a shared
/// append: creation is atomic, nothing interleaves, the name is the
/// lease's own. The two `let _` keep a marker that cannot be written
/// from failing a run — the lease itself has already spoken — and a
/// body that *passes* writes nothing: the assert below fails the run.
pub fn xfail(lease: &str, body: impl FnOnce() + std::panic::UnwindSafe) {
    let prev_hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let failed = std::panic::catch_unwind(body).is_err();
    std::panic::set_hook(prev_hook);
    if failed {
        let dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/leases");
        let _ = std::fs::create_dir_all(&dir);
        let _ = std::fs::write(dir.join(lease), b"");
    }
    assert!(
        failed,
        "lease known_lease/{lease} passed — the defect is fixed: retire the \
         lease, add the corpus case that pins the fixed law, re-bless"
    );
}
