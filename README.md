# alm — Verification Manual

Operational reference for building `alm`, running its verification suites, initializing a fresh clone, and updating baselines after intentional output changes.

## 1. Build & Binary Discipline

```sh
cargo build --workspace                    # dev binary: target/debug/alm
cargo build --release --workspace          # release binary: target/release/alm
cargo fmt --check
cargo clippy --release -- -D warnings
```

Rebuild both profiles before running binary-driven checks. Every runner except `reset.lua` invokes an existing binary by path and does not rebuild it:

* `tests/common/corpus.rs`: `alm_bin()` uses `$ALM_BIN`, else `target/release/alm`; `alm_bin_beside_tests()` uses the binary cargo built beside the test executable (debug under plain `cargo test`). Both resolvers exist on purpose: which compiler a test runs is behavior.
* `conf.lua` (`run.lua`, `reset.lua`): `target/release/alm`.
* `test.lua`: `$ALM_BIN` (if under `target/<profile>/`), else `target/release/alm`. It refuses to run when any file under `src/`, `crates/alm-abi`, `crates/alm-driver`, or a manifest is newer than the resolved binary, or when a file under `crates/alm-rt` is newer than the runtime the binary links. A binary outside `target/` is not freshness-checked.
* `reset.lua`: runs `cargo build --release --workspace` itself before minting locks.

## 2. Systems Overview

| System | Runners | Corpus | Generated Local State (gitignored) |
| --- | --- | --- | --- |
| **A — Rust tests & pin battery** | `cargo test --workspace`, `lua run.lua` | `cases/` (`-- EXPECT*` pins) | `lock/`, `tests/census/`, `tests/goldens/`, `diff/` |
| **B — Matrix & differential harness** | `lua test.lua [flags]` | `want_cases/` (`.lua` + `.want`) | `target/rig/`, `target/compile_diff/` |
| **Static / hygiene** | `cargo fmt --check`, `cargo clippy --release -- -D warnings` | — | — |

* **System A coupling:** `tests/` (auto-discovered Rust integration suites plus `tests/common/`, the shared helper facade) and `run.lua` read the same `cases/` corpus and the same three local stores (`lock/`, `tests/census/`, `tests/goldens/`). `cargo test --workspace` also runs the unit tests in `src/`. The corpus includes `cases/modules/`, the module fixtures the require-splicing cases anchor against.
* **System B isolation:** `test.lua` reads only `want_cases/`, skipping `_`-prefixed helper files (those ride along as `lib:` pre-build sources). Nothing in `tests/` reads `want_cases/`, and `test.lua` never reads `cases/`, `lock/`, `tests/census/`, or `tests/goldens/`.
* **Corpus overlap:** the two corpora are otherwise disjoint; `async_yield_drain_word_panics.lua` exists in both — an `EXPECT_PANIC` pin case in `cases/` and a `.want` probe in `want_cases/`. Both are kept.
* **Scratch & receipts:** all temporary workdirs and failure logs live under `target/` (`target/rig/`, `target/compile_diff/`, `target/failures/`, `target/relock/`, `target/leases/`, `target/lock_staging/`).
* **Hygiene checks:** `git diff --stat -- crates/` empty (unless an explicit runtime/ABI change is intended); `.alm_fast/tmp/` empty after a passing run.

## 3. System A — Rust Tests, `cases/`, and `run.lua`

### Commands

```sh
cargo test --workspace                     # dev profile (all suites + lib unit tests)
cargo test --release --workspace           # release profile
cargo test --release --test ll_locks       # single integration suite
lua run.lua                                # full battery
lua run.lua <SUBSTR>...                    # filter corpus cases by substring
```

`lua run.lua` with no arguments runs: `fmt`, `build`, `clippy`, `cargo test`, shared-library and `--exe` corpus lanes, and the `lock/` byte-comparison. Stackable flags:

```text
--quick       corpus lanes only (= --no-fmt --no-clippy --no-exe --no-test)
--no-fmt --no-clippy --no-test --no-exe --no-lock
--verbose     per-xfail detail, open leases, the lock/.origin timestamp
--cases DIR   run against an external corpus (lockless)
--relock      delegate to reset.lua to rewrite all locks, then exit (standalone)
--pin         mint new locks/goldens/census and run the full battery (standalone)
--miri        run Miri legs (requires a nightly toolchain)
```

`--relock` and `--pin` reject any other flag or filter. Failures write full evidence under `target/failures/<case>.<section>/` (reason, stdout/stderr copies, captured IR, extras such as lock diffs); the run's envelope record is rewritten each run at `target/failures/index.txt`.

### `cases/` Pin Grammar

Each `.lua` file declares expectations via `--` comment directives (`conf.lua` `parse_pins`):

```lua
-- EXPECT: <stdout substring>
-- EXPECT_LUA54: <stdout substring under --compat=lua5.4>
-- EXPECT_BUILD_FAIL: <compile-error substring>
-- EXPECT_PANIC: <stderr substring on runtime abort>
-- FLAGS: --exe | --lib | --index-base=1 | --for-limit=inclusive | --compat=<preset> ...
-- ARGS: <argv>
-- XFAIL: <reason; subsequent comment lines continue the reason>
```

* Classification (`conf.lua` `scan_corpus`): positive (`EXPECT`), negative (`EXPECT_BUILD_FAIL`), panic (`EXPECT_PANIC`). Positive and panic cases are lockable; negative cases are compile refusals and are never locked. Conflicting pin sets abort a relock (nothing is locked); unknown pin keys are surfaced, never silently dropped.
* `-- XFAIL:` routes a case's gate failures into an expected-failure envelope: archived under `target/failures/`, non-fatal, listed under `--verbose`. A case whose gates all pass prints as XPASS — flip or remove the pin.
* `-- EXPECT_LUA54:` pins are recorded but not gated by `run.lua`; the `lua_judge` suite gates the catalogued default-surface divergences.

### Local Stores

* **`lock/`:** one `<case>.ll` per lockable case, byte-compared against the current LLVM IR emission on every run. Both sides normalize `!DIFile` `directory:` to `<CASES_DIR>` and `!DI...` definition `line:`/`scopeLine:` to `<LINE>` (`tests/common/locks.rs` `normalize_lock_ir`, mirrored by `conf.lua` `normalize_ir`), so relocating the corpus directory or editing comments never reads as drift. `lock/.origin` records the commit and timestamp of the last full mint; only a full relock rewrites it.
* **`tests/census/`:** four corpus-wide snapshots checked by `ir_skeleton` (`ir_symbols.txt`), `lua_judge` (`judge_classes.txt`), `omni_watch` (`omni_events.txt`), and `ownership_sweep` (`ownership.txt`) via `common::check()`. A missing snapshot or a moved line fails the run, and the failure text names the changed lines. Snapshots are updated only with `ALM_CENSUS_BLESS=1` (`ALM_BLESS` never updates census files).
* **`tests/goldens/`:** frozen dumps under `ir/<case>.ir` (one per locked case, `ir_goldens`), `ast/<rel>.lua.txt` (one per front-accepted corpus file, `parse_goldens`), and `shape/<rel>.lua.txt` (every front-clean case's `--dump-shape` output, `walk_goldens`). Line markers are masked on both sides of every comparison (`tests/common/goldens.rs`), so comment/pin edits do not cause drift; stored files keep their real line numbers. `parse_goldens` also asserts the corpus's AST variant-coverage set. All three suites are compared on every `cargo test` run and written only through the bless switches documented in §5 and §6.
* **Environment overrides:** `ALM_BIN`, `ALM_CASES_DIR`, `ALM_CENSUS_DIR`.

## 4. System B — `test.lua` and `want_cases/`

`test.lua` cross-checks `alm` against `lua5.4`, `luajit`, the `.want` expectations, and the dialect law catalog in `test.lua`. When `lua5.4` and `luajit` agree, `alm` must match unless the catalog names the split.

### Commands

```sh
lua test.lua                    # full matrix across all want_cases/
lua test.lua <substr>           # filter by case name substring (one filter)
lua test.lua --list             # list cases and matrix settings
lua test.lua --lanes=check      # compile lane only (no builds, no runs)
lua test.lua --shift [substr]   # print base-1 materializations
lua test.lua --freeze [NAME]    # observe and write want_cases/<name>.want
lua test.lua --no-shift         # with --freeze: freeze without base-1 shift
lua test.lua --compile-diff     # default vs --compile=compiled differential lane
```

* The default matrix is 34 lanes per case (32 flag combinations of the five independent surface flags plus the two compat presets). A `.want` may narrow it with `matrix: minimal`, `matrix: off`, or explicit `lanes:`; `matrix:` and `lanes:` are mutually exclusive.
* Cases are canonical base-0 programs. The base-1 spelling is materialized per case (bracket integer literals travel by default; a trailing `--@` holds a line's literals, a parenthesized `[(expr)]` opts a single index in), and the base-1 lanes run the materialized text, so they arbitrate byte-identical programs.
* A `.want` file is line-based (`#` comments; unknown directives are errors): `alm: accept | refuse /pat/`, `exe: agree | out /pat/ | fatal /pat/ | leak`, `stdout: out /pat/`, `lib: <file> [flags]` (an underscore-prefixed sibling source compiled before the case), `liberr: /pat/`, and the `alm@<lane>:` / `exe@<lane>:` forms that grade one named lane.
* `.want` files are written by `--freeze` from observed behavior, never authored first. A case without a `.want` is a probe: observed and reported, never red. `--freeze` skips existing `.want` files unless `RIG_FORCE=1`. Scratch lives under `target/rig/`, namespaced by the rig process's PID.
* An ICE (compiler abort), a compile timeout, or a non-zero exit without a fatal/leak marker is RED on every lane, probes included.
* **Environment overrides:** `ALM_BIN`, `LUA54`, `LUAJIT`, `RIG_TIMEOUT` (integer seconds), `RIG_FORCE`.

### `--compile-diff`

Compiles and runs each case twice on the default surface (ordinary pipeline vs. `--compile=compiled`) in `target/compile_diff/` and grades the pair:

| Verdict | Meaning |
| --- | --- |
| `PASS` | Both lanes agree on compile and run output. |
| `negative-law` | Both lanes refuse at compile time — the case proves a refusal law; the guarded direction is a refusal disappearing, not a message changing. |
| `allowlisted` | Default lane accepts; compiled lane refuses with stderr matching the case's pattern in `COMPILE_DIFF_ALLOWED` (`test.lua`). |
| `RED` | ICE/timeout on either side (red even when an allowlist entry exists), default refuses while compiled accepts (`RED-guard-gone`), unallowlisted compiled refusal (`RED-refuse`), or stdout/exit/leak mismatch. |
| `STALE` | The case has a `COMPILE_DIFF_ALLOWED` entry that the compiled lane no longer refuses. |

`COMPILE_DIFF_ALLOWED` maps case name to refusal pattern. A pattern is matched unanchored over the full normalized refusal stderr and must name that wall's own wording, never a catch-all. Failure receipts are written to `target/failures/compile_diff/index.txt`.

## 5. Fresh Clone Initialization

`lock/`, `tests/census/`, and `tests/goldens/` are absent on a fresh clone, and `cargo test --workspace` fails on the suites that read them until they are generated: `ll_locks`, `ir_goldens`, `ir_skeleton`, `preset_pins`, and `rt_abi` require `lock/`; `parse_goldens` and `walk_goldens` fail on missing golden files; the census suites fail on missing snapshots. Generate everything first:

```sh
cargo build --workspace
cargo build --release --workspace
lua run.lua --pin
```

`lua run.lua --pin` runs four steps in sequence and stops on the first failure:

1. `lua reset.lua --new` — generates `lock/` for all lockable cases without an existing lock (`target/relock/index.txt`).
2. `ALM_BLESS_NEW=1 cargo test --release --quiet --no-fail-fast --test walk_goldens --test parse_goldens --test ir_goldens` — writes missing goldens only (fails if an existing golden differs).
3. `ALM_CENSUS_BLESS=1 cargo test --release --quiet --no-fail-fast --test ir_skeleton --test omni_watch --test ownership_sweep --test lua_judge` — generates the four files in `tests/census/`.
4. `lua run.lua` — runs the full battery.

The underlying commands, for reference:

```sh
lua reset.lua --new
ALM_BLESS_NEW=1 cargo test --release --quiet --no-fail-fast \
  --test walk_goldens --test parse_goldens --test ir_goldens
ALM_CENSUS_BLESS=1 cargo test --release --quiet --no-fail-fast \
  --test ir_skeleton --test omni_watch --test ownership_sweep --test lua_judge
lua run.lua
```

Verify after bootstrap:

```sh
cargo test --workspace && cargo test --release --workspace
lua test.lua
lua test.lua --compile-diff
lua run.lua
```

## 6. Updating Baselines After Authorized Drift

When an intentional compiler change alters IR, dumps, census counts, or compiled-lane refusals:

* **New `cases/` added (no drift on existing cases):**

```sh
lua run.lua --pin
```

Generates locks and goldens only for the new cases, updates the census snapshots, and runs the full battery. Stops if any existing lock or golden drifted. Held locks are never re-minted and `lock/.origin` is left unchanged.

* **`lock/` (intentional IR change on existing cases):**

```sh
lua run.lua              # review drifting cases
lua run.lua --relock     # rewrites lock/ and lock/.origin; diffs saved in target/relock/
lua run.lua              # verify green after inspecting target/relock/
```

`target/relock/` holds one diff per moved lock plus `index.txt` (moved / added / removed / identical buckets) and survives until the next relock. A green `run.lua` immediately after a relock is a self-check, not evidence of stability — the baselines came from the same build.

* **`tests/goldens/` (intentional AST, shape, or IR dump change):**

```sh
ALM_BLESS=1 cargo test --release --test ir_goldens      # or parse_goldens / walk_goldens
cargo test --release --test ir_goldens                  # verify without ALM_BLESS
```

A full bless rewrites missing and drifted goldens. Use `ALM_BLESS_NEW=1` when adding new cases: it writes only absent goldens and still fails when an existing golden differs.

* **`tests/census/` (intentional corpus or metric change):**

```sh
ALM_CENSUS_BLESS=1 cargo test --release --test ir_skeleton --test omni_watch \
  --test ownership_sweep --test lua_judge
```

The run prints the changed lines as `- old` / `+ new`; inspect them before accepting.

* **`COMPILE_DIFF_ALLOWED` in `test.lua`:**
  * When a case reports `STALE` (the refusing wall no longer fires), delete its entry in the same patch.
  * When a case starts refusing through a different wall after an outer wall lifts, update its pattern to the new wall's exact wording.
