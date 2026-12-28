# alm — Table of Contents

Laws: `laws.lua` · Check: `lua law_check.lua` (`--facts` runs the triggers) · Rust audit: `tests/law_catalog.rs` (in every `cargo test`) · fast lane: `alm_fast.lua`
Manual: the Verification Manual — v2 below in this file (pre-relief text, updated to the law suite; the standalone `docs/VERIFICATION_MANUAL.txt` is retired)

## Comment reduction `b9d52b1` — one line per file

### crates/alm-rt

- `crates/alm-rt/async/alm_async.c` — the async core: submit/resume, the cross-kind spawn boundary · laws: RT-async-cross-kind-refusal
- `crates/alm-rt/src/rt/table.rs` — the table core: 64-byte header, quarantine + released-row fatal, skey read paths, and the string-map trap path · laws: RT-quarantine-refuse-released-row, RT-skey-trap-twin, AB-table-64-byte

### src

- `src/analysis.rs` — `AnalysisContext`: the shared analysis installation
- `src/ast.rs` — the AST; `NodeId` mint (parse order, provenance census) · laws: NodeId-not-a-coordinate
- `src/backend/debug.rs` — debug metadata as text (`llvm_bytes`, the DI lines that normalize the locks)
- `src/backend/mod.rs` — `generate_llvm_ir`: the module-assembly entry point
- `src/backend/ops.rs` — arithmetic op emission (int/float register pairs)
- `src/backend/seams.rs` — `SeamPlan`: the single-site seam wiring
- `src/backend/table.rs` — table ops via the `ALM_TABLE_*` offsets · laws: AB-table-64-byte
- `src/cli.rs` — argument parsing, `HELP`, `Invocation`/`Mode`
- `src/dump.rs` — the `--dump-*` renderers (tokens/ast/shape/own), facts ordered by source line · laws: NodeId-not-a-coordinate, dump-determinism
- `src/elaborate.rs` — front-end elaboration (desugar numeric-for, among others)
- `src/ir/instr.rs` — the IR instruction set (`Terminator`, …)
- `src/ir/instr/bridges.rs` — the single `Instruction(` mint (the seal)
- `src/ir/program.rs` — `IrProgram`/`BasicBlock` structures
- `src/ir/render.rs` — IR → LLVM text rendering
- `src/lexer.rs` — the lexer (strings, `hex_float`, token stream)
- `src/lowerer/bridges.rs` — lowerer-side Instruction-mint helpers
- `src/lowerer/impl_compiled.rs` — compiled-body lowering; `FnIsolation` save/restore · laws: FnIsolation-take-restore, call-fns-never-the-witness, R3-compiled-env-abi
- `src/lowerer/impl_core.rs` — lowerer core: keeps, `resolve_keeps`, variable accesses · laws: RC2-cross-frame-keep-refusal
- `src/lowerer/impl_env.rs` — env surfaces: `note_fat_fn`, `mint_fat_join`, null-env words · laws: R3-compiled-env-abi
- `src/lowerer/impl_expr.rs` — expression lowering; compiled/divergent call dispatch · laws: call-fns-never-the-witness
- `src/lowerer/impl_program.rs` — program lowering
- `src/lowerer/impl_stmt.rs` — statement lowering; env-borrowed tables, displacement planning · laws: W7-frame-borrow-refusal, R6-env-borrowed-return-refusal
- `src/lowerer/mod.rs` — the lowerer state and `LowerError`
- `src/pipeline.rs` — the stage pipeline: front → analyze → compile_to_llvm
- `src/require.rs` — require splicing (module expansion)
- `src/shape/analyzer/checker/compiled_calls.rs` — compiled-call checking: the W1/W2/W3/W4/W6/W7 walls, the census hit rule · laws: W1-param-store-refusal, W2-captured-store-refusal, W7-frame-borrow-refusal, W3-caller-housing-refusal, W4-park-refusal, W6p-call-init-capture-refusal, Gp-shared-capture-refusal, postbody-closure-return-refusal, census-lifecycle-monotone, borrow-census-none-key-wildcard, call-fns-never-the-witness
- `src/shape/analyzer/checker/expand_call.rs` — call expansion; the mono-callee map
- `src/shape/analyzer/checker/impl_closure_faces.rs` — closure env-face checking
- `src/shape/analyzer/checker/impl_core.rs` — checker core: the `resolve_fn_binding` tier walk, root homes
- `src/shape/analyzer/checker/impl_expr.rs` — expression checking
- `src/shape/analyzer/checker/impl_scopes.rs` — scope checking
- `src/shape/analyzer/checker/impl_stmt.rs` — statement checking; env-borrowed-table refusals · laws: R6-env-borrowed-return-refusal, W7-frame-borrow-refusal
- `src/shape/analyzer/checker/mod.rs` — `CheckCtx`: the facts the checker reads (the census maps ride along here)
- `src/shape/analyzer/compile_marks.rs` — `CompileMarks`: compiled fns/calls/SCC
- `src/shape/analyzer/constraints.rs` — lattice constraints (`UnknownStore`)
- `src/shape/analyzer/exits.rs` — exit fates (`Fate`)
- `src/shape/analyzer/fast_lane.rs` — the fast-lane analysis path (`LaneFrame`)
- `src/shape/analyzer/functions.rs` — fn summaries and creation reads
- `src/shape/analyzer/infer.rs` — the inference run; the census recording site · laws: census-lifecycle-monotone
- `src/shape/analyzer/mod.rs` — analyzer core: state, merge, `ShapeError`, the checker interleave · laws: census-lifecycle-monotone
- `src/shape/analyzer/omni.rs` — the omni watcher: env-gated telemetry, observe-only · laws: omni-observer-telemetry-free
- `src/shape/analyzer/own.rs` — the ownership lattice (`AllocId`)
- `src/shape/analyzer/own_build.rs` — ownership build-up: pending entries, `solve_now`
- `src/shape/analyzer/own_cfg.rs` — the ownership CFG (`PointId`/`PointKey`)
- `src/shape/analyzer/own_derive.rs` — derived ownership facts; the all-paths barrier predicate
- `src/shape/analyzer/own_facts.rs` — ownership fact output (`Step4Deferral`, `render_own`)
- `src/shape/analyzer/own_inputs.rs` — `OwnInputs`: the solve inputs
- `src/shape/analyzer/own_solve.rs` — the ownership solver (`PointState`)
- `src/shape/analyzer/rebind.rs` — rebind planning (`MixedPlan`, `arm_keeps_union`)
- `src/shape/analyzer/rows.rs` — row/gate planning; `borrow_census_of` · laws: borrow-census-none-key-wildcard
- `src/shape/analyzer/walk.rs` — the walker: scopes, statement run, scope merges
- `src/shape/facts.rs` — `ShapeFacts`: the facts surface the dumps render · laws: call-fns-never-the-witness
- `src/shape/ty.rs` — `Ty`: the type lattices
- `src/surface.rs` — surface flags and presets

# The Verification Manual — v2, post-comment-relief

Provenance: the pre-relief README (`1d3ce9e`), written before the law suite; integrated below the Table of Contents and updated to the law suite in the same patch that retired its standalone `docs/` copy.

Operational reference for building `alm`, running its verification suites, initializing a fresh clone, updating baselines after intentional output changes — and for the law constitution (`laws.lua`) that binds them.

### 1. Build & Binary Discipline

```sh
cargo build --workspace                    # dev binary: target/debug/alm
cargo build --release --workspace          # release binary: target/release/alm
cargo fmt --check
cargo clippy --release --all-targets -- -D warnings
```

Rebuild both profiles before running binary-driven checks. Every runner except `reset.lua` invokes an existing binary by path and does not rebuild it:

* `tests/common/corpus.rs`: `alm_bin()` uses `$ALM_BIN`, else `target/release/alm`; `alm_bin_beside_tests()` uses the binary cargo built beside the test executable (debug under plain `cargo test`). Both resolvers exist on purpose: which compiler a test runs is behavior.
* `conf.lua` (`run.lua`, `reset.lua`): `target/release/alm`.
* `test.lua`: `$ALM_BIN` (if under `target/<profile>/`), else `target/release/alm`. It refuses to run when any file under `src/`, `crates/alm-abi`, `crates/alm-driver`, or a manifest is newer than the resolved binary, or when a file under `crates/alm-rt` is newer than the runtime the binary links. A binary outside `target/` is not freshness-checked.
* `reset.lua`: runs `cargo build --release --workspace` itself before minting locks.

### 2. Systems Overview

| System | Runners | Corpus | Generated Local State (gitignored) |
| --- | --- | --- | --- |
| **A — Rust tests & pin battery** | `cargo test --workspace`, `lua run.lua` | `cases/` (`-- EXPECT*` pins) | `lock/`, `tests/census/`, `tests/goldens/`, `diff/` |
| **B — Matrix & differential harness** | `lua test.lua [flags]` | `want_cases/` (`.lua` + `.want`) | `target/rig/`, `target/compile_diff/` |
| **Static checks & law layer** | `cargo fmt --check`, `cargo clippy --release --all-targets -- -D warnings`, `lua law_check.lua`, `cargo test --test law_catalog` | — | — |

* **System A coupling:** `tests/` (auto-discovered Rust integration suites plus `tests/common/`, the shared helper facade) and `run.lua` read the same `cases/` corpus and the same three local stores (`lock/`, `tests/census/`, `tests/goldens/`). `cargo test --workspace` also runs the unit tests in `src/` and the law-catalog audit `tests/law_catalog.rs` (§7). The corpus includes `cases/modules/`, the module fixtures the require-splicing cases anchor against.
* **System B isolation:** `test.lua` reads only `want_cases/`, skipping `_`-prefixed helper files (those ride along as `lib:` pre-build sources). Nothing in `tests/` reads `want_cases/`, and `test.lua` never reads `cases/`, `lock/`, `tests/census/`, or `tests/goldens/`.
* **Corpus overlap:** the two corpora are otherwise disjoint; `async_yield_drain_word_panics.lua` exists in both — an `EXPECT_PANIC` pin case in `cases/` and a `.want` probe in `want_cases/`. Both are kept.
* **Scratch & receipts:** all temporary workdirs and failure logs live under `target/` (`target/rig/`, `target/compile_diff/`, `target/failures/`, `target/relock/`, `target/leases/`, `target/lock_staging/`).
* **Working-tree checks:** `git diff --stat -- crates/` empty (unless an explicit runtime/ABI change is intended); `.alm_fast/tmp/` empty after a passing run (`laws.lua#disk-law-alm-fast`).

### 3. System A — Rust Tests, `cases/`, and `run.lua`

#### Commands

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

#### `cases/` Pin Grammar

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

#### Local Stores

* **`lock/`:** one `<case>.ll` per lockable case, byte-compared against the current LLVM IR emission on every run. Both sides normalize `!DIFile` `directory:` to `<CASES_DIR>` and `!DI...` definition `line:`/`scopeLine:` to `<LINE>` (`tests/common/locks.rs` `normalize_lock_ir`, mirrored by `conf.lua` `normalize_ir`), so relocating the corpus directory or editing comments never reads as drift. `lock/.origin` records the commit and timestamp of the last full mint; only a full relock rewrites it.
* **`tests/census/`:** four corpus-wide snapshots checked by `ir_skeleton` (`ir_symbols.txt`), `lua_judge` (`judge_classes.txt`), `omni_watch` (`omni_events.txt`), and `ownership_sweep` (`ownership.txt`) via `common::check()`. A missing snapshot or a moved line fails the run, and the failure text names the changed lines. Snapshots are updated only with `ALM_CENSUS_BLESS=1` (`ALM_BLESS` never updates census files) — cataloged as `laws.lua#census-bless-isolation`.
* **`tests/goldens/`:** frozen dumps under `ir/<case>.ir` (one per locked case, `ir_goldens`), `ast/<rel>.lua.txt` (one per front-accepted corpus file, `parse_goldens`), and `shape/<rel>.lua.txt` (every front-clean case's `--dump-shape` output, `walk_goldens`). Line markers are masked on both sides of every comparison (`tests/common/goldens.rs`), so comment/pin edits do not cause drift; stored files keep their real line numbers. `parse_goldens` also asserts the corpus's AST variant-coverage set. All three suites are compared on every `cargo test` run and written only through the bless switches documented in §5 and §6.
* **Environment overrides:** `ALM_BIN`, `ALM_CASES_DIR`, `ALM_CENSUS_DIR`.

### 4. System B — `test.lua` and `want_cases/`

`test.lua` cross-checks `alm` against `lua5.4`, `luajit`, the `.want` expectations, and the dialect law catalog in `test.lua`. When `lua5.4` and `luajit` agree, `alm` must match unless the catalog names the split.

#### Commands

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

#### `--compile-diff`

Compiles and runs each case twice on the default surface (ordinary pipeline vs. `--compile=compiled`) in `target/compile_diff/` and grades the pair:

| Verdict | Meaning |
| --- | --- |
| `PASS` | Both lanes agree on compile and run output. |
| `negative-law` | Both lanes refuse at compile time — the case proves a refusal law; the guarded direction is a refusal disappearing, not a message changing. |
| `allowlisted` | Default lane accepts; compiled lane refuses with stderr matching the case's pattern in `COMPILE_DIFF_ALLOWED` (`test.lua`). |
| `RED` | ICE/timeout on either side (red even when an allowlist entry exists), default refuses while compiled accepts (`RED-guard-gone`), unallowlisted compiled refusal (`RED-refuse`), or stdout/exit/leak mismatch. |
| `STALE` | The case has a `COMPILE_DIFF_ALLOWED` entry that the compiled lane no longer refuses. |

`COMPILE_DIFF_ALLOWED` maps case name to refusal pattern. A pattern is matched unanchored over the full normalized refusal stderr and must name that wall's own wording, never a catch-all — cataloged as `laws.lua#refusal-wording-is-interface` (the wording is a published interface, validated at load). Failure receipts are written to `target/failures/compile_diff/index.txt`.

### 5. Fresh Clone Initialization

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

### 6. Updating Baselines After Authorized Drift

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

* **`COMPILE_DIFF_ALLOWED` in `test.lua`** (`laws.lua#refusal-wording-is-interface`):
  * When a case reports `STALE` (the refusing wall no longer fires), delete its entry in the same patch.
  * When a case starts refusing through a different wall after an outer wall lifts, update its pattern to the new wall's exact wording.

### 7. The Law Constitution — `laws.lua`, `law_check.lua`, and the Rust Audit

`laws.lua` is the declarative, machine-checkable home for alm's load-bearing invariants: one typed record per law, each naming in `enforced_by` the exact harness trigger that fires when the law is violated. `law_check.lua` validates the schema and resolves every trigger against the real harness; `tests/law_catalog.rs` re-audits the catalog inside every `cargo test` run.

**Cataloged law versus prose law.** The split between this manual and `laws.lua` is deliberate. The catalog holds rules whose violation a machine can witness: a trigger that exists and fires (a corpus pin, an allowlist entry, a census snapshot, a pin suite), an anchor needle whose death means the law's statement no longer describes reality, a record shape the schema cannot leave. The rest of this manual is prose law: operational discipline the harness assumes but does not check — the pin grammar, the lock normalization, the bless recipes, the fresh-clone bootstrap. When a prose rule grows teeth it graduates into the catalog. A rule lives in exactly one of the two places, and where the places touch, each names the other.

#### The record shape

Each law carries `id`, `kind`, `scope` (repo-relative paths that must exist), `statement`, `rationale`, `enforced_by`, `anchors`, and `status` (`active`, `residual`, `rotted`; a residual record is kept on record after its wall lifted, with no live trigger by design). Kinds — the enum lives in the file, and both checkers read it from there: `LAW`, `ANTI-PATTERN`, `CONTRACT`, `REFUSAL-LAW`, `RESIDUAL`.

`anchors` are rot canaries, not enforcement: code text that must still exist for the law's statement to still be about reality. A dead anchor makes the law ROTTED and owed a re-derivation.

A `REFUSAL-LAW` links to a corpus trigger — a `COMPILE_DIFF_ALLOWED` entry, a `.want` refuse pin, an `EXPECT_BUILD_FAIL`/`EXPECT_PANIC` pin — and never re-implements the refusal. It may declare `diag = "<DiagKind variant>"`, the diagnostic class its wall renders as. A pattern never names a catch-all: a `compile_diff` trigger must equal the `test.lua` entry exactly.

The trigger vocabulary (one key per `enforced_by` entry):

| Trigger | Resolves against |
| --- | --- |
| `case` | a `cases/<name>.lua` pin, verbatim (the `conf.lua` `parse_pins` grammar) |
| `want` | a `want_cases/<name>.want` directive |
| `compile_diff` | a `test.lua` `COMPILE_DIFF_ALLOWED[case]`, by exact equality |
| `dialect_law` | a `test.lua` `CATALOG` entry id |
| `pin` | a suite file exists (and still `mentions` a needle when given) |
| `census` | a `tests/census/` snapshot exists and its checking suite still reads it |
| `lock`, `golden` | an entry in `lock/` / `tests/goldens/` exists |

#### `law_check.lua`

Read-only by construction: it opens repo files and writes nothing anywhere — except `--facts`, whose scratch lives under `target/law_facts/<pid>/` and is wiped at the end.

```text
lua law_check.lua [--audit] [--quiet] [--facts]
                  [--bin P] [--allow-stale] [--only SUBSTR] [--timeout S] [REPO_ROOT]
```

* Default pass: schema, rot, and trigger resolution, one line per law. Verdicts: `OK` (every trigger resolves), `UNENFORCED` (no resolvable trigger on a non-residual law), `ROTTED` (a scope path, anchor needle, or trigger no longer exists), `RESIDUAL` (by design), `SCHEMA` (the record is malformed). Exit 1 on rot, unenforced, or schema errors.
* `--audit`: additionally report `COMPILE_DIFF_ALLOWED` entries no law claims.
* `--quiet`: only problems and the summary.
* `--facts`: the text pass proves a trigger exists; facts prove it fires. A `compile_diff` trigger replays the differential's own grading — the default lane must still accept, the compiled twin (`--compile=compiled`) must still refuse through the law's own pattern (diag_core-normalized, unanchored over the full stderr), and an ICE or timeout is red through every path: an aborting compiler satisfies no law. An `EXPECT_BUILD_FAIL` case must refuse in check mode with the pin's substring; an `EXPECT_PANIC` case must build, run, and hit the pin's substring on stderr, its binary deleted right after the run (the Disk Law). Cases whose `.want` carries a `lib:` pre-build are skipped (facts has no lib machinery — the real differential owns it). A stale binary skips loudly instead of lying; `--allow-stale` overrides, and the facts then describe the stale binary. `--only` narrows by law id; `--timeout` bounds each command.
* Fresh-clone semantics: a missing `lock/` or `tests/goldens/` store is a SKIP (§5 mints it); a missing entry inside a present store is rot; a missing `tests/census/` snapshot fails.

#### The Rust audit — `tests/law_catalog.rs`

Runs in every `cargo test`. The parser is fail-closed: it understands exactly the constructs `laws.lua` uses — full-line `--` comments (a `--` inside a string is content, not a comment), double-quoted string literals with escapes, `..` concatenation, tables, `M.field = value`, `return M` — and dies on anything else. A catalog the parser cannot read is a catalog that changed shape; that is the audit's finding, not an excuse to loosen the grammar. The schema check reads the kind and status enums from the file itself. System-A vocabulary (`case`, `pin`, `census`, `lock`, `golden`) resolves natively; System-B vocabulary (`compile_diff`, `want`, `dialect_law`) is counted and skipped, never silently — resolving it is `law_check.lua`'s domain, per the System A/B isolation rule (§2).

Two named checks:

* **The ouroboros pin** (`law_catalog_parses_through_alm_itself`): `laws.lua` must parse clean through alm's real front-end (`alm::pipeline::front`, in-process), and the AST's `M.laws` table must carry exactly the law count the fail-closed reader extracted — two readers, one truth. The catalog may never outgrow the dialect the compiler would compile it with.
* **The `diag` link**: a refusal law's `diag = "<Variant>"` is validated against the variants derived from `src/diag.rs`'s `pub enum DiagKind` itself, never from a typed copy — the catalog cannot name a diagnostic class the compiler does not have. The case-pin grammar mirror is `conf.lua`'s `parse_pins` stated in Rust: three views (Lua harness, Lua checker, this audit) of one grammar, each named.

#### `alm_fast.lua` — the surgical single-case runner

In-repo at the root; composes the existing triple harness, never replaces it: one case through dual-oracle lanes, 3-kind dump A/B, and run A/B against a saved baseline.

```text
alm_fast.lua snap <tag> [--bin P] [--repo R] [--force] [--allow-stale] [--allow-debug]
alm_fast.lua list
alm_fast.lua run <target...> [options]
alm_fast.lua laws [--audit] [--facts] [--only S] [--bin P] [--allow-stale] [--timeout S]
alm_fast.lua clean
```

* **Run preflight (leg 0):** for `lua_llvm`, every `run` executes the law-catalog text pass (`law_check.lua --quiet`) first — cheap, quiet when green. A catalog that no longer matches the tree reds the run before any case does. `--no-laws` skips it; the full execution pass is `alm_fast.lua laws --facts`, a hand-off to `law_check.lua` (compose, don't duplicate).
* **The gate leg:** for corpus cases, `lua test.lua <name>` is the authoritative grader and runs alone by default — refusals, fatals, catalogued splits, and `--@` cases are the gate's verdicts, never the standalone lanes'. The standalone leg (oracle pair plus lanes; `--lanes one|fast|full`) runs when the gate is skipped or for plain files. A/B legs run whenever `--base` is given; `MOVED`, `REFUSE-SIDE`, and `REFUSE-BOTH(diff)` are red unless `--allow-moved`, and ICE is always red.
* **Grading** is marker-based, exactly like `test.lua`: compile ICE > REFUSE > OK; runtime TIMEOUT > FATAL (`alm fatal:`) > LEAK (`alm leak error: N` — red even at rc 0) > EFAIL > NONDET > OK. Exit codes: 0 green, 1 red, 2 usage/config/stale.
* **Freshness and scratch:** a stale binary is refused (`--allow-stale` overrides); scratch lives only under `.alm_fast/tmp/run.<ppid>/`, every `.bin` is deleted right after its final run, and dead-run leftovers are pruned. Zero repo mutations; state lives in `.alm_fast/`.

#### The cataloged contracts

Rules this manual formerly carried as prose advice are cataloged records with triggers:

* **`laws.lua#zero-leak-contract`** — a positive run leaves the atexit leak oracle silent: no `alm leak error:` line on stderr; `run.lua` gates positive runs (lib lane and exe twins) on it; panic lanes are exempt — a death mid-flight may legitimately leave its tables, and `alm_fatal`'s abort skips atexit.
* **`laws.lua#disk-law-alm-fast`** — test scratch lives only in the workspace's `.alm_fast/tmp` and is removed before the helper returns; a passing run leaves the scratch empty (§2, working-tree checks; `alm_fast`'s scratch rule; `--facts`' delete-after-run).
* **`laws.lua#census-bless-isolation`** — a census snapshot is rewritten only by its own switch: `ALM_CENSUS_BLESS`, never `ALM_BLESS` (§3, local stores); a stray golden bless must never act as a census bless.
