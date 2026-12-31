`alm` is a Lua→LLVM compiler with no garbage collector. Instead, a shape walk proves at compile time when every table allocation can be freed (root exit, scope exit, do-block exit), and a runtime leak oracle (`alm leak error:`) verifies the proofs at run time. Everything in this compiler serves that proof machine.

When the analyzer can prove ownership across a call boundary—via inline instances on the auto lane or interprocedural return and borrow summaries on the compiled lane—it emits deterministic, pointer-identity-guarded releases with zero runtime refcounting. When it cannot prove soundness, it refuses at compile time with a pinned diagnostic whose wording is a published interface.


## Reading map

- `GLOSSARY.md` — the ground-truth vocabulary: the domains, the three ghost mints, and the refusal walls with their pinned wordings.
- `AGENTS.md` — house rules for working in this tree.
- `laws.lua` — the machine-checked law catalog; `law_check.lua` validates it (`--facts` executes its triggers).

## Workspace layout

- The root `alm` crate is lib-only (`src/lib.rs`) — there is no binary target at the root.
- `crates/alm-abi` — the value/table ABI: constants, tag spaces, and compile-time layout asserts (`crates/alm-abi/src/lib.rs`).
- `crates/alm-rt` — the runtime: the table core and quarantine (`crates/alm-rt/src/rt/table.rs`), execution (`crates/alm-rt/src/rt/exec.rs`), and the async core (`crates/alm-rt/async/alm_async.c`).
- `crates/alm-driver` — the CLI driver; the binary entry is `crates/alm-driver/src/main.rs` (host boundary: `crates/alm-driver/src/host.rs`, linking: `crates/alm-driver/src/link.rs`).
- Root Lua scripts: `test.lua` (the proof battery: `cases/`, `want_cases/`, and the compile-diff twin), `laws.lua`, `law_check.lua`, `run.lua` (the run harness: build/run twins, the leak-oracle gate, the Miri leg, the drift observatory), `conf.lua` (shared config and oracles), `reset.lua` (the lock-store relock tool behind run.lua's drift observatory), `alm_fast.lua` (the surgical single-case runner). `gauntlet_main.lua` is a local, gitignored scratch runner.

## The compilation pipeline (`src/pipeline.rs`)

`front` → `modules` → `ffi` gate → `analyze` → `lower` → `backend`, one `Stage` each:

1. `front_with_mint` — `lexer::lex` feeds the `Parser`; parse-order `Mint` hands out `NodeId`s.
2. `require::expand` — module amalgamation.
3. `analysis::build_context_with_origins` — the `AnalysisContext`.
4. `shape::analyze_with_own_plan` — the shape analyzer + checker in one walk; the `Surface`'s `CompilePlan` selects the lane mix. Returns `ShapeFacts` and `own_facts::OwnFacts`.
5. `lower_stage` — `IrLowerer::new(&facts, &own_facts, surface)` lowers to `IrProgram`.
6. `backend_stage` — `generate_llvm_ir` renders the LLVM text.

## The ownership pipeline (the solver dataflow)

`src/shape/analyzer/mod.rs` wires the chain after the walk:

- `own_cfg::build_cfgs` — the ownership CFG (`PointId`/`PointKey`).
- `own_build::OwnInputs::gather` — the solve inputs (`OwnInputs`), fed by `index_call_callees_root` and `build_compiled_ret_effects` (the compiled-callee ret effects).
- `own_build::run` — the oracle: `solve_now` drives the `own_solve` fixpoint (`PointState`, `slots` over `SlotLane`); `own_derive` supplies the predicates (`still_housed_under`, `sweep_roots`).
- `own_build::reconcile` (with `param_seed_allocs`) folds the verdict into `own_facts::OwnFacts` (`CellClass`, `Step4Deferral`).
- Consumers: the lowerer (`IrLowerer::new` takes `own_facts`) and the `--dump-own` renderer (`own_facts::render_own`).

The compiled lane: on the auto surface the analyzer proves inline; a `--compile=compiled` run lowers callee bodies as compiled members whose call sites face the refusal walls (`checker/compiled_calls.rs`), fed by the interprocedural summaries (`ret_origin.rs`) and the call-site census (`infer.rs`). Refusals there are the published interface — see `GLOSSARY.md` for the walls and `laws.lua` for their laws.

## `src/` file map

Root:

| path | role |
|---|---|
| `src/lib.rs` | crate root: the module tree |
| `src/abi.rs` | re-exports the alm-abi ABI surface |
| `src/analysis.rs` | `AnalysisContext`: the shared analysis installation |
| `src/ast.rs` | the AST; parse-order `NodeId`/`Mint` minting |
| `src/cli.rs` | argument parsing (`HELP`, `Mode`, `Invocation`) |
| `src/debug.rs` | the `alm_dbgln!` trace sink |
| `src/diag.rs` | the `Diagnostic` type |
| `src/dump.rs` | the `--dump-*` renderers (shape and own facts) |
| `src/elaborate.rs` | front-end desugars (numeric-for, tuple assignment) |
| `src/lexer.rs` | the lexer (token stream) |
| `src/parser.rs` | the parser (AST + syntax diagnostics) |
| `src/pipeline.rs` | the stage pipeline (above) |
| `src/presets.rs` | named surface presets (div/dynamic/len/nil modes) |
| `src/require.rs` | require splicing (module amalgamation) |
| `src/source.rs` | `SourceFile`: source text and spans |
| `src/surface.rs` | `Surface`: compile-surface flags; `CompilePlan::of_surface` |
| `src/visit.rs` | the `Visitor` trait and walk helpers |

`src/backend/`:

| path | role |
|---|---|
| `src/backend/mod.rs` | `generate_llvm_ir`: module assembly |
| `src/backend/decls.rs` | the runtime symbol registry (`SymId`, `RT_ABI`) |
| `src/backend/table.rs` | table ops via the `ALM_TABLE_*` offsets |
| `src/backend/ops.rs` | arithmetic op emission (int/float register pairs) |
| `src/backend/seams.rs` | `SeamPlan`: single-site seam wiring |
| `src/backend/debug.rs` | debug metadata as text (`llvm_bytes`) |

`src/ir/`:

| path | role |
|---|---|
| `src/ir/mod.rs` | IR module tree |
| `src/ir/program.rs` | `IrProgram` / `BasicBlock` |
| `src/ir/instr.rs` | the instruction set |
| `src/ir/instr/bridges.rs` | `Instruction`-mint helpers |
| `src/ir/cell.rs` | typed cells (`CellTy`, `CellGet`) |
| `src/ir/reg.rs` | typed registers (`Reg<T>`) |
| `src/ir/render.rs` | IR → LLVM text rendering |

`src/lowerer/`:

| path | role |
|---|---|
| `src/lowerer/mod.rs` | `IrLowerer` state and `LowerError` |
| `src/lowerer/bridges.rs` | lowering-side mint helpers |
| `src/lowerer/collectors.rs` | AST collectors (consts, moved/mutated names) |
| `src/lowerer/impl_core.rs` | lowering core: keeps (`resolve_keeps`), variable accesses |
| `src/lowerer/impl_expr.rs` | expression lowering; call dispatch |
| `src/lowerer/impl_stmt.rs` | statement lowering |
| `src/lowerer/impl_compiled.rs` | compiled-body lowering; `FnIsolation` save/restore |
| `src/lowerer/impl_env.rs` | env surfaces (`note_fat_fn`, `mint_fat_join`) |
| `src/lowerer/impl_fact_reads.rs` | fact-driven reads at lowering sites |
| `src/lowerer/impl_guarded.rs` | the guarded bracket-read lowering |
| `src/lowerer/impl_layout_ffi.rs` | FFI layout lowering |
| `src/lowerer/impl_program.rs` | program lowering entry |

`src/shape/` (root):

| path | role |
|---|---|
| `src/shape/mod.rs` | shape module tree; re-exports the analyzer surface |
| `src/shape/core.rs` | the core lattice (`is_ghost`) |
| `src/shape/ty.rs` | `Ty`: the type lattice |
| `src/shape/facts.rs` | `ShapeFacts`: the facts surface the dumps render |
| `src/shape/helpers.rs` | shared shape helpers |

`src/shape/analyzer/`:

| path | role |
|---|---|
| `src/shape/analyzer/mod.rs` | analyzer state, merge, the walk/checker interleave; `analyze*` and the solver wiring |
| `src/shape/analyzer/walk.rs` | the walker: scopes, statement run, scope merges; ret-read faces |
| `src/shape/analyzer/infer.rs` | the inference run: cell reads, the call-site census, ghost mints |
| `src/shape/analyzer/lattice.rs` | the row lattice (`sites` / `site_elem` / `child_sites`) |
| `src/shape/analyzer/rows.rs` | row/gate planning: ghosts, housing, claims; `borrow_census_of` |
| `src/shape/analyzer/checks.rs` | analyzer checks |
| `src/shape/analyzer/constraints.rs` | lattice constraints (`UnknownStore`) |
| `src/shape/analyzer/exits.rs` | exit fates (`Fate`) |
| `src/shape/analyzer/fast_lane.rs` | the fast-lane analysis path (`LaneFrame`, `LaneSink`) |
| `src/shape/analyzer/functions.rs` | fn summaries and creation reads |
| `src/shape/analyzer/nil.rs` | nil-row handling (`NilKey`) |
| `src/shape/analyzer/omni.rs` | the `ALM_OMNI` observer (telemetry-free) |
| `src/shape/analyzer/pins.rs` | computed-op scalar gates (`Gate` records) |
| `src/shape/analyzer/rebind.rs` | rebind planning (`MixedPlan`) |
| `src/shape/analyzer/ret_origin.rs` | the return-origin classification (`RetSummary`, `HousingVia`) |
| `src/shape/analyzer/compile_marks.rs` | `CompileMarks`: compiled fns/calls/SCC |
| `src/shape/analyzer/own.rs` | the ownership arena and ids (`AllocId`, `CellId`, `PointId`/`PointKey`, `SlotLane`) |
| `src/shape/analyzer/own_cfg.rs` | the ownership CFG (`build_cfgs`) |
| `src/shape/analyzer/own_inputs.rs` | `OwnInputs`: the solve inputs (`gather`) |
| `src/shape/analyzer/own_build.rs` | the ownership oracle (`run`, `solve_now`, `reconcile`) |
| `src/shape/analyzer/own_solve.rs` | the solver: `PointState`, `slots`/`SlotVal` fixpoint |
| `src/shape/analyzer/own_derive.rs` | derived facts (`still_housed_under`, `sweep_roots`) |
| `src/shape/analyzer/own_facts.rs` | `OwnFacts` output (`CellClass`, `Step4Deferral`, `render_own`) |

`src/shape/analyzer/checker/`:

| path | role |
|---|---|
| `src/shape/analyzer/checker/mod.rs` | `CheckCtx`: the facts the checker reads |
| `src/shape/analyzer/checker/compiled_calls.rs` | compiled-call checking: the refusal walls, the `FrameBorrowProbe` |
| `src/shape/analyzer/checker/expand_call.rs` | call expansion; the mono-callee map |
| `src/shape/analyzer/checker/impl_closure_faces.rs` | closure env-face checking |
| `src/shape/analyzer/checker/impl_core.rs` | checker core (`resolve_fn_binding`) |
| `src/shape/analyzer/checker/impl_expr.rs` | expression checking |
| `src/shape/analyzer/checker/impl_expr_helpers.rs` | expression-check helpers |
| `src/shape/analyzer/checker/impl_fact_writers.rs` | checker-side fact writers |
| `src/shape/analyzer/checker/impl_ffi.rs` | FFI checking |
| `src/shape/analyzer/checker/impl_scopes.rs` | scope checking |
| `src/shape/analyzer/checker/impl_stmt.rs` | statement checking |
| `src/shape/analyzer/checker/type_helpers.rs` | shared type/key-spelling helpers |

## Maintenance

Files added, moved, or renamed update this map, `GLOSSARY.md`'s anchors, and the rules in `AGENTS.md` in the same commit. Refusal wording is a published interface (`refusal-wording-is-interface`).
