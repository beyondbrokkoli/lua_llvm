# alm — Inhaltsverzeichnis

Gesetze: `laws.lua` · Prüfung: `lua law_check.lua` (`--facts` führt die Trigger aus) · Rust-Audit: `tests/law_catalog.rs` (in jedem `cargo test`) · schnelle Bahn: `alm_fast.lua`
Handbuch (Stand vor der Kommentar-Reduktion): `docs/VERIFICATION_MANUAL.txt`

## Kommentar-Reduktion `b9d52b1` — eine Zeile je Datei

### crates/alm-rt

- `crates/alm-rt/async/alm_async.c` — der async-Kern: submit/resume, die Cross-Kind-Spawn-Grenze · laws: RT-async-cross-kind-refusal
- `crates/alm-rt/src/rt/table.rs` — der Tabellenkern: 64-Byte-Header, Quarantäne + Released-Row-Fatal, skey-Lesewege und der String-Map-Fallenpfad · laws: RT-quarantine-refuse-released-row, RT-skey-trap-twin, AB-table-64-byte

### src

- `src/analysis.rs` — `AnalysisContext`: die gemeinsame Analyse-Installation
- `src/ast.rs` — der AST; `NodeId`-Mint (Parse-Reihenfolge, Provenienz-Zensus) · laws: NodeId-not-a-coordinate
- `src/backend/debug.rs` — Debug-Metadaten als Text (`llvm_bytes`, die DI-Zeilen, die die Locks normalisieren)
- `src/backend/mod.rs` — `generate_llvm_ir`: der Modulzusammensetzungs-Eingang
- `src/backend/ops.rs` — arithmetische Op-Emission (int/float-Registerpaare)
- `src/backend/seams.rs` — `SeamPlan`: die Single-Site-Seam-Verkabelung
- `src/backend/table.rs` — Tabellen-Ops über die `ALM_TABLE_*`-Offsets · laws: AB-table-64-byte
- `src/cli.rs` — Argumentparsen, `HELP`, `Invocation`/`Mode`
- `src/dump.rs` — die `--dump-*`-Renderer (tokens/ast/shape/own), Fakten nach Quellzeile geordnet · laws: NodeId-not-a-coordinate, dump-determinism
- `src/elaborate.rs` — Front-End-Ausarbeitung (desugar numeric-for u. a.)
- `src/ir/instr.rs` — der IR-Befehlssatz (`Terminator`, …)
- `src/ir/instr/bridges.rs` — die einzige `Instruction(`-Mint (das Siegel)
- `src/ir/program.rs` — `IrProgram`/`BasicBlock`-Strukturen
- `src/ir/render.rs` — IR → LLVM-Textrendering
- `src/lexer.rs` — der Lexer (Strings, `hex_float`, Tokenstrom)
- `src/lowerer/bridges.rs` — Lowerer-seitige Instruction-Mint-Helfer
- `src/lowerer/impl_compiled.rs` — Compiled-Body-Lowering; `FnIsolation` save/restore · laws: FnIsolation-take-restore, call-fns-never-the-witness, R3-compiled-env-abi
- `src/lowerer/impl_core.rs` — Lowerer-Kern: Keeps, `resolve_keeps`, Variablenzugriffe · laws: RC2-cross-frame-keep-refusal
- `src/lowerer/impl_env.rs` — Env-Flächen: `note_fat_fn`, `mint_fat_join`, Null-Env-Wörter · laws: R3-compiled-env-abi
- `src/lowerer/impl_expr.rs` — Expression-Lowering; Compiled/Divergent-Call-Dispatch · laws: call-fns-never-the-witness
- `src/lowerer/impl_program.rs` — Programm-Lowering
- `src/lowerer/impl_stmt.rs` — Statement-Lowering; Env-borrowed Tables, Displacement-Planung · laws: W7-frame-borrow-refusal, R6-env-borrowed-return-refusal
- `src/lowerer/mod.rs` — der Lowerer-Zustand und `LowerError`
- `src/pipeline.rs` — die Stufenpipeline: front → analyze → compile_to_llvm
- `src/require.rs` — Require-Splicen (Modul-Expansion)
- `src/shape/analyzer/checker/compiled_calls.rs` — Compiled-Call-Prüfung: die W1/W2/W3/W4/W6/W7-Wände, die Census-Trefferregel · laws: W1-param-store-refusal, W2-captured-store-refusal, W7-frame-borrow-refusal, W3-caller-housing-refusal, W4-park-refusal, W6p-call-init-capture-refusal, Gp-shared-capture-refusal, postbody-closure-return-refusal, census-lifecycle-monotone, borrow-census-none-key-wildcard, call-fns-never-the-witness
- `src/shape/analyzer/checker/expand_call.rs` — Call-Expansion; die Mono-Callee-Map
- `src/shape/analyzer/checker/impl_closure_faces.rs` — Closure-Env-Face-Prüfung
- `src/shape/analyzer/checker/impl_core.rs` — Checker-Kern: `resolve_fn_binding`-Tiergang, Root-Homes
- `src/shape/analyzer/checker/impl_expr.rs` — Expression-Prüfung
- `src/shape/analyzer/checker/impl_scopes.rs` — Scope-Prüfung
- `src/shape/analyzer/checker/impl_stmt.rs` — Statement-Prüfung; Env-borrowed-Table-Refusals · laws: R6-env-borrowed-return-refusal, W7-frame-borrow-refusal
- `src/shape/analyzer/checker/mod.rs` — `CheckCtx`: die Fakten, die der Checker liest (die Census-Maps fahren hier mit)
- `src/shape/analyzer/compile_marks.rs` — `CompileMarks`: compiled fns/calls/SCC
- `src/shape/analyzer/constraints.rs` — Gitterbedingungen (`UnknownStore`)
- `src/shape/analyzer/exits.rs` — Exit-Schicksale (`Fate`)
- `src/shape/analyzer/fast_lane.rs` — der Fast-Lane-Analysepfad (`LaneFrame`)
- `src/shape/analyzer/functions.rs` — Fn-Summaries und Creation-Reads
- `src/shape/analyzer/infer.rs` — der Inferenz-Lauf; die Census-Aufzeichnungsstelle · laws: census-lifecycle-monotone
- `src/shape/analyzer/mod.rs` — Analysator-Kern: Zustand, Merge, `ShapeError`, das Checker-Interleave · laws: census-lifecycle-monotone
- `src/shape/analyzer/omni.rs` — der omni-Watcher: env-gegate Telemetrie, nur beobachtend · laws: omni-observer-telemetry-free
- `src/shape/analyzer/own.rs` — das Ownership-Gitter (`AllocId`)
- `src/shape/analyzer/own_build.rs` — Ownership-Aufbau: Pending-Posten, `solve_now`
- `src/shape/analyzer/own_cfg.rs` — die Ownership-CFG (`PointId`/`PointKey`)
- `src/shape/analyzer/own_derive.rs` — abgeleitete Ownership-Fakten; das All-Paths-Barrier-Prädikat
- `src/shape/analyzer/own_facts.rs` — Ownership-Faktenausgang (`Step4Deferral`, `render_own`)
- `src/shape/analyzer/own_inputs.rs` — `OwnInputs`: die Lösungseingaben
- `src/shape/analyzer/own_solve.rs` — der Ownership-Löser (`PointState`)
- `src/shape/analyzer/rebind.rs` — Rebind-Planung (`MixedPlan`, `arm_keeps_union`)
- `src/shape/analyzer/rows.rs` — Row/Gate-Planung; `borrow_census_of` · laws: borrow-census-none-key-wildcard
- `src/shape/analyzer/walk.rs` — der Walker: Scopes, Statement-Lauf, Scope-Merges
- `src/shape/facts.rs` — `ShapeFacts`: die Faktenfläche, die die Dumps rendern · laws: call-fns-never-the-witness
- `src/shape/ty.rs` — `Ty`: die Typgitter
- `src/surface.rs` — Surface-Flags und Presets
