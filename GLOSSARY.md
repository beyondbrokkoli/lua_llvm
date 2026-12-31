# alm Glossary

Ground-truth vocabulary for the proof machine. Every entry was verified against
the tree at HEAD `80371bc`.
Anchors are **module path + symbol name** — never line numbers, which drift as
comments and renames land.

Maintenance: a phase that renames or moves an anchored path/symbol updates this
file in the same commit. Refusal wording is a published
interface (`refusal-wording-is-interface`): this glossary quotes wall wording,
never edits it.

## Domains at a glance

| domain | home files | vocabulary |
|---|---|---|
| row/gate lattice | `src/shape/analyzer/rows.rs`, `src/shape/analyzer/lattice.rs` | ghost, grain, peel, site, claim, detached, housing |
| ownership solver | `src/shape/analyzer/own*.rs` | AllocId, PointId/PointKey, SlotLane/SlotVal, fixpoint, Defer |
| return channel | `src/shape/analyzer/ret_origin.rs`, `src/shape/analyzer/functions.rs` | RetSummary, HousingVia, ret-read face, grounding |
| IR value cells | `src/ir/cell.rs`, `crates/alm-abi` | CellTy, CellGet, the Any cell word |
| refusal walls | `src/shape/analyzer/checker/compiled_calls.rs`, `src/shape/analyzer/checker/impl_stmt.rs`, `src/lowerer/*` | W1, W2, W3, W4, W6p, W7, Gp, postbody, R6, R3, RC2 |

## ghost, and the three ghost mints

A **ghost** is a lattice identity — a synthetic id in site-space (a `usize`),
disjoint from the ownership solver's `SlotLane`/`SlotVal` slots — minted when
the walk must
name a row whose real sites it cannot (yet) see; a ghost answers through its
mint's `bases` (`lattice.ghost_mints`), and `is_ghost`
(`src/shape/core.rs`) is the predicate separating ghost ids from real site ids.
`borrow_census_of` (`src/shape/analyzer/rows.rs`) buckets borrowers by
`GhostKey` — a `None` key is the dynamic-key wildcard (LAW:
`borrow-census-none-key-wildcard`).

| mint | anchor (path — symbol) | what it models |
|---|---|---|
| param-cell ghost | `src/shape/analyzer/rows.rs` — `param_cell_ghost` | the cell of a FORWARDED (non-stored) param: the identity the claim machinery uses to name the param's cell across the frame boundary. Bases empty, key `None` |
| read-site ghost | `src/shape/analyzer/infer.rs` — `infer_cell_read` | a row-read expr node whose row the real sites cannot name yet (`lattice.row_ghosts`); records its origin site (`lattice.row_ghost_origins`) and the mint's bases (non-root sites) plus key |
| ret-read fiction mint | `src/shape/analyzer/infer.rs` — `infer_expr` (the ret-read region), `ret_read_ghosts` | the row a pure-passthrough call's result answers through, keyed `(call expr, pos, key)`; grounds only when the bases reach REAL sites (the all-ghost bases gate skips), else the minted ghost would present a result as a row the lattice cannot see |

The **fiction mint / fiction read** is that third face: `fiction_ty`
(`infer.rs`) folds the read's type when no real row exists
(`analyzer/mod.rs`'s `call_passthrough_sites` doc names the mint). `walk.rs` —
`ret_read_slot_key` keeps the fiction ghost's key int-keyed: `RetReadKey`
widened to `Int`/`Str`/`Dyn`, but string and dynamic keys mint key-`None`
ghosts.

## Lattice terms

**grain** — a mint's provenance class deciding how a read through it types.
A keyed mint is ROW-grain (the elem is the base's element); a key-`None` mint is
TABLE-grain ONLY when it is a param-cell ghost (the elem is the base's FULL
element — the canonical param-cell read typing). A dynamic-key row read ALSO
mints `key: None` but stays ROW-grain; `is_param_cell_ghost` (`rows.rs`) is the
only sound discriminator. Anchor: `rows.rs` — `ghost_row_elem`,
`ghost_row_elem_seen`.

**peel** — stepping element layers off a table type. The inductive peel
(`rows.rs` — `ghost_row_elem_seen`): a row-grain ghost reading through a
TABLE-grain ghost base peels ONE level off the base's full elem (without it, a
read-through typed `Tbl(Int)` over a runtime `Int` and the repr law ICEd the
lowerer — the H1 face). The checker peels N layers with `peel_elem_ty`
(`src/shape/analyzer/checker/compiled_calls.rs`).

**detached** — borrower ghosts detached before a displacement spares them:
`lattice.detached_ghosts`, gated by `may_release_detached` (`rows.rs`).

**claim** — the machinery naming a displaced row's keys across the frame
boundary: `claim_only_param_ghosts_of`, `mark_claimed` ->
`lattice.claimed_ghosts` (`rows.rs`); the W1 gate reads `claim_covers_param`
(`infer.rs`). Claim faces are named in the W1 law statement
(`W1-param-store-refusal`) and `borrow-census-none-key-wildcard`.

**housing** — the one place a row is housed: "one row has exactly one housing"
(`rows.rs` — `check_row_housing`), reached via `row_links_closure`. Cross-frame
face: `RetClass::HousingVia` (`ret_origin.rs`) and W3's pinned wording (below).

**keep** — a borrower registration the lowerer resolves into release guards:
`resolve_keeps` (`src/lowerer/impl_core.rs`), the `Keep` type
(`src/shape/facts.rs`). A keep whose borrower lives in the caller's scopes
refuses at the backstop (RC2, below).

**sever** — a captured binding severed from its definer: `capture_severed`,
`capture_severed_all` (`src/shape/analyzer/functions.rs`), carried on the
checker snapshot (`src/shape/analyzer/checker/mod.rs`). The compiled wall reads
"captures the severed binding — the sever's poison and the compiled env drain
disagree across frames" (`checker/compiled_calls.rs`). Enforced by W6p (case
`cap_call_init_sever`); the `cap_rebind_root_two_readers` allowlist entry pins
the same wording (see Allowlist ledger note).

## Return channel

**ret summary** — `enum RetSummary` (`src/shape/analyzer/ret_origin.rs`):
`FreshOwned { contaminated }`, `LocalHousingTransfer`,
`ParamRow { displaced, params }`. The interprocedural return contract; summaries
widen monotonically (LAW: `census-lifecycle-monotone`).

**ret-read face** — the summary-side record of which param rows a fn's body
reads and what its returns answer through: `fn_ret_reads`,
`fn_ret_read_impure`, `fn_ret_read_keys` (with `enum RetReadKey`),
`ret_read_ghosts` (`src/shape/analyzer/mod.rs`); maintained by
`functions.rs` (e.g. `fn_ret_read_impure` inserts).

**grounding** — which real sites a summary's params ground in: the RetSummary
fixpoint currency carries "the param indices a param-row summary is attached
to, and whether a FreshOwned summary's returned housings absorbed param-derived
rows" (`ret_origin.rs`).

## Ownership solver

**fixpoint** — the ownership solver's round loop to convergence (`own_build.rs`:
"the ownership solver's round loop did not converge (round {round})"); the
ret-origin solver runs its own fixpoint (`ret_origin.rs`).

**Defer** — `Step4Deferral` (`src/shape/analyzer/own_facts.rs`), the Step4
fact-output deferral record.

**SlotLane / SlotVal** — the solver's borrow granularity: `own.rs` exports
`SlotLane`; `own_solve.rs` holds `slots: BTreeMap<(AllocId, SlotLane), SlotVal>`.
`CompiledRetEffect::all_lanes` (`own_build.rs`) marks a read-key set a single
`SlotLane` cannot represent (mixed int/string keys) — the oracle then borrows
every slot of the argument's allocs (lane-agnostic over-approximation).

## Disambiguations

**site vs cell vs slot**

| term | domain | anchor |
|---|---|---|
| site | row/gate lattice | `lattice.rs` — `sites` / `site_elem` / `child_sites` |
| cell | IR/ABI value word | `src/ir/cell.rs` — `CellTy`, `CellGet`; ABI law `AB-cell-tag-space` |
| slot | ownership solver | `own_solve.rs` — `slots`, `SlotVal`, `Slot`; `own.rs` — `SlotLane` |

**lane**

| sense | anchor |
|---|---|
| `SlotLane` | ownership-solver lane tag (`own.rs`, used in `own_solve.rs` slot keys) |
| fast lane | the fast-lane analysis path (`src/shape/analyzer/fast_lane.rs` — `LaneFrame`, `LaneSink`) |
| auto lane | the default surface's inline-instance analysis (own_build.rs: "the auto lane's inline instance"; test.lua compile-diff: "twin = --compile=compiled on the default surface") |
| compiled lane | the compiled twin (`--compile=compiled`) whose call sites face the W walls (`checker/compiled_calls.rs`) |
| `all_lanes` | `CompiledRetEffect::all_lanes` (`own_build.rs`) — a lane-agnostic borrow flag, NOT a lane tag |
| guarded read | not a lane: the guarded bracket-read lowering (`src/lowerer/impl_guarded.rs` — `lower_guarded_read`, `GuardedConsumer`) |

## Refusal walls (published interface)

The catalog (`laws.lua`) enumerates exactly these walls: W1, W2, W3, W4, W6p,
W7, Gp, postbody, R6, R3, RC2.

| wall | law id | implementation | pinned wording |
|---|---|---|---|
| W1 param-store | `W1-param-store-refusal` | `checker/compiled_calls.rs` — `w1_refusal`, `w1_divergent_wall`, `w1_lift_candidate` | "stores into its parameter" |
| W2 captured-store | `W2-captured-store-refusal` | `checker/compiled_calls.rs` (the FrameBorrowProbe wall) | "stores a fresh row into the captured table" / alias face "stores through the borrowed row" |
| W7 frame-borrow | `W7-frame-borrow-refusal` | `checker/impl_stmt.rs` | "while a local of this frame still borrows the row it held" / "is stored over" |
| R6 env-borrowed return | `R6-env-borrowed-return-refusal` | `checker/impl_stmt.rs` — `note_env_borrowed_table` | "is an env-borrowed table" |
| W3 caller-housing | `W3-caller-housing-refusal` | `checker/compiled_calls.rs` | "the table's housing lives in the caller's frame" |
| Gp shared-capture | `Gp-shared-capture-refusal` | `checker/compiled_calls.rs` | "is shared by 2 compiled fns" / "is shared by %d+ compiled fns" |
| W6p call-init capture | `W6p-call-init-capture-refusal` | `checker/compiled_calls.rs` | "captures the call-initialized binding" |
| W4 park | `W4-park-refusal` | `checker/compiled_calls.rs` | "into a table slot" / "into a record field" |
| postbody closure-return | `postbody-closure-return-refusal` | `checker/compiled_calls.rs` | "'<name>' returns a closure" |
| R3 compiled env ABI | `R3-compiled-env-abi` | `lowerer/impl_compiled.rs` + `lowerer/impl_env.rs` (`note_fat_fn`, `load_null`) | CONTRACT (no refusal wording) |
| RC2 keep backstop | `RC2-cross-frame-keep-refusal` | `lowerer/impl_core.rs` — `resolve_keeps` | "outside its frame" |

## Facts & dump note

**pierce** — THIN: depth terminology only. `src/shape/facts.rs` walks
`for _pierce in 2..=depth`; `src/dump.rs` renders
`site {base} ({name}, pierce {depth})`.

## Allowlist

An **allowlist entry** is a case -> pattern pair in test.lua's
`COMPILE_DIFF_ALLOWED`: the compiled twin refuses where the auto
surface accepts, and the entry must name its wall's own wording (LAW:
`refusal-wording-is-interface`). `law_check.lua` validates pattern EQUALITY at
load and audits that every entry is claimed by a law.

Ledger note: the entry
`cap_rebind_root_two_readers = "captures the severed binding"` is currently
unclaimed by any law — only law_check.lua's unclaimed-entries audit covers it.
