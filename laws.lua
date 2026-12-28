-- laws.lua — the alm law catalog (proof of concept)
-- ============================================================
-- NOT part of the repo. Prototype produced by the law-catalog delegation;
-- lives outside the working tree on purpose (the tree is mid-gated-change).
--
-- What this file is: the declarative, machine-checkable home for alm's
-- load-bearing invariants. Each law is a typed record (the DiagKind
-- analogue: kind ∈ LAW | ANTI-PATTERN | CONTRACT | REFUSAL-LAW | RESIDUAL)
-- whose `enforced_by` field names the EXACT harness trigger that fires when
-- the law is violated. `law_check.lua` (beside this file) validates the
-- schema and resolves every trigger against the real harness.
--
-- Ground rules, honored by every entry below:
--   * A law of kind REFUSAL-LAW *links* to a corpus trigger (a
--     COMPILE_DIFF_ALLOWED entry, a .want refuse pin, an EXPECT_BUILD_FAIL
--     pin); it never re-implements the refusal.
--   * Structural laws whose home IS the catalog (telemetry-free rules, ABI
--     rules, lifecycle contracts, anti-patterns) cite the census / pin
--     suite / hygiene check that would notice a violation.
--   * A pattern never names a catch-all: it names its wall's own wording
--     (test.lua's own allowlist law), and law_check requires EQUALITY with
--     the entry in test.lua's COMPILE_DIFF_ALLOWED table.
--   * `anchors` are rot canaries, not enforcement: code text that must
--     still exist for the law's statement to still be about reality.
--     Dead anchor => the law is ROTTED and must be re-derived.
--
-- Trigger vocabulary (one key per enforced_by entry):
--   case         = { name=, pin=, pattern= }   -- cases/<name>.lua pin (conf.lua parse_pins grammar)
--   want         = { name=, directive=, pattern= } -- want_cases/<name>.want directive
--   compile_diff = { case=, pattern= }         -- test.lua COMPILE_DIFF_ALLOWED[case] == pattern (exact)
--   dialect_law  = { id= }                     -- test.lua CATALOG entry id
--   pin          = { suite=, mentions= }       -- tests/<suite>.rs exists (and contains `mentions` when given)
--   census       = { file=, suite= }           -- tests/census/<file> + checking suite names it
--   lock         = { case= }                   -- lock/<case>.ll exists (gitignored store; SKIP on fresh clone)
--   golden       = { store=, path= }           -- tests/goldens/<store>/<path>
--   hygiene      = { check=, documented_in=, doc_needle= } -- procedural law;
--                                              -- the checker reports observed state
--
-- A refusal law may declare `diag = "<DiagKind variant>"` — the
-- diagnostic class its wall renders as. The Rust audit
-- (tests/law_catalog.rs) derives the legal vocabulary from
-- src/diag.rs itself, so the catalog cannot name a diagnostic class
-- the compiler doesn't have.
--
-- Status: active | residual | rotted. A residual law is kept on record
-- after its wall lifted (see `residual-zero-render-absent` for the shape).

local M = {}

M.meta = {
  name = "alm law catalog",
  version = "0.1 (PoC)",
  -- every path below is relative to the repo root
  scope_note = "paths are repo-relative; law_check.lua resolves them read-only",
}

M.kinds = { "LAW", "ANTI-PATTERN", "CONTRACT", "REFUSAL-LAW", "RESIDUAL" }
M.statuses = { "active", "residual", "rotted" }

M.laws = {

  -- ================================================================
  -- Section D — sealed runtime/ABI
  -- ================================================================

  {
    id = "D5-crates-frozen",
    kind = "CONTRACT",
    scope = { "crates/", "README.md", "test.lua" },
    statement =
      "crates/ (alm-rt, alm-abi, alm-driver) is sealed: `git diff --stat -- crates/` " ..
      "stays empty unless an explicit runtime/ABI change is intended.",
    rationale =
      "The runtime is the ABI floor every differential lane and lock stands on: a silent " ..
      "crates/ edit desyncs the compiler from the locked runtime behavior and invalidates " ..
      "System B's twin grading. test.lua enforces the adjacent half mechanically: it " ..
      "refuses to run when crates/ is newer than the resolved binary / linked runtime.",
    enforced_by = {
      -- HONESTY NOTE (verified 2026-12-28): D5 is NOT automated. run.lua's
      -- "hygiene" legs are fmt/clippy/test/miri; no leg diffs crates/.
      -- The trigger below is procedural: documented in the README and
      -- observed by law_check (which runs the read-only git diff itself
      -- and reports the current state rather than pretending a gate exists).
      { hygiene = { check = "git diff --stat -- crates/",
                    documented_in = "docs/VERIFICATION_MANUAL.txt",
                    doc_needle = "git diff --stat -- crates/" } },
      -- the automated adjacent hook: the binary freshness gate
      { pin = { suite = "test.lua",
                mentions = "src crates/alm-driver crates/alm-abi Cargo.toml Cargo.lock" } },
    },
    anchors = {
      { file = "test.lua", needle = "crates/alm-rt is newer than" },
    },
    status = "active",
  },

  {
    id = "R3-compiled-env-abi",
    kind = "CONTRACT",
    scope = { "src/lowerer/impl_compiled.rs", "src/lowerer/impl_env.rs" },
    statement =
      "A compiled fn's env word is a null word at entry (bridges::load_null); a fat " ..
      "closure value is the pair {fn_word, env_word} where note_fat_fn maps env->fn " ..
      "and the two words are distinct registers — never note_fat_fn(x, x).",
    rationale =
      "The compiled calling convention hands each fn its env in a dedicated word; " ..
      "closure-set values ride the fat pair (fn word in the ptr register, env word " ..
      "null until housed). Collapsing the two words would make fat_fn_of resolve a " ..
      "fn word to itself and dispatch through the wrong register class.",
    enforced_by = {
      { pin = { suite = "tests/f6b_fat_closure_pins.rs",
                mentions = "null env word" } },
      -- the IR face is byte-locked: any env-ABI drift drifts a lock
      { pin = { suite = "tests/ll_locks.rs", mentions = "lock" } },
    },
    anchors = {
      { file = "src/lowerer/impl_compiled.rs", needle = "an.note_fat_fn(null_env, p_reg)" },
      { file = "src/lowerer/impl_env.rs", needle = "pub(super) fn note_fat_fn" },
      { file = "src/lowerer/impl_env.rs", needle = "bridges::load_null" },
    },
    status = "active",
  },

  -- ================================================================
  -- Section F7 — the compiled-frame ownership walls (refusal laws)
  -- Each entry below links to REAL COMPILE_DIFF_ALLOWED entries
  -- (test.lua:2228-2369); law_check verifies pattern EQUALITY.
  -- ================================================================

  {
    id = "W1-param-store-refusal",
    kind = "REFUSAL-LAW",
    diag = "Type",
    scope = { "src/shape/analyzer/checker/compiled_calls.rs", "tests/f7_w1_summary_pins.rs" },
    statement =
      "A compiled fn storing rows through a table parameter whose argument is not a " ..
      "locally constructed table refuses: 'the compiled fn '<name>' stores into its " ..
      "parameter '<p>'' (the W1 expand_compiled_call call-site wall).",
    rationale =
      "The displaced rows are the caller's; the displacement verdicts are " ..
      "per-inline-instance and a compiled frame cannot answer them without " ..
      "interprocedural ownership summaries. The wording is a published interface: " ..
      "f7_w1_summary_pins.rs keeps 'stores into its parameter' in the message " ..
      "explicitly so the allowlist entries stay valid.",
    enforced_by = {
      { compile_diff = { case = "param_displace_double_store",
                         pattern = "stores into its parameter" } },
      { compile_diff = { case = "f1_arm_gated_repro",
                         pattern = "stores into its parameter" } },
      { compile_diff = { case = "fn_read_panic",
                         pattern = "stores into its parameter" } },
      { pin = { suite = "tests/f7_w1_summary_pins.rs",
                mentions = "stores into its parameter" } },
    },
    anchors = {
      { file = "src/shape/analyzer/checker/compiled_calls.rs", needle = "fn w1_refusal" },
      { file = "src/shape/analyzer/checker/compiled_calls.rs", needle = "stores into its parameter" },
    },
    status = "active",
  },

  {
    id = "W2-captured-store-refusal",
    kind = "REFUSAL-LAW",
    diag = "Type",
    scope = { "src/shape/analyzer/checker/compiled_calls.rs" },
    statement =
      "A fresh row stored into a caller-owned capture (or its alias) refuses: " ..
      "'stores a fresh row into the captured table' (the W2 FrameBorrowProbe wall: " ..
      "the displaced row's owner lives in the caller's frame).",
    rationale =
      "The caller's frame owns the occupant the store would displace; the compiled " ..
      "frame cannot spare it. Row-alias face ('stores through the borrowed row') " ..
      "is the same wall through a row read.",
    enforced_by = {
      { compile_diff = { case = "captured_store_through_borrower",
                         pattern = "stores a fresh row into the captured table" } },
      { compile_diff = { case = "closure_store_double_call",
                         pattern = "stores a fresh row into the captured table" } },
      { compile_diff = { case = "alias_base_upval_descendant_arg_store",
                         pattern = "stores through the borrowed row" } },
    },
    anchors = {
      { file = "src/shape/analyzer/checker/compiled_calls.rs",
        needle = "stores a fresh row into the" },
    },
    status = "active",
  },

  {
    id = "W7-frame-borrow-refusal",
    kind = "REFUSAL-LAW",
    diag = "Type",
    scope = { "src/shape/analyzer/checker/impl_stmt.rs", "src/shape/analyzer/checker/compiled_calls.rs" },
    statement =
      "A store over a slot a live local still borrows refuses: 'while a local of " ..
      "this frame still borrows the row it held' (cross-frame face) / 'while a local " ..
      "of this frame still borrows' (in-body face) — the keep verdict is " ..
      "per-inline-instance.",
    rationale =
      "The W7 displacement wall: two owning bindings aliasing one row is the " ..
      "rc-134 double-free class; the keep verdict cannot be shared across inline " ..
      "instances of the same body.",
    enforced_by = {
      { compile_diff = { case = "alias_base_param_nested_closure",
                         pattern = "while a local of this frame still borrows the row it held" } },
      { compile_diff = { case = "callee_swap_idiom",
                         pattern = "while a local of this frame still borrows" } },
      { compile_diff = { case = "pd_cond_rebind_false",
                         pattern = "is stored over while a local of this frame" } },
    },
    anchors = {
      { file = "src/shape/analyzer/checker/impl_stmt.rs",
        needle = "while a local of this frame still borrows" },
      { file = "src/shape/analyzer/checker/impl_stmt.rs", needle = "is stored over" },
    },
    status = "active",
  },

  {
    id = "R6-env-borrowed-return-refusal",
    kind = "REFUSAL-LAW",
    diag = "Type",
    scope = { "src/shape/analyzer/checker/impl_stmt.rs" },
    statement =
      "A compiled fn cannot return (or alias-return) an env-borrowed table: the " ..
      "refusal names 'is an env-borrowed table' (checker/impl_stmt.rs " ..
      "note_env_borrowed_table; the allowlist entry matches it unanchored because " ..
      "the checker's secondary recovery diagnostic sits above the wall's own line).",
    rationale =
      "The env housing would cross the compiled frame (F7 Ruling 6). The full-stderr " ..
      "unanchored match exists precisely because a clean refusal may carry the " ..
      "recovery diagnostic first — the law must be matchable wherever it sits.",
    enforced_by = {
      { compile_diff = { case = "captured_owner_rebound",
                         pattern = "is an env%-borrowed table" } },
    },
    anchors = {
      { file = "src/shape/analyzer/checker/impl_stmt.rs", needle = "is an env-borrowed table" },
      { file = "src/shape/analyzer/checker/impl_stmt.rs", needle = "note_env_borrowed_table" },
    },
    status = "active",
  },

  {
    id = "W3-caller-housing-refusal",
    kind = "REFUSAL-LAW",
    diag = "Type",
    scope = { "src/shape/analyzer/checker/compiled_calls.rs" },
    statement =
      "A compiled fn releasing (rebinding nil through) a table whose housing lives " ..
      "in the caller's frame refuses: 'the table's housing lives in the caller's frame'.",
    rationale =
      "W3: the release decision belongs to the frame that owns the housing; a " ..
      "compiled callee releasing a caller-housed table frees a row the caller's " ..
      "scope-exit sweep still owns.",
    enforced_by = {
      { compile_diff = { case = "nil_through_closure_owner",
                         pattern = "the table's housing lives in the caller's frame" } },
      { compile_diff = { case = "alias_base_upval_nested_rebind_nil_do",
                         pattern = "the table's housing lives in the caller's frame" } },
    },
    anchors = {
      { file = "src/shape/analyzer/checker/compiled_calls.rs",
        needle = "housing lives in the caller's frame" },
    },
    status = "active",
  },

  {
    id = "Gp-shared-capture-refusal",
    kind = "REFUSAL-LAW",
    diag = "Type",
    scope = { "src/shape/analyzer/checker/compiled_calls.rs" },
    statement =
      "A binding captured by two or more compiled fns refuses for the compiled " ..
      "frame: 'is shared by 2 compiled fns' (exact count) / 'is shared by %d+ " ..
      "compiled fns' (the census-counted face) — each env mints its own box and " ..
      "the box's death law is per-inline-instance.",
    rationale =
      "G': the bind-time reach counts field-called inner closures via the marking " ..
      "collector's parent map; a shared box would give two frames one death verdict.",
    enforced_by = {
      { compile_diff = { case = "cap_rebind_closure_cell",
                         pattern = "is shared by 2 compiled fns" } },
      { compile_diff = { case = "captured_two_closures",
                         pattern = "is shared by %d+ compiled fns" } },
    },
    anchors = {
      { file = "src/shape/analyzer/checker/compiled_calls.rs", needle = "is shared by" },
    },
    status = "active",
  },

  {
    id = "W6p-call-init-capture-refusal",
    kind = "REFUSAL-LAW",
    diag = "Type",
    scope = { "src/shape/analyzer/checker/compiled_calls.rs" },
    statement =
      "A compiled fn capturing a call-initialized binding refuses: 'captures the " ..
      "call-initialized binding' — the capture's cell borrows the call's return " ..
      "and the env-drain contract is per-creation.",
    rationale =
      "W6': the capture channel would tie the cell's lifetime to one inline " ..
      "instance of the call while the binding outlives it.",
    enforced_by = {
      { compile_diff = { case = "alias_base_upval_call_through_factory",
                         pattern = "captures the call%-initialized binding" } },
      { compile_diff = { case = "cap_call_init_sever",
                         pattern = "captures the call%-initialized binding" } },
    },
    anchors = {
      { file = "src/shape/analyzer/checker/compiled_calls.rs", needle = "captures the call" },
    },
    status = "active",
  },

  {
    id = "RC2-cross-frame-keep-refusal",
    kind = "REFUSAL-LAW",
    diag = "Lifetime",
    scope = { "src/lowerer/impl_core.rs" },
    statement =
      "A keep whose borrower lives in the caller's scopes refuses at the backstop: " ..
      "'outside its frame' (the lowerer resolve_keeps RC-2 backstop — the " ..
      "cross-frame keep a compiled body cannot resolve).",
    rationale =
      "The keep machinery is frame-local by construction; a keep that would reach " ..
      "into the caller's scope is the compiled face of the p5c interproc move law.",
    enforced_by = {
      { compile_diff = { case = "nil_through_closure_rebind",
                         pattern = "outside its frame" } },
      { compile_diff = { case = "alias_base_upval_rebound_local",
                         pattern = "outside its frame" } },
    },
    anchors = {
      { file = "src/lowerer/impl_core.rs", needle = "a compiled fn's keep names" },
    },
    status = "active",
  },

  {
    id = "W4-park-refusal",
    kind = "REFUSAL-LAW",
    diag = "Type",
    scope = { "src/shape/analyzer/checker/compiled_calls.rs" },
    statement =
      "Parking a frame table into a slot (or record field) whose owner stays in the " ..
      "caller's frame refuses: 'into a table slot' / 'into a record field' — the " ..
      "p5c interproc move law's compiled face.",
    rationale =
      "W4: the moved row's owner outlives the callee; the compiled exit sweep " ..
      "cannot spare it.",
    enforced_by = {
      { compile_diff = { case = "p5c_noread_accept",
                         pattern = "into a table slot" } },
      { compile_diff = { case = "e5_base_subtree_borrower",
                         pattern = "into a record field" } },
    },
    anchors = {
      { file = "src/shape/analyzer/checker/compiled_calls.rs", needle = "into a table slot" },
      { file = "src/shape/analyzer/checker/compiled_calls.rs", needle = "into a record field" },
    },
    status = "active",
  },

  {
    id = "postbody-closure-return-refusal",
    kind = "REFUSAL-LAW",
    diag = "Type",
    scope = { "src/shape/analyzer/checker/compiled_calls.rs" },
    statement =
      "A compiled fn returning a capturing closure refuses: ''<name>' returns a " ..
      "closure' — the callee's env housing would cross the frame (F7 Ruling 3, the " ..
      "post-body return guard).",
    rationale =
      "The returned closure's env is minted in the callee's frame; handing it to " ..
      "the caller would strand the housing the compiled exit sweep owns.",
    enforced_by = {
      { compile_diff = { case = "alias_base_upval_factory_multi_instance",
                         pattern = "'make' returns a closure" } },
      { compile_diff = { case = "temp_arg_factory_capture",
                         pattern = "'make' returns a closure" } },
    },
    anchors = {
      { file = "src/shape/analyzer/checker/compiled_calls.rs", needle = "returns a closure" },
    },
    status = "active",
  },

  -- ================================================================
  -- Section F7/W1 — analyzer-internal contracts
  -- ================================================================

  {
    id = "census-lifecycle-monotone",
    kind = "CONTRACT",
    scope = { "src/shape/analyzer/infer.rs", "src/shape/analyzer/mod.rs" },
    statement =
      "call_site_borrows / transitive_call_site_borrows / call_site_borrow_census " ..
      "are recorded only at top-level call sites (the fn_walk.is_empty() && " ..
      "loop_scope_entries.is_empty() gate), only ever grow (extend / |= union " ..
      "merge), and are never pass-cleared; summaries widen monotonically.",
    rationale =
      "The W1 census feeds call-site refusal verdicts across inline instances; a " ..
      "pass-clear or a shrink would let a displacement the summary already saw " ..
      "re-enter as unseen, reopening the cross-frame displacement hole the f7 " ..
      "pins exist to keep shut. (Verified: no .clear() on the three fields.)",
    enforced_by = {
      { pin = { suite = "tests/f7_w1_summary_pins.rs",
                mentions = "transitive" } },
    },
    anchors = {
      { file = "src/shape/analyzer/infer.rs",
        needle = "self.fn_walk.is_empty() && self.loop_scope_entries.is_empty()" },
      { file = "src/shape/analyzer/infer.rs", needle = "entry.1 |= census.1" },
      { file = "src/shape/analyzer/checker/compiled_calls.rs", needle = "call_site_borrow_census" },
    },
    status = "active",
  },

  {
    id = "borrow-census-none-key-wildcard",
    kind = "LAW",
    scope = { "src/shape/analyzer/rows.rs", "src/shape/analyzer/checker/compiled_calls.rs" },
    statement =
      "A dynamic-key borrower claims every key: in the W1 census hit test, a None " ..
      "key among the claimed keys hits whenever the census is non-empty, and " ..
      "census_any hits whenever the store claims any key at all.",
    rationale =
      "borrow_census_of buckets borrowers by GhostKey; a borrower whose key is not " ..
      "a known constant must not slip past a constant-key claim — the wildcard is " ..
      "the conservative direction, and the hit test spells it explicitly.",
    enforced_by = {
      { pin = { suite = "tests/f7_w1_summary_pins.rs",
                mentions = "dynamic" } },
    },
    anchors = {
      { file = "src/shape/analyzer/checker/compiled_calls.rs",
        needle = "keys.contains(&None) && !census_keys.is_empty()" },
      { file = "src/shape/analyzer/rows.rs", needle = "pub(super) fn borrow_census_of" },
    },
    status = "active",
  },

  {
    id = "call-fns-never-the-witness",
    kind = "ANTI-PATTERN",
    scope = { "src/lowerer/impl_compiled.rs", "src/lowerer/impl_expr.rs", "src/shape/facts.rs" },
    statement =
      "call_fns is the MONO-callee map — a compiled call resolves to exactly one " ..
      "callee fn ('the mono callee law') — and it is NEVER the divergent " ..
      "witness: it accumulates across inline instances, so multi-target dispatch " ..
      "must read shape.divergent_calls.",
    rationale =
      "Reading call_fns for dispatch picks an arbitrary BTreeSet head when a call " ..
      "site accumulated several targets across instances and silently narrows a " ..
      "divergent dispatch to one callee. The lowerer's dispatch decision reads " ..
      "divergent_calls first and only falls through to call_fns for the mono case.",
    enforced_by = {
      { pin = { suite = "tests/f6b_fat_closure_pins.rs",
                mentions = "divergent" } },
      { pin = { suite = "tests/f6a_compiled_recursion.rs",
                mentions = "divergent" } },
    },
    anchors = {
      { file = "src/lowerer/impl_compiled.rs",
        needle = "shape.divergent_calls.get(&call_ptr)" },
      { file = "src/lowerer/impl_compiled.rs", needle = "the mono callee law" },
      { file = "src/lowerer/impl_expr.rs", needle = "shape.divergent_calls.contains_key" },
    },
    status = "active",
  },

  {
    id = "FnIsolation-take-restore",
    kind = "LAW",
    scope = { "src/lowerer/impl_compiled.rs" },
    statement =
      "Every per-function field of IrLowerer is saved by isolate_fn_state() and " ..
      "restored by restore_fn_state() around compiled-body lowering — the " ..
      "FnIsolation record is exhaustive (currently 36 fields, including " ..
      "maybe_null_env_phis and fat_fns); restore also clears current_compiled_fn.",
    rationale =
      "A per-fn field missing from FnIsolation leaks state across function " ..
      "boundaries: the second compiled body inherits the first's scopes, keeps, " ..
      "or pending deaths. The type is the checklist; the law is that the " ..
      "checklist stays exhaustive.",
    enforced_by = {
      { pin = { suite = "tests/f6a_compiled_recursion.rs",
                mentions = "compiled" } },
      { pin = { suite = "tests/f6b_fat_closure_pins.rs",
                mentions = "compiled" } },
    },
    anchors = {
      { file = "src/lowerer/impl_compiled.rs", needle = "pub(super) fn isolate_fn_state" },
      { file = "src/lowerer/impl_compiled.rs", needle = "pub(super) fn restore_fn_state" },
      { file = "src/lowerer/impl_compiled.rs", needle = "maybe_null_env_phis" },
    },
    status = "active",
  },

  -- ================================================================
  -- Section N — ids, dumps, telemetry
  -- ================================================================

  {
    id = "NodeId-not-a-coordinate",
    kind = "LAW",
    scope = { "src/ast.rs", "src/dump.rs", "tests/ir_skeleton.rs" },
    statement =
      "NodeIds are parse-order mint counters (Mint.next), never semantic " ..
      "coordinates: they must not be compared for program order, and no " ..
      "serialized fact, dump, or census may key on them — the skeleton " ..
      "canonicalizes @alm_fn_<digits> into the alm_fn_* family because the " ..
      "callee's node id is not a stable census coordinate; dumps key facts by " ..
      "source line.",
    rationale =
      "Mint order shifts with any parser change (mint_with_origin's provenance " ..
      "census, H9, exists to make re-mints visible); a dump or census keyed on ids " ..
      "would drift on every edit and make the golden/census layer lie about " ..
      "behavior drift.",
    enforced_by = {
      { census = { file = "tests/census/ir_symbols.txt",
                   suite = "tests/ir_skeleton.rs" } },
      { golden = { store = "shape", path = "01_pin_direct_move.lua.txt" } },
      { golden = { store = "ast", path = "01_pin_direct_move.lua.txt" } },
    },
    anchors = {
      { file = "src/ast.rs", needle = "pub struct NodeId(u32)" },
      { file = "src/dump.rs", needle = "let mut lines = BTreeMap::new()" },
      { file = "tests/ir_skeleton.rs", needle = "const CENSUS_SYMBOLS" },
    },
    status = "active",
  },

  {
    id = "omni-observer-telemetry-free",
    kind = "CONTRACT",
    scope = { "src/shape/analyzer/omni.rs", "tests/omni_watch.rs" },
    statement =
      "The omni watcher is an observer only, gated by ALM_OMNI (dump/strict via " ..
      "ALM_OMNI_STRICT): exit status, stdout, and stderr (minus [omni] lines) must " ..
      "be identical across watcher-off/on/strict on every corpus file, and the " ..
      "per-file event counts are frozen in tests/census/omni_events.txt (canary " ..
      "fn_defcollection_order.lua = 18 events, corpus drags = 3).",
    rationale =
      "Telemetry must not perturb the observed system: a watcher that changes " ..
      "behavior breaks the differential lanes' premise and would make the census " ..
      "measure itself. The liveness canary keeps the law from passing vacuously " ..
      "when the watcher stops firing.",
    enforced_by = {
      { census = { file = "tests/census/omni_events.txt",
                   suite = "tests/omni_watch.rs" } },
    },
    anchors = {
      { file = "src/shape/analyzer/omni.rs", needle = "ALM_OMNI" },
      { file = "tests/omni_watch.rs", needle = "CANARY_EVENTS" },
    },
    status = "active",
  },

  {
    id = "dump-determinism",
    kind = "LAW",
    scope = { "src/dump.rs", "tests/goldens" },
    statement =
      "Rendered dumps are a pure function of the source: BTreeMap-ordered, keyed " ..
      "by source line rather than minted ids, with line markers masked on both " ..
      "sides of every golden comparison so comment/pin edits never read as drift.",
    rationale =
      "The goldens are behavior baselines; any nondeterminism (hash ordering, id " ..
      "leakage, wall-clock) either reds honest runs or freezes noise. Masking is " ..
      "the contract that lets prose move while bytes stay compared.",
    enforced_by = {
      { pin = { suite = "tests/walk_goldens.rs", mentions = "golden" } },
      { pin = { suite = "tests/parse_goldens.rs", mentions = "golden" } },
      { pin = { suite = "tests/ir_goldens.rs", mentions = "golden" } },
      { golden = { store = "ir", path = "06_pin_legal_read.ir" } },
    },
    anchors = {
      { file = "src/dump.rs", needle = "pub fn render_shape" },
    },
    status = "active",
  },

  {
    id = "census-bless-isolation",
    kind = "CONTRACT",
    scope = { "tests/common/census.rs" },
    statement =
      "A census snapshot is rewritten only by its own switch: ALM_CENSUS_BLESS " ..
      "never ALM_BLESS — a stray golden bless must never act as a census bless " ..
      "(I-39); the switch law itself is unit-measured (switch_from takes the " ..
      "reader as a parameter).",
    rationale =
      "Two bless switches exist so a golden refresh can never quietly rewrite a " ..
      "census: the snapshot's diff is the receipt for corpus-wide metric changes, " ..
      "and mixing the switches would corrupt exactly the evidence the receipt " ..
      "exists to provide.",
    enforced_by = {
      { pin = { suite = "tests/common/census.rs",
                mentions = "ALM_CENSUS_BLESS" } },
    },
    anchors = {
      { file = "tests/common/census.rs", needle = "is_ok_and(|v| !v.is_empty())" },
    },
    status = "active",
  },

  {
    id = "zero-leak-contract",
    kind = "CONTRACT",
    scope = { "conf.lua", "run.lua", "crates/alm-rt/async/alm_tenant.c", "crates/alm-rt/src/rt/exec.rs" },
    statement =
      "A positive run leaves the atexit leak oracle silent: no 'alm leak error:' " ..
      "line on stderr; run.lua gates positive runs (lib lane and exe twins) on it, " ..
      "panic lanes are exempt (a death mid-flight may legitimately leave its " ..
      "tables, and alm_fatal's abort skips atexit).",
    rationale =
      "The leak oracle is the runtime's own exit_report — zero allocations leaked " ..
      "is the contract every ownership law ultimately serves; the gate makes every " ..
      "green positive run carry the proof.",
    enforced_by = {
      { pin = { suite = "conf.lua", mentions = "alm leak error:" } },
      { pin = { suite = "run.lua", mentions = "leak" } },
    },
    anchors = {
      { file = "conf.lua", needle = "alm leak error:" },
      { file = "crates/alm-rt/async/alm_tenant.c", needle = "alm leak error:" },
      { file = "crates/alm-rt/src/rt/exec.rs", needle = "alm leak error:" },
    },
    status = "active",
  },

  {
    id = "disk-law-alm-fast",
    kind = "CONTRACT",
    scope = { "tests/n1_cfg_retraction.rs", "tests/p3e_escape_keeps.rs",
              "tests/p3f_keep_death_dominance.rs", "tests/f2f3_scoped_env_drains.rs" },
    statement =
      "Test scratch lives only in the workspace's `.alm_fast/tmp` (the disk law) " ..
      "and is removed before the helper returns; a passing run leaves the " ..
      "scratch empty.",
    rationale =
      "A pinned scratch root keeps suites from littering the repo or clobbering " ..
      "each other's workdirs, and self-cleaning keeps a green run from leaving " ..
      "state the next run would inherit.",
    enforced_by = {
      { pin = { suite = "tests/n1_cfg_retraction.rs", mentions = ".alm_fast/tmp" } },
      { pin = { suite = "tests/p3e_escape_keeps.rs", mentions = ".alm_fast/tmp" } },
      { pin = { suite = "tests/p3f_keep_death_dominance.rs", mentions = ".alm_fast/tmp" } },
      { pin = { suite = "tests/f2f3_scoped_env_drains.rs", mentions = ".alm_fast/tmp" } },
    },
    anchors = {
      { file = "tests/n1_cfg_retraction.rs", needle = ".alm_fast/tmp" },
    },
    status = "active",
  },

  {
    id = "refusal-wording-is-interface",
    kind = "LAW",
    scope = { "test.lua", "tests/f7_w1_summary_pins.rs" },
    statement =
      "A refusal diagnostic's wording is a published interface: .want refuse " ..
      "patterns and COMPILE_DIFF_ALLOWED entries match exact wall wording " ..
      "(never a catch-all, validated at load), a pin suite may pin the wording " ..
      "itself, and an entry whose wall no longer fires must be deleted in the " ..
      "same patch (STALE).",
    rationale =
      "The harness parses diagnostics as data (diag_core-normalized, unanchored " ..
      "over the full stderr so recovery diagnostics above the wall never hide it); " ..
      "that only works while each pattern names its wall's own wording. This law " ..
      "is the bridge between the catalog and the diagnostic layer: laws cite " ..
      "patterns, patterns cite walls, walls live in src/.",
    enforced_by = {
      { pin = { suite = "test.lua", mentions = "names its wall's own wording" } },
      { pin = { suite = "tests/f7_w1_summary_pins.rs",
                mentions = "allowlist entries" } },
      { compile_diff = { case = "captured_owner_rebound",
                         pattern = "is an env%-borrowed table" } },
    },
    anchors = {
      { file = "test.lua", needle = "local COMPILE_DIFF_ALLOWED = {" },
      { file = "test.lua", needle = "function validate_pattern" },
    },
    status = "active",
  },

  -- ================================================================
  -- Section RT — the runtime (crates/alm-rt)
  -- Seeded from the paused cleanup pass's deletions: the three runtime
  -- comments it removed (Card 61's ruling, the quarantine law, the
  -- skey trap twin) are preserved here verbatim in `rationale`.
  -- ================================================================

  {
    id = "RT-async-cross-kind-refusal",
    kind = "REFUSAL-LAW",
    diag = "Type",
    scope = { "crates/alm-rt/async/alm_async.c" },
    statement =
      "async.resume refuses EVERY cross-kind spawn: the raw copy path runs " ..
      "in_kind == kind alone, and a kind-3 (Str) boundary refuses every spawn — " ..
      "the fatal names both kinds and the boundary's own kind.",
    rationale =
      "Card 61's ruling (12-14, option (a)): EVERY kind mismatch refuses — the raw " ..
      "copy path is in_kind == kind alone. A kind-3 (Str) boundary refuses every " ..
      "spawn too: it has no forwarding branch yet, and silently zero-filling its " ..
      "params was the pre-ruling behavior. The old tagged-spawn guard (in_kind == 4 " ..
      "into a scalar boundary) is this same refusal now naming both kinds.",
    enforced_by = {
      { want = { name = "async_cross_kind_spawn_refuses", directive = "exe",
          pattern = "fatal /alm fatal: async%.resume refuses a cross%-kind spawn — the spawn table holds kind 1 cells but the module%'s boundary is kind 0; a scalar boundary takes only its own kind%'s words/" } },
    },
    anchors = {
      { file = "crates/alm-rt/async/alm_async.c", needle = "cross-kind spawn" },
    },
    status = "active",
  },

  {
    id = "RT-quarantine-refuse-released-row",
    kind = "LAW",
    scope = { "crates/alm-rt/src/rt/table.rs" },
    statement =
      "The quarantine keeps a freed header readable and marks exactly one field: " ..
      "esize (FREE_POISON_ESIZE). Any face that answers from any other field must " ..
      "read the mark first — a released row must never answer as a live one; the " ..
      "marked faces fatal with '<op> through a released row — its housing was " ..
      "already overwritten'.",
    rationale =
      "Preserved from the deleted table.rs comment: the cell and register faces " ..
      "take the mark through esize_dispatch! and esize_register_lane!; the " ..
      "header-only faces take it in refuse_released_row! itself. The quarantine " ..
      "is the backstop that turns the compiler's missed displacements (the rc-134 " ..
      "double-free class) into a loud fatal instead of silent use-after-free.",
    enforced_by = {
      { pin = { suite = "tests/n1_cfg_retraction.rs",
                mentions = "already released" } },
      { pin = { suite = "tests/ownership_pins.rs", mentions = "released" } },
    },
    anchors = {
      { file = "crates/alm-rt/src/rt/table.rs", needle = "macro_rules! refuse_released_row" },
      { file = "crates/alm-rt/src/rt/table.rs", needle = "esize_dispatch!" },
      { file = "crates/alm-rt/src/rt/table.rs", needle = "esize_register_lane!" },
      { file = "crates/alm-rt/src/rt/table.rs", needle = "FREE_POISON_ESIZE" },
    },
    status = "active",
  },

  {
    id = "RT-skey-trap-twin",
    kind = "LAW",
    scope = { "crates/alm-rt/src/rt/table.rs" },
    statement =
      "The skey trap (get_skey_trap_core) is the plain skey read's miss swapped " ..
      "for the fatal: it fires on a STRING-MAP MISS only and never inspects the " ..
      "dense extent (len, span_len, border) — that restraint is what makes it " ..
      "safe under Card 51's Field-read spare.",
    rationale =
      "Preserved from the deleted table.rs comment (Cards 50/51): the trap must " ..
      "stay keyed to the string map alone; widening it to the dense extent would " ..
      "turn every legal border miss into a fatal.",
    enforced_by = {
      { pin = { suite = "tests/neg_key_pins.rs", mentions = "null-table-row" } },
    },
    anchors = {
      { file = "crates/alm-rt/src/rt/table.rs", needle = "get_skey_trap_core" },
      { file = "crates/alm-rt/src/rt/table.rs", needle = "is_str_key(key)" },
    },
    status = "active",
  },

  {
    id = "RT-frozen-symbol-surface",
    kind = "CONTRACT",
    scope = { "tests/ir_skeleton.rs", "tests/rt_abi.rs", "crates/alm-rt" },
    statement =
      "The runtime's exported symbol surface is frozen at the text tier: the " ..
      "first lock calling a name outside CENSUS_SYMBOLS is an ABI event — add " ..
      "the name with its derivation alongside the census receipt; no call names " ..
      "an undeclared symbol, and the five async symbols declare together when " ..
      "any one is used.",
    rationale =
      "The registry's pins are read off the emitted modules rather than off " ..
      "bookkeeping, so the module text is the ABI's face; the census receipt is " ..
      "the derivation record that keeps the surface from widening silently. " ..
      "@alm_fn_<digits> canonicalizes to the alm_fn_* family because the callee's " ..
      "node id is not a stable census coordinate.",
    enforced_by = {
      { census = { file = "tests/census/ir_symbols.txt",
                   suite = "tests/ir_skeleton.rs" } },
      { pin = { suite = "tests/rt_abi.rs", mentions = "ASYNC" } },
    },
    anchors = {
      { file = "tests/ir_skeleton.rs", needle = "const CENSUS_SYMBOLS" },
      { file = "tests/rt_abi.rs",
        needle = "fn every_reference_is_declared_and_every_conditional_declare_is_used" },
    },
    status = "active",
  },

  {
    id = "RT-miri-ub-oracle",
    kind = "CONTRACT",
    scope = { "run.lua", "crates/alm-rt" },
    statement =
      "The runtime's UB oracle is the Miri leg: cargo +nightly miri test " ..
      "-p alm-rt --lib with isolation on — poison reads are cfg'd out, the " ..
      "ownership laws run interpreted. A runtime change that introduces UB reds " ..
      "this leg, never the corpus.",
    rationale =
      "The runtime is unsafe-heavy by necessity (quarantined headers, raw lane " ..
      "dispatch); Miri with isolation on is the only interpreter-level check " ..
      "that the unsafe blocks uphold the ownership laws without the poison " ..
      "reads masking them.",
    enforced_by = {
      { pin = { suite = "run.lua",
                mentions = "cargo +nightly miri test -p alm-rt --lib" } },
    },
    anchors = {
      { file = "run.lua", needle = "MIRIFLAGS" },
    },
    status = "active",
  },

  {
    id = "RT-drain-word-reserved",
    kind = "REFUSAL-LAW",
    diag = "Type",
    scope = { "cases/async_yield_drain_word_panics.lua" },
    statement =
      "The drain word 0x0005000000000000 is a reserved NaN64 cell — the ABI's " ..
      "ALM_ASYNC_DRAIN constant — and async.yield of it (or of the numeric " ..
      "face 1407374883553280) is a runtime fatal naming the reserved word.",
    rationale =
      "The reserved NaN64 encoding space belongs to the runtime's internal tags " ..
      "(the drain word among them); user data colliding with it must die loudly " ..
      "at the yield boundary rather than be smuggled into the scheduler's word " ..
      "channel.",
    enforced_by = {
      { case = { name = "async_yield_drain_word_panics", pin = "EXPECT_PANIC",
                 pattern = "the drain word (0x0005000000000000, a reserved NaN64 cell) is reserved" } },
      { case = { name = "async_yield_drain_word_panics", pin = "EXPECT_PANIC",
                 pattern = "alm fatal: async.yield of 1407374883553280" } },
    },
    anchors = {
      { file = "cases/async_yield_drain_word_panics.lua", needle = "drain word" },
      { file = "crates/alm-abi/src/lib.rs", needle = "ALM_ASYNC_DRAIN" },
    },
    status = "active",
  },

  -- ================================================================
  -- Section AB — the value/table ABI (crates/alm-abi + its consumers)
  -- alm-driver is deliberately left out (außen vor): its laws are
  -- CLI/driver-behavior laws, a separate concern from the data ABI.
  -- The abi crate carries almost no prose: its laws are encoded as
  -- constants and compile-time asserts — the catalog names them.
  -- ================================================================

  {
    id = "AB-table-64-byte",
    kind = "CONTRACT",
    scope = { "crates/alm-abi/src/lib.rs", "src/backend/table.rs",
              "crates/alm-rt/src/rt/table.rs" },
    statement =
      "RawAlmTable is the fixed 64-byte table header ABI: the twelve field " ..
      "offsets are pinned by the ALM_TABLE_*_OFFSET constants and by the " ..
      "compile-time assert ('AlmTable must stay the 64-byte ABI'); every " ..
      "consumer reads fields and header bytes through those constants — the " ..
      "backend's field addressing and the runtime's flag decode — never " ..
      "through private arithmetic.",
    rationale =
      "Single-sourced layout: a field added or resized moves the offsets for " ..
      "both sides in one patch, because both sides name the same constants. " ..
      "The static assert IS the enforcement — deleting it is losing the law, " ..
      "which is why this record's needle sits on the assert's own message: " ..
      "the day it rots, the law has lost its teeth and must be re-derived.",
    enforced_by = {
      { pin = { suite = "crates/alm-abi/src/lib.rs",
                mentions = "must stay the 64-byte ABI" } },
      { pin = { suite = "src/backend/table.rs",
                mentions = "ALM_TABLE_LEN_OFFSET" } },
    },
    anchors = {
      { file = "crates/alm-abi/src/lib.rs", needle = "assert_abi_offsets!" },
      { file = "crates/alm-abi/src/lib.rs", needle = "ALM_TABLE_SPARSE_MAP_OFFSET" },
      { file = "src/backend/table.rs", needle = "ALM_TABLE_BORDER_OFFSET" },
      { file = "crates/alm-rt/src/rt/table.rs", needle = "alm_abi::TABLE_FLAG_CONTAINS_TABLES" },
    },
    status = "active",
  },

  {
    id = "AB-str-key-tag-space",
    kind = "CONTRACT",
    scope = { "crates/alm-abi/src/lib.rs" },
    statement =
      "STR_KEY_TAG = i64::MIN carves the string-key range out of the integer " ..
      "key space: a key is a string key iff its top two bits are 11 " ..
      "((index & (3 << 62)) == STR_KEY_TAG); str_key_of_bytes packs an FNV-1a " ..
      "hash into the low 62 bits under the tag; integer keys inside the " ..
      "reserved range refuse at the boundary and immediately reclaim their " ..
      "rows, leak-free.",
    rationale =
      "The two-bit mask (not equality with the minimum) is what keeps the " ..
      "reserved range closed under the hash — every string key lands inside " ..
      "it and no honest integer key can reach it. The boundary refusal is the " ..
      "conservative direction: a collision must die loudly, never alias a " ..
      "string-map slot.",
    enforced_by = {
      { pin = { suite = "tests/neg_key_pins.rs", mentions = "STR_KEY_TAG" } },
    },
    anchors = {
      { file = "crates/alm-abi/src/lib.rs", needle = "pub const STR_KEY_TAG" },
      { file = "crates/alm-abi/src/lib.rs", needle = "pub fn is_str_key" },
      { file = "crates/alm-abi/src/lib.rs", needle = "pub const fn str_key_of_bytes" },
    },
    status = "active",
  },

  {
    id = "AB-cell-tag-space",
    kind = "LAW",
    scope = { "crates/alm-abi/src/lib.rs" },
    statement =
      "An Any cell word carries its tag in the top 16 bits (ALM_CELL_INT/NIL/" ..
      "BOOL/STR/BIGINT << 48) over the 48-bit payload mask ALM_CELL_PAYLOAD; " ..
      "floats ride tags >= NAN64_FLOAT_MIN through the NAN64_BIAS XOR, and a " ..
      "NaN canonicalizes to NAN64_CANON_NAN before packing (NaN64 Ruling 2) — " ..
      "an Int == Flt comparison stays false across the tag line. " ..
      "ALM_ASYNC_DRAIN (0x0005_0000_0000_0000) sits in the reserved tag space " ..
      "as the async drain word.",
    rationale =
      "The tag space is one encoding holding three laws: the dialect's strict " ..
      "numeric separation (the basis its catalog law int-flt-cross-tag cites), " ..
      "the canonical-NaN rule that keeps NaN payloads from smuggling bits " ..
      "across the int/float line, and the runtime's reserved-word space (the " ..
      "drain word RT-drain-word-reserved pins at the boundary).",
    enforced_by = {
      { dialect_law = { id = "int-flt-cross-tag" } },
      { pin = { suite = "crates/alm-abi/src/lib.rs", mentions = "NAN64_CANON_NAN" } },
    },
    anchors = {
      { file = "crates/alm-abi/src/lib.rs", needle = "ALM_CELL_PAYLOAD" },
      { file = "crates/alm-abi/src/lib.rs", needle = "pub fn any_pack_float" },
      { file = "crates/alm-abi/src/lib.rs", needle = "ALM_ASYNC_DRAIN" },
    },
    status = "active",
  },

  {
    id = "AB-tbl-new-congruence",
    kind = "LAW",
    scope = { "crates/alm-abi/src/lib.rs", "tests/ll_elem_congruence.rs" },
    statement =
      "Every alm_tbl_new names the walk's element verdict in its esize and " ..
      "flags byte — TABLE_FLAG_SPARSE, the 3-bit elem-kind field under " ..
      "TABLE_FLAG_ELEM_KIND_SHIFT/MASK, TABLE_FLAG_CONTAINS_TABLES, " ..
      "TABLE_FLAG_LEN_RUN, TABLE_FLAG_BASE1 (LenPolicy Reserve=0/RunBase0=1/" ..
      "RunBase1=2 rides the same header encoding) — and every access face " ..
      "rides the matching family.",
    rationale =
      "The header bytes are the mutable face of the ABI contract: the " ..
      "congruence suite compiles generated programs, reads the emitted IR " ..
      "text, and compares each allocation's esize/flags against the Elem " ..
      "lattice the generator tracked — so drift in the flag encoding or the " ..
      "esize mapping fails loudly instead of silently misreading every " ..
      "later access.",
    enforced_by = {
      { pin = { suite = "tests/ll_elem_congruence.rs",
                mentions = "@alm_tbl_new(i64 " } },
    },
    anchors = {
      { file = "crates/alm-abi/src/lib.rs", needle = "TABLE_FLAG_ELEM_KIND_MASK" },
      { file = "crates/alm-abi/src/lib.rs", needle = "pub enum LenPolicy" },
    },
    status = "active",
  },

  {
    id = "AB-registry-symmetry",
    kind = "CONTRACT",
    scope = { "src/backend/decls.rs", "tests/seam_pins.rs", "tests/rt_abi.rs" },
    statement =
      "The RT_ABI registry is the single source of the runtime symbol decls: " ..
      "its length is statically asserted equal to SymId::ALL (one symbol, one " ..
      "decl), the one-table/one-head law holds at the seam tier, and " ..
      "declared-vs-used is graded off the emitted modules themselves.",
    rationale =
      "Two layers, one ABI symbol face: the registry's static assert keeps " ..
      "the decl table and the SymId enum from diverging, the seam pins keep " ..
      "each registry consumer at a single named site, and the rt_abi pins " ..
      "read the emitted modules so nothing is called that the module neither " ..
      "declares nor defines.",
    enforced_by = {
      { pin = { suite = "tests/seam_pins.rs", mentions = "one-table/one-head" } },
      { pin = { suite = "tests/rt_abi.rs",
                mentions = "fn every_reference_is_declared_and_every_conditional_declare_is_used" } },
    },
    anchors = {
      { file = "src/backend/decls.rs", needle = "RT_ABI.len() == SymId::ALL.len()" },
    },
    status = "active",
  },

  -- ================================================================
  -- Section DRV — the driver (crates/alm-driver)
  -- The driver's laws are almost entirely INTERFACE laws: the exact
  -- strings and file faces the battery's oracles key on. Its trigger
  -- web is the densest of any crate — every compile gate in both
  -- systems rides these faces.
  -- ================================================================

  {
    id = "DRV-banner-contract",
    kind = "CONTRACT",
    scope = { "crates/alm-driver/src/main.rs", "conf.lua",
              "crates/alm-driver/src/host.rs" },
    statement =
      "A build ends with exactly 'Success! executable written to <out>' or " ..
      "'Success! Shared library written to <out>' on stdout — the compile " ..
      "oracles key on those strings verbatim — and every other driver word " ..
      "(the host boundary report, host errors, driver errors) rides stderr.",
    rationale =
      "conf.lua's compile_succeeded/compile_succeeded_exe find the banners " ..
      "verbatim, and script_stdout strips exactly the two banner lines from " ..
      "stdout so EXPECT pins see only the program's own output — the host's " ..
      "[alm host] boundary report never pollutes a pin. Rewording the banner " ..
      "or moving the boundary report to stdout breaks every compile gate at " ..
      "once.",
    enforced_by = {
      { pin = { suite = "conf.lua", mentions = "Success! Shared library written" } },
      { pin = { suite = "conf.lua", mentions = "Success! executable written" } },
      { pin = { suite = "conf.lua", mentions = "function script_stdout" } },
    },
    anchors = {
      { file = "crates/alm-driver/src/main.rs",
        needle = "{link_kind} written to {output}" },
      { file = "crates/alm-driver/src/host.rs", needle = "[alm host] boundary" },
    },
    status = "active",
  },

  {
    id = "DRV-ll-always-written",
    kind = "CONTRACT",
    scope = { "crates/alm-driver/src/main.rs", "conf.lua" },
    statement =
      "Every build writes the IR side file <out_dir>/<stem>.ll next to the " ..
      "output — stale .ll and stale output removed first, .ll written before " ..
      "linking — because the lock observatory and the failure archive read " ..
      "exactly that file after a successful compile.",
    rationale =
      "captured_ir reads libalm_out.ll / alm_out.ll; a build that succeeded " ..
      "without refreshing its .ll would leave the observatory comparing a " ..
      "previous program's IR against this run's lock — silent false greens " ..
      "or false drifts. The removal-first rule keeps a failed rebuild from " ..
      "leaving a stale IR that reads as fresh.",
    enforced_by = {
      { pin = { suite = "conf.lua", mentions = "libalm_out.ll" } },
    },
    anchors = {
      { file = "crates/alm-driver/src/main.rs", needle = "{stem}.ll" },
      { file = "crates/alm-driver/src/main.rs", needle = "std::fs::remove_file(&ll_name)" },
    },
    status = "active",
  },

  {
    id = "DRV-clang-wrapper-wording",
    kind = "LAW",
    scope = { "crates/alm-driver/src/link.rs", "run.lua" },
    statement =
      "A failed clang invocation wraps as exactly 'alm driver error: Clang " ..
      "failed to assemble and link the <kind>.' — never Clang's own wording, " ..
      "which tracks the installed toolchain; a program that must fail to " ..
      "assemble carries this wrapper line and no XFAIL pin.",
    rationale =
      "The wrapper is the stable face the negative-lane policy keys on: " ..
      "toolchain stderr drifts with the installed clang, so the harness " ..
      "matches the driver's own words only. (No case rides it today — its " ..
      "only candidates, B4 and B5a-c, were fixed by 33 and I-35 — the law " ..
      "stands ready for the next one.)",
    enforced_by = {
      { pin = { suite = "run.lua", mentions = "Clang failed to assemble" } },
    },
    anchors = {
      { file = "crates/alm-driver/src/link.rs", needle = "Clang failed to assemble" },
      { file = "crates/alm-driver/src/link.rs", needle = "alm driver error: failed to execute clang" },
    },
    status = "active",
  },

  {
    id = "DRV-rpath-origin",
    kind = "CONTRACT",
    scope = { "crates/alm-driver/src/link.rs" },
    statement =
      "Every linked artifact carries rpath to BOTH the runtime dir and " ..
      "$ORIGIN, links libalm_rt.a statically and libalm_async dynamically " ..
      "plus pthread/dl/m, and assembles through clang -fuse-ld=lld — so an " ..
      "exe twin runs from any scratch directory and still finds the " ..
      "runtime's shared objects.",
    rationale =
      "The whole scratch culture depends on this: pin suites and the fast " ..
      "harness build exes into .alm_fast/tmp and target/<suite>/ and run " ..
      "them there; without the $ORIGIN rpath every one of those runs would " ..
      "die at load instead of exercising the code under test. The runtime " ..
      "dir itself is ALM_RUNTIME_DIR or the target dir — an external " ..
      "runtime relocates without a rebuild.",
    enforced_by = {
      { pin = { suite = "run.lua", mentions = "standalone-twin" } },
      { pin = { suite = "tests/f7_w1_summary_pins.rs", mentions = "scratch" } },
    },
    anchors = {
      { file = "crates/alm-driver/src/link.rs", needle = "-Wl,-rpath,$ORIGIN" },
      { file = "crates/alm-driver/src/link.rs", needle = "-fuse-ld=lld" },
      { file = "crates/alm-driver/src/link.rs", needle = "ALM_RUNTIME_DIR" },
    },
    status = "active",
  },

  {
    id = "DRV-host-boundary-family",
    kind = "CONTRACT",
    scope = { "crates/alm-driver/src/host.rs", "src/backend/decls.rs" },
    statement =
      "The lib lane's host resolves exactly the boundary family by dlsym " ..
      "(alm_exec, alm_tbl_new/set/set_any/get/free, alm_str_intern, " ..
      "alm_arg_kind, alm_any_from_int — a missing symbol dies 'dlsym: 'X' " ..
      "not found'), mints the arg table at the boundary's declared kind " ..
      "(esize 1 for bool else 8, flags (kind & 0x07) << 1 — the ABI flag " ..
      "encoding), guards the NaN64 pointer overflow (a string pointer must " ..
      "fit the 48-bit payload lane), and frees the arg table exactly when " ..
      "alm_exec did not return it.",
    rationale =
      "This is the ABI's host face: the registry declares what the host " ..
      "loads, the arg-table encoding is AB-tbl-new-congruence's flags byte " ..
      "minted by hand, and the pointer-overflow guard is AB-cell-tag-space's " ..
      "48-bit payload law enforced where user strings enter. The boundary " ..
      "report itself is harness-observable: the .want liberr directive " ..
      "matches 'alm_exec returned a table (len=0, esize=8' verbatim.",
    enforced_by = {
      { want = { name = "async_cross_kind_spawn_refuses", directive = "liberr",
                 pattern = "/alm_exec returned a table %(len=0, esize=8/" } },
      { pin = { suite = "tests/rt_abi.rs",
                mentions = "fn every_reference_is_declared_and_every_conditional_declare_is_used" } },
    },
    anchors = {
      { file = "crates/alm-driver/src/host.rs", needle = "resolve_symbol(dylib, b" },
      { file = "crates/alm-driver/src/host.rs", needle = "NaN64 pointer overflow" },
      { file = "crates/alm-driver/src/host.rs", needle = "boundary args must be" },
      { file = "crates/alm-driver/src/host.rs", needle = "alm_tbl_free(args)" },
    },
    status = "active",
  },

  -- ================================================================
  -- Section M — the catalog itself (the ouroboros, kept on a leash)
  -- ================================================================

  {
    id = "catalog-parses-through-alm",
    kind = "CONTRACT",
    scope = { "laws.lua", "src/lexer.rs", "src/parser.rs", "tests/law_catalog.rs" },
    statement =
      "The law source of truth is written in the dialect alm's own front-end " ..
      "accepts: strings double-quoted, quote-free, backslash-free — and every " ..
      "cargo test run parses laws.lua through alm::pipeline::front (the " ..
      "ouroboros pin) while a fail-closed second reader's law count must " ..
      "equal the compiler's AST count.",
    rationale =
      "A Lua compiler's constitution should be written in the language the " ..
      "compiler speaks. The dialect gaps that shaped this rule — no single " ..
      "quotes, no escapes, a raw string token the parser trims instead of " ..
      "decodes — are logged with their root cause in docs/DIALECT_GAPS.txt; " ..
      "when Stage 2 fixes them, this law relaxes with them, never before.",
    enforced_by = {
      { pin = { suite = "tests/law_catalog.rs",
                mentions = "law_catalog_parses_through_alm_itself" } },
    },
    anchors = {
      { file = "src/parser.rs", needle = "trim_matches" },
      { file = "tests/law_catalog.rs", needle = "law_catalog_parses_through_alm_itself" },
    },
    status = "active",
  },

  -- ================================================================
  -- Section R — residual laws (kept on record after the wall lifted)
  -- ================================================================

  {
    id = "residual-zero-render-absent",
    kind = "RESIDUAL",
    scope = { "test.lua" },
    statement =
      "(Retired, Card 62.) Under the retired zero-render setting, an empty render " ..
      "of a reserved span pinned as absent — the law rode the opens token family " ..
      "from the flip until Card 62 retired it.",
    rationale =
      "Kept on record as the canonical RESIDUAL example: the law's polarity " ..
      "machinery (opens/closes) is still exercised by the catalog's load-time " ..
      "polarity probe 'so it did not land untested' — the record explains why " ..
      "the probe exists even though no live entry uses opens today.",
    enforced_by = {},   -- residual: no live trigger; the record is the point
    anchors = {
      { file = "test.lua", needle = "Card 62 retired it" },
    },
    status = "residual",
  },
}

return M
