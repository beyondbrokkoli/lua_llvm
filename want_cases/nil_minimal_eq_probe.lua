-- Tier 3b-i (nil-presence-design §2, the nil-probe row —
-- split-presence): an Indeterminate read in a nil-probe context
-- answers Lua's semantics without boxing. The release-only nil-literal
-- law is the GATE: `== nil` refuses outside a table release on the
-- default surface (pinned below, the law's own wording, byte-identical
-- to the pre-card refusal) — this slice OPENS it for exactly one
-- position, the nil literal beside == / ~= whose sibling read carries
-- a presence fact. Under --nil=minimal the walk records the bracket
-- read in probe_reads (nil_reads subtracted, so a proven-absent
-- operand never arrives here — its comparison FOLDS at the checker:
-- absent == nil is true, ~= nil false, the 13d ruling extended to the
-- literal), and the lowerer mints the presence call alm_tbl_has — an
-- i64 bool, no CellRepr generic, presence is repr-independent —
-- INSTEAD of the operand's load; the nil operand mints the zero the
-- presence is compared against (has == 0 IS `== nil`; the NotEqual
-- arm's eq-then-not IS `~= nil`). A1 F2: no value test for nil, ever
-- — the probe needs a PRESENCE answer from the runtime, not the cell.
-- THE PREDICATE: alm_tbl_has is Card 16's zero-fill set read as its
-- complement — one law, two faces; no second predicate was invented.
-- The t[0] control is a const-key PRESENT read and rides the SAME
-- presence call: Present is not a tracked tier (no Must-Write proof
-- exists to fold from), so the runtime answer is the arbiter —
-- has(t, 0) = 1, `== nil` false, exactly what the Luas' shifted t[1]
-- answers. The in-span hole residual this row carried retired with
-- Card 34's contiguous-write law (a jump write parks instead of
-- advancing len, so a predicate-present cell is always written — the
-- dense blind spot is gone from the runtime's predicate; F2's residue
-- lives only in the compile-time proofs' blind spots, bounded by the amortized
-- span; the border is the contiguous-prefix law, not a presence
-- bound) — do not fix here. Sparse-mode tables are exact (a map miss
-- IS absence). Two Indeterminate reads compared to each other
-- (`t[i] == t[j]`) stay OUT of this slice — no nil sibling, no
-- candidate — and agree by accident (nil==nil true, 0==0 true);
-- recorded, not ruled. The scalar sibling (`x == nil` for a pinned
-- local) and `nil == nil` keep the refusal: the opening is the facts,
-- not the flag — nothing else can be lowered correctly yet. Field
-- (dot) siblings stay out of the probe record (the str lane's
-- key-lane check eats a dot read); an ABSENT dot read folds through
-- nil_reads alone. eq_folds fire on nil_reads operands ONLY — the
-- subtraction is what keeps the fold ruling and the probe ruling from
-- colliding. The probe fact is runtime-arbitrated, so the static kills
-- do not apply and Trap B's (InstanceId, NodeId) rekey concern does
-- not arise — noted, not acted on. The null-table answer is has=false
-- (the read zero-fills there; the probe answers absent) — RATIFIED by
-- the lead (Q14 CLOSED, T3B-rulings.md §3.E; the law stands in
-- alm_tbl_has's doc comments, no fatal).
-- The fold lines close the slice's other half: a PROVEN-ABSENT
-- operand folds at the checker (13d extended to the literal —
-- absent == nil true, ~= nil false, nil == t[2] the same ruling from
-- the other operand order). The subtraction is the receipt: the fold
-- and the probe rulings ride one file without colliding.
local t = {10, 20}
local j = 100
print(t[j] == nil)
print(t[0] == nil)
print(t[2] == nil)
print(t[2] ~= nil)
print(nil == t[2])
