-- Tier 3b (nil-presence-design §2, the two-probe eq — the lead's
-- finalized sheet, Q13 CLOSED): the both-Indeterminate comparison. Two
-- bracket reads compared to each other under == / ~= have no nil
-- sibling and no candidate on the plain path — both loads zero-fill
-- their misses and the zeros ANSWER the comparison (t[j] == t[0] with
-- t[0] holding 0 answered 0 == 0's true where the Luas answer
-- nil == 0's false — measured live on BOTH lanes before the card:
-- true/true/false/false/true against the Luas' false/false/true/false/
-- true). The walk records the EQ node with its two operand nodes
-- (two_probe_eqs — Card 21's own family, the accumulator carrying the
-- pair so the evaluation can consult nil_reads), and the lowerer lowers
-- the eq through lower_two_probe_eq: BOTH (obj, key) pairs EAGERLY in
-- source order before any probe (the guarded-value contract, both
-- sides of it), then the 2-probe tree — presence parity first
-- (has_l == has_r answering the scalar/nil comparison's own answer
-- when one side is present and one absent: false for ==, true for ~=),
-- both absent baking nil == nil's true, both present loading and
-- comparing the plain typed cells (zero boxing — the comparison never
-- touches a dynamic cell; the faces are the checker's compatible pair,
-- the cross-type law untouched: a cross-scalar face pair keeps the
-- checker's refusal, the set stays a lowering fact, never a static
-- proof — Q15). ZERO new IR variants, ZERO new runtime symbols — the
-- tree is table_has + Branch + the plain typed get. The ~= face is the
-- eq-then-not at the leaves (mismatch bakes true, both-absent bakes
-- false, the present cells compare unequal). t[j] == t[j] is the
-- identity control: the tree answers it true on every shape (same
-- pair, same state — parity holds, nil == nil, v == v). The in-span
-- hole residual this row carried retired with Card 34's
-- contiguous-write law (a jump write parks; a predicate-present cell
-- is always written). A present Table<Any> cell can hold the nil
-- VALUE (ALM_ANY_NIL) — the probe's own pre-existing residual class,
-- the presence answer is the arbiter there too (recorded, not
-- widened). The default lane keeps the zero-render law (the
-- comparison consumes the rendered zeros — the catalogued
-- zero-render-absent split, the same divergence nil_minimal_absent
-- pins); the toggle lane must AGREE with the Luas outright (a flag
-- lane takes no pardon). Base parity rides the shift: the base-1 lane
-- reads t[101] absent, t[1] holding 0 and t[2] holding 10 — the same
-- answers on the same slots.
local t = {}
t[0] = 0
t[1] = 10
local j = 100
print(t[j] == t[0])
print(t[0] == t[j])
print(t[j] ~= t[0])
print(t[j] == t[1])
print(t[j] == t[j])
