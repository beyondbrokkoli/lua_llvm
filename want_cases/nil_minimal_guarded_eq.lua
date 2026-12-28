-- Tier 3b (nil-presence-design §2, the guarded value — the lead's
-- finalized sheet, Q12 CLOSED): the eq-scalar face. An Indeterminate
-- read compared against a NEVER-NIL scalar answers Lua's semantics
-- without boxing: the zero-fill miss would answer the COMPARISON (0 ==
-- 0's true where the Luas answer nil == 0's false — measured live on
-- both lanes before the card), so the eq lowers through
-- lower_guarded_read — obj and key lowered ONCE, the sibling EAGERLY
-- (source order: obj, key, sibling, probe — f()'s print rides every
-- lane before the answer), the presence call alm_tbl_has (Card 16's
-- zero-fill predicate read as its complement — one law, two faces; no
-- second predicate), and the diamond: present compares the plain typed
-- load (zero boxing — the comparison never touches a dynamic cell),
-- absent bakes the nil comparison's own answer (false for ==, true for
-- ~=). THE SIBLING GATE IS THE SOUNDNESS LAW: the absent path is a
-- constant only when the sibling is never nil at runtime — a pinned
-- scalar or a table value; an Any/Unknown/Pending sibling can BE nil
-- (nil == nil is true where the diamond would bake false), so it keeps
-- the plain path; a Nil sibling is the probe's record (Card 17 — the
-- probe and this face are disjoint by construction); an Index or Field
-- sibling is a READ whose own zero-fill would poison the comparison —
-- the 2-probe tree is Card 21's, not a 1-probe diamond's. The t[0]
-- control is a const-key PRESENT read and rides the same diamond:
-- Present is not a tracked tier, so no compile-time fold exists to
-- replace the call — the runtime answer is the arbiter. The in-span
-- hole residual this row carried retired with Card 34's
-- contiguous-write law (a jump write parks; a predicate-present cell
-- is always written). The operand order is the same face from the other side
-- (0 == t[j] records the read the same way). The default lane keeps
-- the zero-render law (the comparison consumes the rendered zero — the
-- catalogued zero-render-absent split, the same divergence
-- nil_minimal_absent pins); the toggle lane must AGREE with the Luas
-- outright (a flag lane takes no pardon). Base parity rides the shift:
-- the base-1 lane reads t[101] absent and t[1] present — the same
-- answers on the same slots.
local t = {10, 20}
local j = 100
print(t[j] == 0)
print(t[j] ~= 0)
print(t[0] == 0)
print(0 == t[j])
local function f()
  print("side")
  return 0
end
print(t[j] == f())
