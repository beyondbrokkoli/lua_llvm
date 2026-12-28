-- Tier 3b (nil-presence-design §2, the two-probe eq — the lead's
-- finalized sheet, Q13 CLOSED): the mixed shape and the fold's
-- read-sibling collision, closed. u[2] is proven absent (the ctor
-- wrote slot 0, slot 2 never, no dynamic write, no escape) and t[j] is
-- an Indeterminate read — the 13d fold baked nil OP sibling from
-- t[j]'s elem FACE (Int), but an Indeterminate read can BE nil at
-- runtime: t[j] == u[2] folded false where the Luas answer nil == nil's
-- true, and ~= baked true where they answer false — measured live,
-- toggle-only, since Card 17's landing. Card 21 sharpens the fold's
-- gate: a READ sibling (bracket or dot) that is not itself proven
-- absent keeps the fold from firing — the fold's pinned-scalar law
-- stays exact for non-read siblings only (a pinned scalar is never
-- nil; a call returning a pinned scalar lowers in source order and
-- keeps its fold, nil_minimal_absent's own line). The mixed comparison
-- is the two-probe tree's own REDUCTION: the absent side IS the nil
-- value (13d's law), so the answer is the surviving read's presence
-- alone — has == 0 IS `t[j] == u[2]`, its negation IS `t[j] ~= u[2]`
-- (the Card 17 probe's own mint). The absent side lowers through its
-- own consume (the nil value; it never touches the table) and its mint
-- is discarded — a side effect it cannot carry, since the walk's
-- absence record requires a name base. The both-absent control keeps
-- the fold (t[2] == u[2] answers nil == nil's true as a constant —
-- nil_minimal_absent's own line, byte-identical). The present-zero
-- line (t[0] == u[2]) used to ride the fold's accidentally-right false;
-- the reduction answers it honestly now (present, so false). The dot
-- sibling: a Field read stays out of every record (the str lane), so
-- the mixed shape with a Field sibling now REFUSES at the cross-type
-- law (Integer vs Any) — the honest loud outcome where the fold used
-- to bake a wrong constant silently (measured: the Luas print true).
-- The default lane keeps the zero-render law (the comparison consumes
-- the rendered zeros — the catalogued zero-render-absent split); the
-- toggle lane must AGREE with the Luas outright (a flag lane takes no
-- pardon). Base parity rides the shift: the base-1 lane reads t[101]
-- absent, t[1] holding 0, t[3] absent on u — the same answers on the
-- same slots.
local t = {}
t[0] = 0
t[1] = 10
local u = {1}
local j = 100
print(t[j] == u[2])
print(t[j] ~= u[2])
print(t[0] == u[2])
print(t[2] == u[2])
