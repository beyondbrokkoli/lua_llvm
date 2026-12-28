-- nil_minimal_any_cell_eq — the Table<Any> nil-tag probe face (Card
-- 25; Q6's ruling, D1-rulings.md §3).
--
-- A PRESENT Table<Any> cell can hold the nil VALUE: `a[0] = t[2]` with
-- t[2] proven absent types the RHS Any (the nil_read consume) and the
-- store LANDS ALM_ANY_NIL — the cell exists, the border covers it, and
-- the NaN64 lane carries the nil tag. The presence answer (alm_tbl_has)
-- cannot see the tag: the Card 17 probe answered `a[0] == nil` false
-- and the Card 21 mixed reduction answered `a[0] == u[2]` false where
-- the Luas answer nil == nil's true — measured live at Card 21, RULED
-- by Q6: F2 narrows to UNBOXED cells (there a nil cannot even be
-- stored, so presence alone stays exact), and the Any face gains the
-- nil-tag check — the probe lowers through the guarded diamond and the
-- present path inspects the loaded cell against ALM_ANY_NIL with
-- alm_any_eq (the Card 15 symbol: nil == nil true, cross-tag false).
-- ZERO new IR variants, ZERO new runtime symbols. The in-span hole
-- retired with Card 34's contiguous-write law (a jump write parks, so
-- a predicate-present cell is always a stored span cell or a parked
-- map entry — the "never-written cell is the zero word" residue is
-- unconstructible; nil_minimal_in_span_hole pins the retirement).
-- The faces, one per printed line:
--   a[0] == nil     — the probe face on the tagged cell: true (the
--                     pre-Card-25 answer was false — the residual).
--   a[0] ~= nil     — the negated face: false (pre: true).
--   a[1] == nil     — the present non-nil control: false. The ctor's
--                     "s" cell rides the same diamond and the tag
--                     compare answers cross-tag false.
--   a[2] == nil     — the absent control: PROVEN absent (the ctor
--                     extent is keys 0..1), so this FOLDS at the
--                     checker (13d) and never reaches the runtime —
--                     the fold/probe boundary on the Any face.
--   a[0] == u[2]    — the two-probe mixed reduction: u[2] is proven
--                     absent, so the absent side IS the nil value
--                     (13d's law) and the surviving read's nil-ness
--                     answers — true (pre: false — the second half of
--                     the residual).
--   a[0] == a[0]    — the both-present tree control on the tagged
--                     cell: both cells load and alm_any_eq answers
--                     nil == nil's true (pre-existing correct — must
--                     not regress).
--   print(a[0])     — the box-exit control: the VALUE rides the
--                     diamond's present path, so the tagged cell
--                     printed nil before this card and must still
--                     print nil (no regression).
-- The base-1 twin is byte-identical under the shift: t[3] and u[3]
-- stay absent (the ctor extents are 2), a[1] takes the nil store, and
-- every answer is slot-independent.
local t = {10, 20}
local u = {10, 20}
local a = {1, "s"}
a[0] = t[2]
print(a[0] == nil)
print(a[0] ~= nil)
print(a[1] == nil)
print(a[2] == nil)
print(a[0] == u[2])
print(a[0] == a[0])
print(a[0])
