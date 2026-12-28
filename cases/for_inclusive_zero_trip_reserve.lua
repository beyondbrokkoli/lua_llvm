-- FLAGS: --for-limit=inclusive
-- EXPECT: 6
-- EXPECT: nil
-- EXPECT: 1
-- The inclusive zero-trip reserve (extends the exclusive zero-trip
-- law pinned by zero_trip_reserve_without_fill.lua): a
-- zero-trip loop needs start > limit (`for i = 6, 5`); the pre-header
-- reserve still fires from static shape and the latched bound raises
-- the border to limit + 1 = 6 — one cell over the exclusive reserve —
-- with zero stores. Not a leak: the same latched bound a one-trip
-- `for i = 5, 5` would size, and the off-by-one ledger stays legible.
-- RE-DERIVED by Card 28 (D2-rulings.md): the reserved-but-unwritten
-- t[5] answers ABSENT (nil, Lua's own answer) — pre-split it answered
-- the in-span zero of the reserve hole Card 28 killed.
local t = {}
for i = 6, 5 do
  t[i] = i
end
print(#t)
print(t[5])
print(sys_alloc_count())
