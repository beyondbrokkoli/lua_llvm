-- EXPECT: 5
-- EXPECT: nil	nil	nil	nil	nil
-- EXPECT: 1
-- The pre-header reserve is minted from static loop shape, so it fires
-- even when the guard fails on its first test (`for i = 5, 5` is
-- zero-trip under the exclusive default) — size without fill. The
-- border rises to the latched bound 5 with zero stores, and the table
-- is the one allocation. RE-DERIVED by Card 28 (D2-rulings.md, the
-- cap/span_len split): the reserve bumps cap and border only, so the
-- reserved-but-unwritten slots answer ABSENT — nil on the default
-- surface, the zero-render law under --nil=zero — which is Lua's own
-- answer; pre-split they answered the in-span zero (the reserve hole,
-- the law Card 28 killed). #t is the border face, untouched. The
-- inclusive twin is pinned by for_inclusive_zero_trip_reserve.lua.
local t = {}
local n = 5
for i = 5, n do
  t[i] = i
end
print(#t)
print(t[0], t[1], t[2], t[3], t[4])
print(sys_alloc_count())
