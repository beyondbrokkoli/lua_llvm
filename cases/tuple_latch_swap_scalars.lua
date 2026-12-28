-- EXPECT: 2	1
-- The latch swap, hand-written: the composition 'x, y = y, x'
-- desugars into — same temps and values; the sugar emits the
-- stores right-to-left (the judge's order; distinct names never
-- observe it).
-- The oracle twin is tuple_name_swap.
local x = 1
local y = 2
do
  local t0 = y
  local t1 = x
  x = t0
  y = t1
end
print(x, y)
