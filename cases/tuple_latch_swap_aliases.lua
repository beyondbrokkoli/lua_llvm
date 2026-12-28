-- EXPECT: 2	1
-- EXPECT_LUA54: nil	nil
-- The latch swap over table aliases: the move law admits the swap
-- because each alias moves exactly once and the rebinds land after
-- the latch.
local x = {1}
local y = {2}
do
  local t0 = y
  local t1 = x
  x = t0
  y = t1
end
print(x[0], y[0])
