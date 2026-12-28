-- EXPECT_PANIC: reserve overflow (bound=9223372036854775807, offset=5)
-- The retained abort for widened reserves: a fill loop whose
-- bound + K_eff overflows i64 and has no early exit still rides the
-- fast lane, so the checked pre-header widening dies diagnosed before
-- the first unchecked store. The early-exit twin
-- (fill_reserve_offset_wrap_panic) declines the lane instead.
local t = {}
local i = 0
while i < 9223372036854775807 do
  t[i + 5] = i
  i = i + 1
end
print(#t)
