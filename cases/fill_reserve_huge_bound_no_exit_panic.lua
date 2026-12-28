-- EXPECT_PANIC: table allocation of 18446744073709551615 bytes failed
-- The retained abort: a fill loop with an unfillable bound and no
-- early exit still rides the lane — the pre-header reserve of the raw
-- bound dies diagnosed before the first store (exit via SIGABRT).
-- The early-exit twin (fill_reserve_huge_bound_panic) declines the
-- lane instead; this pin holds the remaining law: no early exit, no
-- decline.
local t = {}
local i = 0
while i < 9223372036854775807 do
  t[i] = i
  i = i + 1
end
print(#t)
