-- FLAGS: --div=const
-- EXPECT: -5	-7	-2	0
-- EXPECT: -9223372036854775808	13	6	1
-- Constant integer division on the default surface: the divisor
-- folds, the lowering is trap-free by construction, and the lock
-- carries no zero guard. x // -1 is the wrapping negation and
-- INT64_MIN // -1 wraps to itself, as in Lua 5.4; LuaJIT has no '//'
-- at all, so the case rides the flagged lane.
local x = 13
print(x // -3, x // -2, x % -3, x % 1)
print((-9223372036854775807 - 1) // -1, x // 1, x // 2, x % 4)
