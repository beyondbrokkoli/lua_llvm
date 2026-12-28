-- EXPECT: -inf	-inf
-- EXPECT: -inf
-- The sign of zero survives a move and a negation: -0.0 is a
-- value, and 1.0 / -0.0 is -inf. A move that adds 0.0 and a
-- negation written as 0.0 - x both answered +inf.
local x = -1.0 * 0.0
local y = x
print(1.0 / x, 1.0 / y)
print(1.0 / (-0.0))
