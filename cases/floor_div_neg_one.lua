-- FLAGS: --floor-div=allow --div=runtime
-- EXPECT: -5	5	-5	5
-- Floor division by -1 is the negation of the dividend. The zero
-- guard used to swap 1 in for the divisor -1 and never undo it, so
-- every x // -1 answered x. INT64_MIN // -1 wraps to itself.
local y = 0 - 1
print(5 // y, -5 // y, 5 // -1, -5 // -1)
