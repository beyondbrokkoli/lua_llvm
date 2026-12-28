-- NaN64 (Card 15): the i64 edges survive the pool. 9223372036854775807
-- and -9223372036854775807 - 1 are far outside the inline i48 window;
-- in Table<Any> cells they intern as BigInts and round-trip through a
-- read-and-restore (t[3] = x) with no precision loss, no float
-- fallback. Pointer-identity equality holds within a value (the pool is
-- content-addressed) and fails across values.
local big = 9223372036854775807
local small = -9223372036854775807 - 1
local t = {}
t[0] = big
t[1] = small
t[2] = "s"
local x = t[0]
t[3] = x
print(t[0])
print(t[1])
print(t[3])
print(t[0] == t[0], t[0] == t[3], t[0] == t[1])
