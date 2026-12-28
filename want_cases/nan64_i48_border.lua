-- NaN64 (Card 15): the inline-i48 / BigInt boundary, by value. The
-- string store widens the row to Table<Any>, so every int here rides
-- alm_any_from_int: 2^47-1 and -2^47 are the last inline i48s, 2^47 and
-- -2^47-1 the first BigInts — minted only when ((v << 16) >> 16) != v,
-- interned into the process-wide pool. The pins: the four boundary
-- values print exactly (no float fallback, no precision loss) and the
-- pool's pointer-identity equality answers true == true, false for the
-- distinct values, true for the negative BigInt against itself.
local t = {}
t[0] = 140737488355327
t[1] = -140737488355328
t[2] = 140737488355328
t[3] = -140737488355329
t[4] = "s"
print(t[0])
print(t[1])
print(t[2])
print(t[3])
print(t[0] == t[0])
print(t[2] == t[2])
print(t[2] == t[3])
print(t[3] == t[3])
