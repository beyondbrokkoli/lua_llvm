-- contiguous_write_trap — the trap face on a parked gap (Card 34; D3).
-- t[5] = 2 parks (key 5 > len 1), so t[j] with j = 3 is ABSENT at the
-- runtime: the walk records the read as a trap candidate (the numeric
-- pair), the lowerer mints alm_tbl_get_trap, and the fatal fires
-- EXACTLY where the plain get would zero-fill — the Lua-worded
-- nil-arithmetic death the Luas die on the same line. Before the law
-- the trap was DEFEATED here: the jump write had advanced len to 6,
-- the trap's span predicate answered PRESENT, and the arithmetic
-- computed with the zeroed cell (1 printed where the Luas die).
local t = {}
t[0] = 1
t[5] = 2
local j = 3
print(t[j] + 1)
