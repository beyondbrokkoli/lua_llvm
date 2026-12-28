-- EXPECT: 1	2
-- EXPECT: 0	7
-- EXPECT: 4
-- EXPECT: 3
-- EXPECT: 7
-- The displacement keep. A store that displaces a row a live binding
-- still borrows spares that row: `r` latches a[0]'s row, the next
-- store replaces the row in its cell — and the row survives, because
-- the store is a free-except-keep of the old row (the mechanism
-- `local r = a[0]; a = nil` already rides, moved onto the store). The
-- runtime marks a spared row, and the borrower's death releases it.
-- Both Luas answer the same (their GC keeps the old row alive).
-- The ledger: 4 = a + its other row + the new row + the kept row; the
-- borrower's nil-drop releases the kept row (3); the housing's cell
-- reads the replacement (7).
local a = { {1, 2}, {3, 4} }
local r = a[0]
a[0] = {0, 7}
print(r[0], r[1])
print(a[0][0], a[0][1])
print(sys_alloc_count())
r = nil
print(sys_alloc_count())
print(a[0][1])
