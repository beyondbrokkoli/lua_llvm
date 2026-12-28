-- EXPECT: 1	2	7	6
-- EXPECT: 5
-- EXPECT: 9
-- A borrowed row INSIDE the displaced row. `inner` latches a[0]'s own
-- first row; the store replaces a[0], and the displaced row's deep
-- free reclaims that row and its other rows — except the one a live
-- binding still borrows. The walk follows the lend (a ghost whose base
-- is a ghost reads a cell of the row that ghost lent), the runtime's
-- deep free spares the borrowed descendant at any depth and marks it,
-- and the borrower's death releases it.
-- The ledger: 6 = a + its other row + that row's row + the replacement
-- + the replacement's row + the kept one; the nil-drop releases it
-- (5); the cell reads the replacement (9).
local a = { { {1, 2}, {3} }, { {4} } }
local inner = a[0][0]
a[0] = { {9, 7} }
print(inner[0], inner[1], a[0][0][1], sys_alloc_count())
inner = nil
print(sys_alloc_count())
print(a[0][0][0])
