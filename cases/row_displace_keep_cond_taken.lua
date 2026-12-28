-- ARGS: 1
-- EXPECT: 5
-- EXPECT: 4
-- The conditional borrow, taken: the arm bound `r`, so the store finds
-- a borrower and keeps (5 = the arg table + a + its other row + the
-- new row + the kept row), and the borrower's nil-drop releases it
-- (4). (`r` is a possibly-nil name after the join, so the case reads
-- the ledger, not the row.)
local a = { {1, 2}, {3, 4} }
local r
if arg[0] == 1 then
    r = a[0]
end
a[0] = {0, 7}
print(sys_alloc_count())
r = nil
print(sys_alloc_count())
