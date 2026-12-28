-- EXPECT: 1	4
-- EXPECT: 3
-- EXPECT: 4
-- EXPECT: 3
-- EXPECT: 3	6
-- EXPECT: 3
-- The borrower's releases, each with its ledger. (1) A scope's exit:
-- `r` dies at the do block's end and the kept row dies with it
-- (4 -> 3). (2) A rebind: `r = a[1]` releases the kept row before the
-- name takes the housed one (4 -> 3). (3) A second displacement of the
-- same cell: the row no borrower holds reclaims as before (3 stands:
-- a + its other row + the newest row).
local a = { {1, 2}, {3, 4} }
do
    local r = a[0]
    a[0] = {0, 7}
    print(r[0], sys_alloc_count())
end
print(sys_alloc_count())
local r = a[0]
a[0] = {5, 6}
print(sys_alloc_count())
r = a[1]
print(sys_alloc_count())
print(r[0], a[0][1])
a[0] = {8, 9}
print(sys_alloc_count())
