-- EXPECT: 3
-- EXPECT: 3	7	4
-- EXPECT: 3
-- An arm-bound borrower: `r` is one row or the other by the branch,
-- and both cells are displaced after the join. The release is the
-- runtime's own no-op on a row the store never marked, so one
-- conditional borrower covers both arms: the first store finds no
-- borrower holding a[0]'s row and reclaims it, the second keeps the
-- row `r` holds (4 = a + the two replacements + the kept row), and
-- the nil-drop releases it.
local a = { {1, 2}, {3, 4} }
local mode = ({0})[0]
local r
if mode == 1 then
    r = a[0]
else
    r = a[1]
end
print(sys_alloc_count())
a[0] = {0, 7}
a[1] = {8, 9}
print(r[0], a[0][1], sys_alloc_count())
r = nil
print(sys_alloc_count())
