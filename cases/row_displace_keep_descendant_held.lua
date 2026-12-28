-- EXPECT: 1	1	9	5
-- EXPECT: 5
-- EXPECT: 3
-- The descendant whose base is surely held. `outer` borrows a[0]'s row
-- and `s` a row inside it; the store keeps the row whole in `outer`'s
-- name, so `s`'s row stays housed and `s` is no second borrower of
-- it — named anyway, its release at the drain would have reached a row
-- `outer`'s release freed first. `s`'s nil-drop releases nothing (5
-- stands: a + the kept row + its row + the replacement + the
-- replacement's row); `outer`'s frees the kept row with everything it
-- houses (3).
local a = { { {1} } }
local outer = a[0]
local s = outer[0]
a[0] = { {9} }
print(s[0], outer[0][0], a[0][0][0], sys_alloc_count())
s = nil
print(sys_alloc_count())
outer = nil
print(sys_alloc_count())
