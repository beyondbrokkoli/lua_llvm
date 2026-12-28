-- EXPECT: 1	6
-- EXPECT: 5	6	7
-- EXPECT: 7
-- Nested rows. (1) A row read two levels down (`a[0][0]`) is kept when
-- its own cell is displaced (6 = a + its two rows + the two inner
-- rows + the kept one). (2) A row read through a borrower (`s =
-- outer[0]`, `outer` itself a borrowed row) is kept when `outer[0]`
-- displaces it — the store's cell is the row `outer` names (7 with
-- the replacement). Both borrowers release at the root drain.
local a = { { {1, 2} }, { {3} } }
local r = a[0][0]
a[0][0] = {5, 6}
print(r[0], sys_alloc_count())
local outer = a[0]
local s = outer[0]
outer[0] = {7, 8}
print(s[0], s[1], sys_alloc_count())
print(sys_alloc_count())
