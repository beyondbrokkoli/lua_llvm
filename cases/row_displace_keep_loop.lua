-- EXPECT: 1	7	5
-- EXPECT: 3	7	5
-- EXPECT: 5	7	5
-- EXPECT: 4
-- A dynamic key: the walk cannot know which cell `a[i]` displaces, so
-- it names every borrower of the base as the store's keep — and the
-- runtime's compare spares exactly the row the borrower holds. Each
-- trip's borrower is born and dies inside the loop body, so the kept
-- row releases at the body's exit: the ledger holds at 5 every trip
-- (a + the two current rows + the new row + the kept row) and falls to
-- 4 after the loop.
local a = { {1, 2}, {3, 4}, {5, 6} }
local i = 0
while i < 3 do
    local r = a[i]
    a[i] = {i, 7}
    print(r[0], a[i][1], sys_alloc_count())
    i = i + 1
end
print(sys_alloc_count())
