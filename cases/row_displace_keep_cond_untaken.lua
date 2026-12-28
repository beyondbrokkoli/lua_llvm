-- ARGS: 0
-- EXPECT: 4
-- EXPECT: 0	7
-- EXPECT: 4
-- The conditional borrow, not taken: the walk still names `r` as the
-- store's keep, but `r` is null at the store — the runtime's compare
-- rejects the keep and the displaced row reclaims as before (4 = the
-- arg table + a + its two rows, one of them the replacement).
-- Nothing is kept that nobody holds.
local a = { {1, 2}, {3, 4} }
local r
if arg[0] == 1 then
    r = a[0]
end
a[0] = {0, 7}
print(sys_alloc_count())
print(a[0][0], a[0][1])
r = nil
print(sys_alloc_count())
