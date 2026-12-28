-- EXPECT: 1	7	4
-- EXPECT: 3
-- EXPECT: 0	7	4
-- EXPECT: 3
-- What displaces the row does not matter: a moved table (1) and a
-- call's returned table (2) both ride the row store, and both keep a
-- live borrower's row. Each ledger reads 4 (a + its other row + the
-- moved-in row + the kept row) and each borrower's nil-drop releases
-- (3).
local a = { {1, 2}, {3, 4} }
local t = {0, 7}
local r = a[0]
a[0] = t
print(r[0], a[0][1], sys_alloc_count())
r = nil
print(sys_alloc_count())
local f = function()
    return {0, 7}
end
local s = a[0]
a[0] = f()
print(s[0], a[0][1], sys_alloc_count())
s = nil
print(sys_alloc_count())
