-- EXPECT: 1	7
-- The displacement keep's boundary, kept visible: the walk reads a
-- function literal at its definition, where a parameter carries no
-- aliases — so a store through a parameter (`t[0] = {…}`) names no
-- borrower, and the row the caller still holds is reclaimed. The
-- judge prints 1 7. The plain twin (row_displace_keep) is kept; the
-- per-call param alias the shape waited on landed (Cards 6/8b of the
-- S9/S10 queue); flipped 12-06 in the bridge, relocked the same day.
local a = { {1, 2}, {3, 4} }
local replace = function(t)
    t[0] = {0, 7}
end
local r = a[0]
replace(a)
print(r[0], a[0][1])
