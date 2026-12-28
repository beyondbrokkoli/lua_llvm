-- EXPECT: 1	2	0	7	5
-- EXPECT: 4
-- The displacement inside a closure's body. The walk reads a function
-- literal at its definition, so a borrower declared before it is
-- visible to the store the body will run: the keep names it, every
-- call of the closure spares the row it holds, and the borrower's
-- nil-drop releases it.
local a = { {1, 2}, {3, 4} }
local r = a[0]
local replace = function()
    a[0] = {0, 7}
end
replace()
print(r[0], r[1], a[0][0], a[0][1], sys_alloc_count())
r = nil
print(sys_alloc_count())
