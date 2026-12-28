-- S9.7b member: a store through the captured borrower. y borrows the
-- row-of-rows x[0]; g captures y and stores a row through y's slot
-- inside the closure; the displaced row {1} is freed by the store's
-- displacement and again by x's tree at exit (Card 5's root cause,
-- store-side).
local x = { { {1} }, { {2} } }
local y = x[0]
local g = function() y[0] = {9} end
g()
print(x[0][0][0])
