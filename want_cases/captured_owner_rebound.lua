-- S9.7b member: a captured owner rebound to another owner's table. y
-- owns its own housing and is captured (the cell owns y's row); the
-- rebind y = x[0] stores a row that x's housing tree still owns into
-- the cell — the cell's owning walk frees it at exit after x's tree
-- already did (Card 5's root cause, owner side). Rebinding to a fresh
-- constructor or to a whole moved housing (y = x) is clean — the move
-- transfers ownership — so the shape needs the borrowed row.
local x = { {1}, {2} }
local y = {3, 4}
local g = function() return y end
y = x[0]
print(g()[0])
