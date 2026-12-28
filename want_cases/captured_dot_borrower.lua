-- S9.7b member: the dot-source borrower. y borrows the row x.n holds;
-- g captures y; at exit the housing's tree and the captured cell's
-- owning walk both free the same row (Card 5's root cause).
local x = { n = {1, 2} }
local y = x.n
local g = function() return y[0] end
print(g())
