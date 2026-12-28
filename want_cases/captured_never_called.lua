-- S9.7b member: a closure never called. g captures y but never runs;
-- the double free is exit work only — the cell claims the row the
-- housing's tree frees (Card 5's root cause), with no call site.
local x = { {1}, {2} }
local y = x[0]
local g = function() return y[0] end
print(x[1][0])
