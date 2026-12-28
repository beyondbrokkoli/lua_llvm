-- S9.7b member: two closures sharing the borrower. g and h each box y
-- into their own cell; the row is claimed twice over and freed twice
-- at exit (Card 5's root cause). Both closures read the same slot —
-- the shape is the two cells, not the slots.
local x = { {1}, {2} }
local y = x[0]
local g = function() return y[0] end
local h = function() return y[0] end
print(g(), h())
