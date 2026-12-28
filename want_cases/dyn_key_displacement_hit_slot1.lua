-- Card 7 (S14, F2): the hit spelling with the borrower in slot 1 —
-- the trade's "in either slot" half. Symmetric with
-- dyn_key_displacement_hit (the borrower in slot 0): the dynamic key
-- hits the borrowed row, the program was correct and leak-free at
-- HEAD, and the refusal now takes it with the same wording. Under the
-- shift routing the Luas would print 2 for the shifted spelling
-- (r = a[2], the store at [2]); the compile-time refusal refuses
-- before any lane runs, so the pin is the refusal on every lane.
local a = { {1}, {2} }
local r = a[1]
local f = function(t, i) t[i] = {0, 7} end
f(a, 1)
print(r[0])
