-- Card 7 (S14, F2): the dynamic-key displacement of a record with a
-- live borrower. The callee's store key is the parameter i — the walk
-- records the displaced key as None — and the call site claims a
-- borrower at that None key (any live borrower of the record counts).
-- Through Card 6's 12-08 state the slot keep planned on the None key
-- and spared whatever row the runtime key displaced: with i = 1 the
-- displaced row is nobody's (the borrower holds slot 0), so the spared
-- row had no releaser and leaked — accept, right print, rc 0, one
-- allocation leaked at exit. The slot keep now requires a constant
-- key; the None-key displacement takes the call-site refusal instead.
-- The same program with the key hitting the borrowed row is
-- dyn_key_displacement_hit; with no borrower,
-- dyn_key_displacement_no_borrower.
local a = { {1}, {2} }
local r = a[0]
local f = function(t, i) t[i] = {0, 7} end
f(a, 1)
print(r[0])
