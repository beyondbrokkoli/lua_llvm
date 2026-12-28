-- Card 7 (S14, F2): the upvalue route's dynamic-key displacement with
-- the borrower declared AFTER the closure (closure_store_
-- later_borrower's dynamic twin). The walk descends into the closure
-- body at its definition, before the borrower exists, so the root
-- path finds no borrower and plans no Name keep; the slot keep cannot
-- cover the dynamic key; the call site claims the borrower at the
-- None key and the refusal takes it — the same class as the param
-- route. At HEAD the slot keep rode the None key: with k = 0 the hit
-- spelling was correct and leak-free, with k = 1 (this spelling) the
-- displaced row leaked one allocation. Both sides of that pair now
-- refuse; the measured trade includes this twin.
local a = { {1}, {2} }
local k = 1
local g = function() a[k] = {0, 7} end
local r = a[0]
g()
print(r[0])
