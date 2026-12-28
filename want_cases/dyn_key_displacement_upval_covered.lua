-- Card 7 (S14, F2): the upvalue route's dynamic-key displacement with
-- the borrower declared BEFORE the closure. The letter did not know
-- this shape (it predates the measurement): inside the closure the
-- captured record's claimed shape carries the borrower's ghost, so
-- plan_displacement_keep's root path finds the borrower by name and
-- plans the PRECISE Name keep — it spares the borrower's actual row
-- whatever key the runtime hits, and any other displaced row is freed
-- keepless. Clean in both slots at HEAD, clean here: the card's
-- change records that cover in fn_keeps_displace so the call-site
-- refusal yields on it (the slot keep's constant-key requirement
-- would otherwise refuse a correct, leak-free program). This case
-- holds the non-regression: the Name keep, not the slot keep, is what
-- covers the upvalue route's dynamic key.
local a = { {1}, {2} }
local r = a[0]
local k = 0
local g = function() a[k] = {0, 7} end
g()
print(r[0])
