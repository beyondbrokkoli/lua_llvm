-- Card 13d, Trap 2: a proven-nil read cannot enter a homogeneous
-- table's cells. The walk ran before the evaluation and set
-- site_elem[u] = Integer (the stored value walk-types as the read's
-- element), so the checker must refuse the store at unify — a widened
-- Any cell face would reach the lowerer's store_value with a Reg<Any>
-- against Integer cells and panic (the repr law). The refusal is the
-- zero-exception law: under --dynamic=minimal it is the dynamic-tax
-- refusal itself; under the default dynamic mode it is the same
-- conflict, because the walk's element verdict is already frozen. On
-- the default surface the store is the Integer 0 entering an Integer
-- table — accepted, and u[0] renders 0 where the Luas render nil.
local t = {10}
local u = {5}
u[0] = t[2]
print(u[0])
