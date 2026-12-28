-- Card 4 (S11.2): the non-owning half of the lane. a's initializer is
-- a call (a ret-read capture), so its cell is minted contains_tables-
-- clear (Card 6's classification) — the runtime's store reclaims
-- nothing, and the walk's free fact (frees: keeps: r) had no consumer
-- on the cell route: the housing leaked behind the borrower. The
-- planned free now fires unboxed through the cell's slot
-- (table_free_except with the keep) — the same lane Card 6 built for
-- the rebind. lua5.4 (base-1) prints 5; rc 0, leak-free.
local function mk() return { {5} } end
local a = mk()
local r = a[0]
local g = function() a = nil end
g()
print(r[0])
