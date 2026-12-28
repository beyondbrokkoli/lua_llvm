-- Card 4 (S11.2): the keepless non-owning half. Same capture shape as
-- nil_through_closure_retread with no borrower: the walk plans a
-- keepless free (frees: with no keeps), the non-owning cell reclaims
-- nothing, and the housing plus its row leaked (2 allocations) before
-- the lane fired table_free. lua5.4 prints released; rc 0, leak-free.
local function mk() return { {5} } end
local a = mk()
local g = function() a = nil end
g()
print("released")
