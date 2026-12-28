-- Card 4 (S11.2): the same nil store with a live borrower. The walk's
-- drop_reference plans the release with r as a keep (frees: keeps: r);
-- before this card the cell route never consumed the fact — the
-- runtime's row-face store reclaimed the housing keepless and r's row
-- died `store through a released row` (rc 134) at the read. The keeps
-- now ride the store (table_set_keep): the runtime frees the housing
-- except r's row. lua5.4 (base-1) prints 5; rc 0, leak-free.
local a = { {5} }
local r = a[0]
local g = function() a = nil end
g()
print(r[0])
