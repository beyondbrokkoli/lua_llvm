-- freed_header_len_read — Card 54: the length face reads a released
-- row's header. f replaces a's row through an identity the walk cannot
-- see through, so r is a borrower the runtime never kept: the row is
-- freed, and under the quarantine its header stays readable with only
-- esize marked. #r rides alm_tbl_len, which must consult that mark.
-- At the Card 54 baseline it did not: it read the stale border and
-- printed 1 — the Luas' own answer, by accident. The Luas keep the row
-- alive through r and print 1; alm names the release and dies.
local a = { {1} }
local r = a[0]
local id = function(t) return t end
local f = function(t) t[0] = {0, 7} end
f(id(a))
local z = {9}
print(#r)
