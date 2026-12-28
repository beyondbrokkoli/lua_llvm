-- lane_proof_by_site — Card 45 (P3): the fill proof was keyed by
-- BARE NAME, and choose_len fetched it by the site's birth name — so
-- the second table (t = {} rebind, filled through the moved alias v)
-- rode the FIRST table's prefix run through the shared name `t`:
-- --len=run stamped len 5 where the Luas print 4. The law: a proof
-- is a property of an allocation site — two tables are the same
-- table exactly when their sites are equal — so the second table
-- takes the checked lane and answers 4 on the run surface. The
-- default lane keeps the catalogued reserve split (the second loop's
-- reserve stamps 5). Before (at HEAD 9798651): default `5`,
-- --len=run `5` (defect, IR fast=1 seal=1 bseal=1). The P4 control
-- twin (a fresh table named u) was already right at `4` and is
-- unmoved by the law.
local t = {}
local i = 0
while i < 8 do
  t[i] = i
  i = i + 1
end
t = {}
local v = t
local j = 1
while j < 5 do
  v[j] = j
  j = j + 1
end
print(#v)
