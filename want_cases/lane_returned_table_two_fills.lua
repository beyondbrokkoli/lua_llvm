-- lane_returned_table_two_fills — Card 45 (P22): two fills of ONE
-- table under TWO names — mk() fills its local u [0..10) and returns
-- it; the caller binds t and fills t[0..4). Both claims proved
-- sole_writer because the count was keyed by NAME (u and t each
-- counted 1), so the caller's exit border seal stamped border 3 over
-- the true 9 (the audit-#3 question: two proved fills disagree —
-- the seal's plain assignment assumed a zero prior border). The law:
-- the claims are counted per ALLOCATION SITE — two fills of one
-- table under two names are two claims on one site and neither
-- proofs; both fills ride the checked lane and # stays the honest 9.
-- Before (at HEAD 9798651): default `10` (the reserve law),
-- --len=run `3` (defect, IR fast=1 seal=2 bseal=2).
local function mk()
  local u = {}
  local i = 0
  while i < 10 do
    u[i] = i
    i = i + 1
  end
  return u
end
local t = mk()
local j = 0
while j < 4 do
  t[j] = j
  j = j + 1
end
print(#t)
