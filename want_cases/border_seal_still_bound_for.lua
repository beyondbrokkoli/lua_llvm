-- border_seal_still_bound_for — the still-bound law on the numeric-for
-- spelling (Card 69): `for j = 0, n - 1` desugars to a while loop whose
-- bound is the latch, re-evaluated with n on every entry of the
-- enclosing loop. At ff1fa2e the --len=run lane answered 5 1 1 where
-- the Luas print 7 1 1. The latch is a local declared inside the
-- enclosing body and never exact on every entry, so the proof dies.
-- Graded on the inclusive-limit surface alone — the Luas' own for law.
local t = {}
local n = 8
for i = 1, 3 do
  for j = 0, n - 1 do
    t[j] = 1
  end
  n = n - 1
end
print(#t, t[6], t[7]) --@
