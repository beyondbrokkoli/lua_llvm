-- seal_kill_late_guard — Card 46's kill × proof matrix, the
-- late-guard-write row: the inner loop's guard reassigned after the
-- inner loop completes, while the outer loop is still live —
-- note_late_assignment poisons the completed claim (ClaimState
-- Poisoned in the card's model): the mints die, no seal, no proof.
-- Measured at f5e4619: fast=0 seal=0 bseal=0 with the reserve
-- surviving (the plan is the walker's; the poison is the lane's) on
-- both surfaces. The default lane keeps the catalogued reserve
-- split (5 vs the Luas' 4); the --len=run lane answers the honest 4.
local t = {}
local j = 0
while j < 3 do
  local i = 0
  while i < 5 do
    t[i] = i
    i = i + 1
  end
  i = 2
  j = j + 1
end
print(#t)
