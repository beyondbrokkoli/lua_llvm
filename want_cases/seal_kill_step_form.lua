-- seal_kill_step_form — Card 46's kill × proof matrix, the
-- StepBroken row in its §8 spelling: `i = 1 + i` — the literal on
-- the add's LEFT — is not the canonical increment form, so
-- guard_only_ascends refuses at the WALKER (the guard must be the
-- add's left operand) and no plan exists at all: fast=0 seal=0
-- bseal=0 reserve=0 on both surfaces (measured at f5e4619) — the
-- stores ride the checked lane, where the honest answers stand.
-- fastlane.md §8 named this form "worth knowing" with no case; this
-- is the case. The default lane prints the contiguous-write law's
-- len advance (8 vs the Luas' 7 — the catalogued split); the
-- --len=run lane answers 7.
local t = {}
local i = 0
while i < 8 do
  t[i] = i
  i = 1 + i
end
print(#t)
