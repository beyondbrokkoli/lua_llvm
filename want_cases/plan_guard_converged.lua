-- plan_guard_converged — Card 47's stale-plan pin (A.7(2)): the
-- guard i is provably non-negative when the loop is first detected
-- (the mid-walk num_assigns read saw only the decl — each pass's
-- decl REPLACE wipes the earlier passes' appends) and NOT afterwards
-- (i = n - 15 lands textually after the loop). At HEAD the plan
-- minted anyway and survived: the reserve and its fast arm stayed in
-- the IR on facts the converged walk refuses. The law: the plan is
-- derived from the CONVERGED walk — the recorded pass only records
-- the candidate loops (with their loop-point scopes); the gates
-- re-run on the converged per-binding facts, so no plan survives a
-- later refusal. Measured at 5da1b84: --dump-ir reserve=1 fast=1 on
-- both surfaces (the stale plan); after: reserve=0 fast=0, the
-- stores ride the checked lane, the outputs are unmoved (the
-- contiguous appends answer len honestly). The default lane keeps
-- the catalogued reserve... no reserve any more — the default's 4
-- is the appends' len against the Luas' 3 — the catalogued
-- len-reserve-base0 split; the --len=run lane answers 3.
local t = {}
local n = 4
local i = 0
while i < n do
  t[i] = i
  i = i + 1
end
i = n - 15
print(#t)
