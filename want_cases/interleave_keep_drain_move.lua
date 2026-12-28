-- interleave_keep_drain_move — Card 42, audit-#2 interleaving 4: a
-- kept (borrowed) row that the drain then moves, its owner released
-- while the borrower survives. The park at key 1 is within the
-- drain's reach of the append at 0, so drain_parked_run re-houses
-- the kept row's lane (ownership moves with the lane — the row
-- object is stable, only its container changes); t = nil releases
-- the owner, and free_tbl's sweep must skip the re-housed row
-- through the keeps list (free_tbl's own contains check — the
-- detached mark's parent-death story, verified here by measurement:
-- the sweep reclaims nothing the borrower holds, and the read
-- answers 5). The leak oracle is the exactly-once judge.
-- Frame-Table Declaration: Frame A — t (every dynamic access
-- base-exact; its one literal append t[0] holds base-exact with
-- --@), the body-local rows are Frame S (their literal stores
-- travel; the colliding row read carries the [(b)] travel mark with
-- z = 0).
local t = {}
local r = {}
r[0] = 5
local h = 1
t[h] = r
local c = 1
local b = t[c]
local w = {}
w[0] = 0
t[0] = w --@
t = nil
local z = 0
print(b[(z)])
