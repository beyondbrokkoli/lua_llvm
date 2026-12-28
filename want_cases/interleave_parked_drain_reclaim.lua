-- interleave_parked_drain_reclaim — Card 42, audit-#2 interleaving 1:
-- a stale parked owned row covered by the catch-up drain, later
-- overwritten through the checked lane. The reverse fill parks rows
-- above the cursor; the append at 0 fires drain_parked_run, which
-- re-houses the parked run into the span with ownership MOVING (no
-- reclaim — the parked row is not displaced, it is re-housed); the
-- overwrite of the re-housed slot then displaces for real and
-- reclaim_displaced_child must free exactly once. The leak oracle is
-- armed on every run: a double free dies the quarantined fatal, a
-- missed free dies the leak verdict — the green pin is the
-- exactly-once receipt. Frame-Table Declaration: Frame A — t (the
-- interleave's subject: every dynamic access base-exact on both
-- sides; its one literal append t[0] holds base-exact with --@), the
-- body-local rows are Frame S (their literal stores r[0] travel to
-- the base-1 spelling; the colliding row reads carry the [(b)] travel
-- mark with b = 0).
local t = {}
local i = 2
while i >= 1 do
  local r = {}
  r[0] = i
  t[i] = r
  i = i - 1
end
local w = {}
w[0] = 0
t[0] = w --@
local x = {}
x[0] = 7
local d = 1
t[d] = x
local a = 0
local b = 0
local c = 2
print(t[a][(b)])
print(t[d][(b)])
print(t[c][(b)])
