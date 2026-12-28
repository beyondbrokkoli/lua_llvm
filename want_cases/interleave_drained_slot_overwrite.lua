-- interleave_drained_slot_overwrite — Card 42, audit-#2 interleaving
-- 2: a drained row whose span slot is later overwritten by a checked
-- owned-row store. The parked row at key 3 sits beyond three
-- appends; the third append's drain pulls it into the span (the map
-- entry removed, the lane re-housed); the overwrite of that slot
-- displaces the drained row — one free, at the reclaim. The leak
-- oracle is the exactly-once judge. Frame-Table Declaration: Frame A
-- — t (every access dynamic, base-exact on both sides), the
-- body-local rows are Frame S (their literal stores travel; the
-- colliding row reads carry the [(b)] travel mark with b = 0).
local t = {}
local r = {}
r[0] = 5
local h = 3
t[h] = r
local i = 0
while i <= 2 do
  local e = {}
  e[0] = i + 10
  t[i] = e
  i = i + 1
end
local x = {}
x[0] = 99
t[h] = x
local a = 0
local b = 0
while a <= 3 do
  print(t[a][(b)])
  a = a + 1
end
