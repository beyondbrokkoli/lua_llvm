-- interleave_drain_grow — Card 42, audit-#2 interleaving 3: the
-- catch-up drain across a span_grow reallocation. Seven parked rows
-- (keys 7 down to 1, one row per park) and the append at 0: the
-- drain walks len 0→7 pulling every parked key back, and span_grow
-- doubles along the way — tbl.data is re-read after every grow, and
-- the two far faces (key 3 mid-span, key 7 the last parked slot)
-- prove the drained lanes survived every reallocation. The leak
-- oracle is the exactly-once judge. Frame-Table Declaration: Frame A
-- — t (every dynamic access base-exact; its one literal append t[0]
-- holds base-exact with --@), the body-local rows are Frame S (their
-- literal stores travel; the colliding row reads carry the [(b)]
-- travel mark with b = 0).
local t = {}
local i = 7
while i >= 1 do
  local r = {}
  r[0] = i
  t[i] = r
  i = i - 1
end
local w = {}
w[0] = 0
t[0] = w --@
local a = 0
local b = 0
local c = 3
print(t[a][(b)])
print(t[c][(b)])
local d = 7
print(t[d][(b)])
