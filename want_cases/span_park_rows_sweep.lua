-- span_park_rows_sweep — the ownership sweep over parked rows (Card
-- 68, D2; runtime.md §2 and §6). Ten rows park above the cursor (keys
-- 50..59; `len` never moves) and no append ever reaches their
-- doorstep, so they stay parked until the table dies; one parked row
-- is displaced by another (the store at 55). Owned rows are NOT
-- span-resident: every OwnedRow park stays in the map (a resident row
-- a fast-lane raw store covered would be orphaned, where the map's
-- stale lane is still freed at the table's death), so no owned row
-- ever sits in a span cell beyond `len` and free_tbl's map walk
-- (vm.rs) is the one that reclaims them. The leak oracle is armed on
-- every run: a missed free is the leak verdict, a second free the
-- quarantined fatal — the agreeing run is the exactly-once receipt.
-- Frames: every key is a local (dynamic, Frame A).
local t = {}
local i = 50
while i < 60 do
  t[i] = { v = i }
  i = i + 1
end
local k = 55
t[k] = { v = 999 }
local s = 0
i = 50
while i < 60 do
  s = s + t[i].v
  i = i + 1
end
print(s, t[k].v)
