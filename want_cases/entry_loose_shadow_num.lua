-- entry_loose_shadow_num — the loose entry-value probe (path B: the
-- shadowing decl replaces the guard's shape list). The outer i takes
-- n - 5 (5 at runtime, shape Other); the inner `local i = 0` in the
-- do-block REPLACES the num_assigns list with [Lit(0)] and the name
-- survives the scope exit, so the plan's entry_lb reads 0 while the
-- runtime entry is 5 — the same first-store-above-zero hole as
-- entry_loose_reassign, reached through shape bookkeeping instead of
-- a loose min.
local n = 10
local t = {}
local i = n - 5
do
  local i = 0
end
while i < n do
  t[i] = 7
  i = i + 1
end
print(t[0], t[1], t[4], t[5], t[9]) --@
