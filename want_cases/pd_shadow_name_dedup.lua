-- O3.5 pin (P3_shadow): the inner borrower's name shadows an outer
-- binding the legacy frees. `death_planned` skipped registrations by
-- NAME, so the outer r's root free silenced the inner r's pending death
-- and the inner row leaked (+1). The exact per-exit-site dedup keys the
-- coverage to the binding's own (decl_depth, generation), so the inner
-- death registers and fires while the outer free stays untouched: the
-- leak count returns to the P3_shadow_nostore baseline (2).
local r = {1}
local function mk() return { {1} } end
local m2 = mk
do
  local t = m2()
  local r = t[0]
  t[0] = {9}
  print(r[0])
end
print(r[0])
