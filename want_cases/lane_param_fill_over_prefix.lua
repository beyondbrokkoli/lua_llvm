-- lane_param_fill_over_prefix — Card 44 (b), P15. The callee fills its
-- PARAMETER t as a prefix run; the caller fills its own table a
-- [0..10) and then hands it to fill(). The lane's proof machinery was
-- keyed by bare name: the callee's prefix proof (about the parameter)
-- and the caller's reserve arithmetic answered for the caller's table
-- — under --len=run the callee's fast fill broke the caller's border
-- to 3 (the raw arm wrote [0..4) and stamped; the checked caller's
-- stores resumed past it) where the Luas say 9. The law (the lead's
-- 12-12 ruling): a fill loop whose base is a table the enclosing
-- function did not allocate — a parameter — rides the checked lane on
-- every surface, until Card 52 re-admits it under a sound regime.
-- No local allocation, no claim: the plan drops the param base, so
-- the callee's fill neither reserves nor claims nor seals nor proofs.
-- The caller's own reserve (its table is locally allocated) still
-- stamps # on the default lane — the catalogued len-reserve-base0
-- law; the --len=run lane answers the honest 9.
local function fill(t, n)
  local i = 0
  while i < n do
    t[i] = i
    i = i + 1
  end
end
local a = {}
local i = 0
while i < 10 do
  a[i] = i
  i = i + 1
end
fill(a, 4)
print(#a)
