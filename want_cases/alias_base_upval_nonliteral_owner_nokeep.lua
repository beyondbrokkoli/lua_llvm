-- Card O2 (the pack's P3-live-no-keep, promoted by the C-3 ruling):
-- the pure BoxedOwner box-sweep path with zero outer keeps — `r` is
-- absent, so the displaced row has no borrower and dies at the store.
-- The alias's exit free is suppressed; the box sweep frees the
-- surviving tree exactly once. C-5 order law: no post-capture read.
local function mk() return { {1} } end
local t = mk()
local f = function()
  local u = t
  u[0] = {0, 7}
  print(u[0][0])
end
f()
