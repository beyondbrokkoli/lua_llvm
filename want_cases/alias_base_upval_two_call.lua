-- Card O2 (the pack's P2, OPEN.md:24): the two-call spelling of the
-- alias-of-upvalue class. The first call's alias death free used to
-- kill the caller's record and the second call died the released-row
-- fatal (measured rc 134 at the cut SHAs). Card O2's discharge
-- suppresses the alias's fn-exit free (its state borrows the upvalue)
-- and the owner box's teardown frees the tree exactly once.
local t = { {1} }
local r = t[0]
local f = function()
  local u = t
  u[0] = {0, 7}
end
f()
f()
print(r[0])
