-- Card 10 (S16): the alias-base store through a param with a nested
-- closure sharing the borrower. q is boxed into a capture cell (g
-- reads it), which at HEAD changed nothing about the defect — the
-- store through the alias lowered keepless and the read through the
-- cell died the released-row fatal, rc 134. After the fix the root
-- keep path finds q through the alias-copied cell ghost and plans
-- Keep::Name(q); the keep's row register resolves through the cell
-- (the unbox the read path already rides).
local a = { {1} }
local f = function(t)
  local u = t
  local q = u[0]
  local g = function() return q[0] end
  u[0] = {0, 7}
  return g()
end
print(f(a))
