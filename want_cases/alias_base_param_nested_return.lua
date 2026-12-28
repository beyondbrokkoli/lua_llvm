-- Card 10 (S16): the nested closure RETURNS the borrowed row. g
-- escapes nothing but its value: the return `g()[0]` reads the row's
-- cell through the call's inlined body. At HEAD the store lowered
-- keepless (the alias hole) and the read died the released-row fatal;
-- after the alias fix the store keeps q's row, and the return path's
-- detached release fires through the boxed borrower — the ret-path
-- lane no longer trusts the cell's own death lane, which lowers after
-- the return's jump and never runs on a body that ends in a return.
local a = { {1} }
local f = function(t)
  local u = t
  local q = u[0]
  local g = function() return q end
  u[0] = {0, 7}
  return g()[0]
end
print(f(a))
