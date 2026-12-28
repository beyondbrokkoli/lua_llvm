-- S9.7b member: a captured param set to nil. f's param p holds x[0]'s
-- row and is captured by g; `p = nil` in f's own body stores through
-- the cell — an OwnedRow displacement that tree-frees the row with no
-- keeps, which x's tree frees again at exit (Card 5's root cause).
local x = { {1}, {2} }
local function f(p)
  local g = function() return p[0] end
  p = nil
  return g()
end
print(f(x[0]))
