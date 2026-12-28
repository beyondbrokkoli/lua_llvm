-- Card 10 (S16): the nested closure sharing the cell, the ICE through
-- the upvalue route. Same defect, same gate: the store through the
-- captured binding displaced the row under q, the return `g()[0]`
-- lowered to a scalar register, and the return arm's escape-keep gate
-- panicked the compiler (bridges.rs:80, the repr law) instead of
-- skipping. After the gate reads the variant the shape accepts: the
-- store's keep spares q's row, the release fires through the unboxed
-- row on the return path, and the owner cell's own walk frees the
-- record's tree once at the caller's exit.
local t = { {1} }
local f = function()
  local q = t[0]
  local g = function() return q end
  t[0] = {0, 7}
  return g()[0]
end
print(f())
