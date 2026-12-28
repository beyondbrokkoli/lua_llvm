-- Card O2 (the pack's P5-mixed): the mixed exit. On one path the alias
-- keeps borrowing the captured cell and on another it owns a fresh
-- row — no static decision is sound at the scope exit (suppressing
-- leaks the fresh row, freeing double-frees the cell's row), so the
-- builder refuses loud at compile time (O2-Q2's Conflicted philosophy;
-- measured rc 134 DOUBLE FREE at the cut SHAs — the refusal replaces
-- the runtime fatal).
local t = { {1} }
local c = true
local f = function()
  local u = t
  if c then u = { {9} } end
end
f()
