-- Card 13d: the Absent fact consumed behind --nil=minimal. The read t[2]
-- is proven absent on t = {10} (slot 0 written, slot 2 never), so under
-- the flag it is the nil value: it prints nil like the Luas, folds its
-- scalar comparisons onto constants (nil == 0 is false, ~= is true, and
-- nil == nil is true), compares whole-cell against the any-typed local
-- x in both operand orders — x holds the same nil value, so both lines
-- answer true through alm_any_eq, and the no-fold-on-Any guard rides
-- their agree verdicts: a fold on Any would answer false where the Luas
-- print nil == nil's true — and flows through a local and a capture
-- unchanged. The side-effecting operand of a folded comparison
-- still lowers in source order — f()'s print rides every lane. The
-- default lane keeps the zero-render law (0, and Int == Int folds), so
-- the case pins split: zero-render-absent there while the toggle lanes
-- must agree with the Luas outright — a flag lane takes no pardon.
-- Base parity rides the shift: the base-1 lane proves t[3] absent on
-- the same slot and prints the same nil.
local t = {10}
print(t[2])
print(t[2] == 0)
print(t[2] ~= 0)
print(t[2] == t[2])
local f = function()
  print("side")
  return 1
end
print(t[2] == f())
local x = t[2]
print(t[2] == x)
print(x == t[2])
print(x)
local g = function()
  return x
end
print(g())
