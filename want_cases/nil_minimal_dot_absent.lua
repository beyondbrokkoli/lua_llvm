-- The Field consume micro-card (D1 exit criterion 3): the dot read
-- joins the Absent consume. a.y is proven absent on a = {x = 1} — the
-- ctor's string entries write their own keys into the Str lane, "y"
-- was never written, and the `a.y = v` desugar writes the same lane —
-- so under --nil=minimal it is the nil value: it prints nil like the
-- Luas, folds its scalar comparisons onto constants (nil == 0 is
-- false, ~= is true, nil == nil is true), and flows through a local
-- and a capture unchanged. The written field a.x is the control: it
-- is a candidate too but its key is written, so it stays the normal
-- elem read and prints 1 on every lane. The side-effecting operand of
-- a folded comparison still lowers in source order — f()'s print rides
-- every lane. The default lane keeps the zero-render law (0, and
-- Int == Int folds), so the case pins split: zero-render-absent there
-- while the toggle lanes must agree with the Luas outright — a flag
-- lane takes no pardon. Dot reads carry no index-base dependence
-- (string keys), so no base-1 lane rides this case; the combined
-- --nil=minimal --dynamic=minimal lane runs — a proven-absent read
-- never touches the adopt-witness map, so the zero-tax composition
-- agrees with the Luas outright.
local a = {x = 1}
print(a.y)
print(a.y == 0)
print(a.y ~= 0)
print(a.y == a.y)
local f = function()
  print("side")
  return 1
end
print(a.y == f())
local x = a.y
print(x)
local g = function()
  return x
end
print(g())
print(a.x)
