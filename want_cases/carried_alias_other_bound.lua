-- Card 67 — the loop's bound is not its carrier's: the arm and the len seal
-- come back, the border proof does not (1/1/0). The default lane keeps the
-- catalogued len-reserve-base0 split (the reserve's stamp, 4, where the
-- Luas print 3); the --len=run lane agrees outright.
local t = {}
local m = 4
local lim = 8
local i = 0
while i < lim do
  local k = i
  while k < m do
    t[k] = 1
    k = k + 1
  end
  i = i + 1
end
print(#t, t[0], t[3], t[4]) --@
