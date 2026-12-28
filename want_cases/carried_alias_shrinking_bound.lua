-- Card 67 — the carrier shrinks the shared bound: a nameable bound must
-- hold still, so the carried alias stays declined (0/0/0). The default
-- lane keeps the catalogued len-reserve-base0 split (8 where the Luas
-- print 7); the --len=run lane agrees outright.
local t = {}
local n = 8
local i = 0
while i < n do
  local k = i
  while k < n do
    t[k] = 1
    k = k + 1
  end
  n = n - 1
  i = i + 1
end
print(#t, t[6], t[7]) --@
