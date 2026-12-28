-- Card 67, P6 — the clean ascending carried alias: the inner guard is a
-- pure copy of the enclosing loop's own IV, same bound. The heal's arm
-- (fast=1 seal=1 bseal=1 on both surfaces); the Luas agree on every lane.
local t = {}
local n = 4
local i = 0
while i < n do
  local k = i
  while k < n do
    t[k] = 1
    k = k + 1
  end
  i = i + 1
end
print(t[0], t[1]) --@
