-- Card 67 — the carrier's IV is written besides its step (i = i - 3 under an if):
-- the carrier fails the pre-pass, so the carried alias stays declined
-- (0/0/0). The Luas agree on every lane.
local t = {}
local n = 1
local i = 0
local first = 1
while i < n do
  local k = i
  while k < n do
    t[k] = 7
    k = k + 1
  end
  if first == 1 then
    i = i - 3
    first = 0
  end
  i = i + 1
end
print(t[0], t[1]) --@
