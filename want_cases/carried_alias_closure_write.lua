-- Card 67 — a closure the carrier calls writes the IV: a call in the
-- carrier's body fails the pre-pass (a closure's write is the lane's blind
-- spot), so the carried alias stays declined (0/0/0). The Luas agree.
local t = {}
local n = 2
local i = 0
local armed = 1
local function drop()
  if armed == 1 then
    i = i - 3
    armed = 0
  end
end
while i < n do
  local k = i
  while k < n do
    t[k] = 7
    k = k + 1
  end
  drop()
  i = i + 1
end
print(t[0], t[1]) --@
