-- border_seal_still_bound_faces — the still-bound law's other faces
-- (Card 69), each a wrong # under --len=run at ff1fa2e where the table
-- is a full sequence. One mechanism: the border seal's plain
-- assignment, re-stamped lower by a later entry.
-- (1) the bound shrinks until the loop is never entered — the seal's
--     zero arm stamped 0 over a written [0, 3);
-- (2) the bound IS a descending outer induction variable (0 the same
--     way);
-- (3) a closure the enclosing loop calls lowers the bound — its write
--     sits outside the loop's body, in the function's closure literal;
-- (4) the control: an ascending bound keeps its proof (every entry
--     stamps no lower than the last).
-- The default lane prints the reserve's stamp on every face — the
-- catalogued len-reserve-base0 law. Frames: the stores key on dynamic
-- guards; the literal reads are held (--@, Frame A).
local a = {}
local i = 0
while i < 4 do
  local j = 0
  while j < 3 - i do
    a[j] = 1
    j = j + 1
  end
  i = i + 1
end
print(#a, a[1], a[2]) --@
local b = {}
local d = 8
while d >= 1 do
  local j = 0
  while j < d do
    b[j] = 1
    j = j + 1
  end
  d = d - 1
end
print(#b, b[6], b[7]) --@
local c = {}
local n = 8
local dec = function()
  n = n - 1
end
local k = 0
while k < 3 do
  local j = 0
  while j < n do
    c[j] = 1
    j = j + 1
  end
  dec()
  k = k + 1
end
print(#c, c[6], c[7]) --@
local e = {}
local m = 6
local q = 0
while q < 3 do
  local j = 0
  while j < m do
    e[j] = 1
    j = j + 1
  end
  m = m + 1
  q = q + 1
end
print(#e, e[6], e[7], e[8]) --@
