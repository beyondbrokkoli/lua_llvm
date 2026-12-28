-- span_park_far_sparse — the far-sparse fallback (Card 68, D4;
-- runtime.md §2). A park is span-resident only while `index + 1 <=
-- max(2 * cap, 1024)`: the first store of an empty table at ten
-- billion is past the envelope and parks in the overflow map, and so
-- does a key at two billion on a table whose span holds 3000 cells.
-- No store can grow a span the table never filled. The lines pin what
-- the Luas can arbitrate: each far key reads back, its neighbours are
-- absent, and the table's own extent is untouched.
-- Not pinnable here, recorded so nobody looks for it: which housing a
-- park took is not observable from a program's output. A span grown
-- lazily under an over-wide envelope reads the same as the map, and a
-- failed growth falls back to the map — so this case pins the
-- fallback's behaviour, not the envelope's arithmetic.
-- Frames: dynamic keys.
local t = {}
local far = 10000000000
t[far] = 1
print(t[far], t[far - 1], t[far + 1])
local u = {}
local i = 0
while i < 3000 do
  u[i] = i
  i = i + 1
end
local wide = 2000000000
u[wide] = 7
local last = 2999
local past = 3000
print(u[wide], u[last], u[past], u[wide - 1])
