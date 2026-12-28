
-- EXPECT: 1.5	2.5	nil
-- EXPECT: nil	7.25
-- EXPECT: 1.125	2.5
-- EXPECT_PANIC: alm runtime error: attempt to perform arithmetic on a nil value
-- RE-DERIVED by Card 28 (D2-rulings.md, the cap/span_len split).
-- Block 1: t[2] sits past the written extent (span_len 2 after the
-- two stores) and answers ABSENT — nil, the Luas' own answer;
-- pre-split the amortized span made it the in-span zero. Block 2's
-- t[5] is an INTERIOR dense gap (t[10]'s store lifts the written
-- extent to 11 past the never-written 5); Card 34 retired the
-- in-span hole entirely — the far store parks, the gap answers nil,
-- the Luas' own answer, and this case's last Lua divergence closes.
-- Block 4's fill reads u[i] before storing it: at i = 2 the read is
-- past the written extent and the arithmetic trap fires — the same
-- death, at the same iteration, for the same reason the Luas die
-- (nil * 2.0); pre-split the reserve's span fed the read a zero and
-- the fill zero-computed to 0.5s. Everything after block 3 never
-- runs, so the EXPECT set is the three printed lines plus the panic.
-- The Luas-refuse fact (the case's retired LUA_OUTSIDE law,
-- Law::BaseZeroRow) is unchanged: real Lua still cannot run this
-- source — its rows land a slot apart and the same fill dies the same
-- death — the enforcement moved to the panic lane's pinned fatal.
do
local t = {}
t[0] = 1.5
t[1] = 2.5
print(t[0], t[1], t[2])

t[10] = 7.25
print(t[5], t[10])

local u = t
u[20] = 1.125
print(u[20], u[1])

local i = 0
while i < 24 do
    u[i] = u[i] * 2.0 + 0.5
    i = i + 1
end
print(u[0], u[1], u[23])
u = nil
end


do
local t = {}
t[0] = true
t[1] = false
print(t[0], t[1], t[2])
local i = 0
while i < 5 do
    t[i] = not t[i]
    i = i + 1
end
print(t[0], t[3])
end

do
local s = {}
s[0] = "hello"
s[1] = "world"
print(s[0], s[1])
local u = s
print(u[1])
end

do
local t = {}
t[0] = 1.5
local u = t
u[1] = 2.5
print(u[0], u[1])
end

do
local a = {}
print(a == a)
print(a == {})
end

do
local t = {}
t[0] = 1
t[1] = 2
t[2] = 3
print(t[0])
do
  local big = {}
  big[0] = 10
  big[1] = 20
  big[2] = 30
  big[3] = 40
  big[4] = 50
  print(big[0])
end
print(t[1])
end
