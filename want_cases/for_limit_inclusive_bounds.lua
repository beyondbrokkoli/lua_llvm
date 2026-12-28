-- Card 42b: the inclusive-limit law at the i64 bounds. The inclusive
-- numeric for runs the limit inclusive (lua5.4's i64 semantics — the
-- lead's 12-11 ruling; luajit hangs at MAX, its f64 counter absorbing
-- the step at 2^63, so two-Lua agreement does not apply here and the
-- boundary pin is lua5.4-anchored). At HEAD the desugar's lim + 1 wraps
-- to i64::MIN: every range that reaches MAX loses its last iteration
-- (MAX..MAX runs 0). The fork lowers a wrapped-path form below the
-- analyzer: lim + 1 < lim selects it once per loop, and the body exits
-- at i == lim before the increment can wrap into a passing guard.
-- All six signed-64 boundary shapes; the exclusive lanes ride the
-- catalogued for-limit-exclusive split, the inclusive lanes agree with
-- the sole surviving arbiter.
local max = 9223372036854775807
local min = -9223372036854775807 - 1

-- (a) MAX..MAX: the lim+1 wrap (0 iters at HEAD) and the post-step wrap
-- (an infinite loop under any i <= lim guard).
local c1 = 0
for i = max, max do
    c1 = c1 + 1
end
print(c1)

-- (b) (MAX-2)..MAX: the multi-step loop enters and exits at MAX.
local c2 = 0
local last2 = 0
for i = max - 2, max do
    c2 = c2 + 1
    last2 = i
end
print(c2)
print(last2)

-- (c) MIN..MIN: the start-side pole (MIN + 1 is representable — no
-- wrap; the ordinary path already ran it).
local c3 = 0
for i = min, min do
    c3 = c3 + 1
end
print(c3)

-- (d) MAX..MAX-1: inverted at MAX — the entry guard must refuse.
local c4 = 0
for i = max, max - 1 do
    c4 = c4 + 1
end
print(c4)

-- (e) 0..MIN: inverted across the full signed range.
local c5 = 0
for i = 0, min do
    c5 = c5 + 1
end
print(c5)

-- (f) -2..2: the sign crossing on the ordinary (unwrapped) path.
local c6 = 0
for i = -2, 2 do
    c6 = c6 + 1
end
print(c6)
