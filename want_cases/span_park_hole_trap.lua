-- span_park_hole_trap — the trap's miss set is the get's, on a hole
-- beside a span-resident park (Card 68; runtime.md §5). A park at 7
-- grows the span to eight cells and sets one bit; cells 0..6 are
-- allocated, unwritten, absent. The plain get renders them nil. The
-- arithmetic face reads cell 3 and must die the Lua-worded
-- nil-arithmetic fatal — exactly where the get rendered nil, never a
-- silent zero: a trap core that answered "inside the span" would add
-- 1 to the zeroed cell. The Luas fail the source on the same line, so
-- their failure is the declared arbiter; the line printed before the
-- death is pinned (Card 40's stdout pin).
-- Frames: dynamic keys except the held print line (--@).
local t = {}
local k = 7
t[k] = 70
print(t[0], t[7], t[8]) --@
local h = 3
print(t[h] + 1)
