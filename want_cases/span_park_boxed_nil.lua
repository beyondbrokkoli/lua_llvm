-- span_park_boxed_nil — a boxed nil and a written zero in
-- span-resident cells (Card 68; runtime.md §2). The expressible route
-- for a nil into a cell is the absent read: a Table<Any> destination
-- stores an absent read's result as the nil value (ALM_ANY_NIL,
-- box-on-exit), and at a key beyond the written extent that store is
-- a park — resident under the floor, present on its bit. Presence and
-- value are separate answers, and the lines keep them apart:
--   a[500] — a PRESENT cell holding nil: `== nil` answers true and
--     print renders nil (the nil-tag probe on the loaded cell).
--   a[600] — a present cell holding integer ZERO, the all-zero word
--     an unwritten span cell also carries: `== nil` answers false and
--     print renders 0 — the bit, not the cell's bytes, makes it
--     present.
--   a[602] — a present cell holding a string tag.
-- Frames: dynamic keys.
local u = { 10, 20 }
local a = { 1, "s" }
local k = 500
a[k] = u[k]
print(a[k] == nil)
print(a[k])
k = 600
a[k] = 0
print(a[k] == nil, a[k])
k = 602
a[k] = "x"
print(a[k])
