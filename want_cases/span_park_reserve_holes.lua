-- span_park_reserve_holes — the absent cells INSIDE the allocated
-- span, around a span-resident park (Card 68; runtime.md §2, §4). A
-- resident park grows the span to its own key, and from then on the
-- table holds cells it never wrote between `len` and the parked key.
-- Card 68 makes that the common case — every strided fill leaves
-- them — where before only the growth tail and the reserve hole did.
-- Three territories, one law (0 <= index < len IS presence; only a
-- park sets a bit):
--   the growth tail — five appends leave cells 5..7 allocated and
--     unwritten. A park at 6 sets its bit; 5 and 7 stay absent.
--   the reserved span — a stride-7 fill under a pre-header reserve
--     (alm_tbl_reserve stamps `cap` and the Reserve border, never
--     presence): six of every seven cells inside it are never written
--     and read absent.
--   the presence face — a hole beside the park and a hole inside the
--     reserved span, copied into a Table<Any> cell, land as the nil
--     value (box-on-exit reads alm_tbl_has); the parked cells copy
--     their values. A presence predicate that answered "inside the
--     span" would land a zero where each `true` line stands.
-- Frames: the store keys are loop variables or locals (dynamic, Frame
-- A); the print line's literals are held (--@); the Any row's own
-- literal key travels with the shift, consistently.
local t = {}
local i = 0
while i < 5 do
  t[i] = i
  i = i + 1
end
local k = 6
t[k] = 60
local r = {}
local j = 0
while j < 2000 do
  r[j] = j
  j = j + 7
end
local a = { 1, "s" }
local h = 4
local q = 7
a[0] = t[h + 1]
print(a[0] == nil)
a[0] = t[k]
print(a[0])
a[0] = r[h]
print(a[0] == nil)
a[0] = r[q]
print(a[0])
print(t[4], t[5], t[6], t[7], r[6], r[7], r[8], r[1999]) --@
