-- NaN64 (Card 15): the locked cross-tag law — Int == Flt stays false.
-- 5 and 5.0 pack into adjacent Any cells with different tags; the
-- bitwise eq answers false and ~= answers true. The Luas cross the
-- int/float line (5 == 5.0 is true there), so the whole case is a
-- split: the divergence is the dialect's strict numeric separation,
-- pinned here so a future dialect card must consciously move it.
local t = {}
t[0] = 5
t[1] = 5.0
print(t[0] == t[1])
print(t[0] ~= t[1])
