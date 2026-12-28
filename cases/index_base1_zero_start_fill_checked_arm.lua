-- FLAGS: --index-base=1
-- EXPECT: 8
-- EXPECT: 1	nil
-- A zero-start fill under base 1 has a negative first physical key
-- (0 - 1 = -1), so the admission gate declines the fast lane and the
-- store rides the checked arm, where the runtime's negative-index
-- no-op law drops the first write. The declined store contributes no
-- offset, so the reserve keeps the raw bound (the base-0 declined-fill
-- behavior, translated): the border over-reports by exactly the
-- out-of-domain write. RE-DERIVED by Card 28 (D2-rulings.md): t[8]
-- reads physical slot 7, which no store reached (8 trips, keys
-- -1..6; the last store stamps the border but its slot-7 write was
-- never in the trip range) — pre-split the reserve's span made it
-- answer the in-span zero, post-split it answers ABSENT (nil). The
-- border face is untouched: #t stays 8.
local t = {}
for i = 0, 8 do
  t[i] = i
end
print(#t)
print(t[1], t[8])
