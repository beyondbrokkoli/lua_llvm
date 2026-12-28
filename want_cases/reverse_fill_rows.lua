-- reverse_fill_rows — the catch-up drain's ownership face (Q3's
-- ruling, D3-rulings.md Q3a). A descending fill of ROWS parks every
-- store above the cursor (the row is born, owned, and parked in the
-- overflow map), then appends at 0 — and the drain pulls the whole
-- parked run back into the span. Ownership MOVES with the lane: the
-- drain re-houses each parked row without reclaiming it (the span slot
-- it lands in sat beyond the written extent, so there is no displaced
-- child; the row is the same live record before and after). If the
-- drain double-moved, the rows would die the free-poison fatal at the
-- reads or at exit; if it dropped one, the leak verdict fires. The
-- checksum and the field reads pin the after-drain answers: every
-- stored key answers exactly what the Luas answer, now at span speed.
local rows = {}
local n = 5000
local i = n
while 0 < i do
  i = i - 1
  rows[i] = { v = i * 2 }
end
local sum = 0
local k = 0
while k < n do
  sum = sum + rows[k].v
  k = k + 1
end
-- the mixed face: one early park, then a forward fill that walks into
-- it — the drain heals the run the moment len reaches it, and the
-- reads never see the difference.
local mixed = {}
mixed[9] = 42 --@
local j = 0
while j < 9 do
  mixed[j] = j
  j = j + 1
end
print(sum, mixed[3], mixed[9], mixed[10], rows[0].v, rows[4999].v) --@
