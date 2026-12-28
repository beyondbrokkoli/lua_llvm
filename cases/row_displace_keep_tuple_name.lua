-- EXPECT: 1	7	4
-- EXPECT: 3
-- The tuple latch into a name: `x, a[0] = a[0], {0, 7}` latches a[0]'s
-- row into the value temp, displaces it with the second target's
-- store, then binds the temp to `x`. The temp is the borrower at the
-- store; `x` inherits the row and releases it at its own nil-drop
-- (4 -> 3).
local a = { {1, 2}, {3, 4} }
local x
x, a[0] = a[0], {0, 7}
print(x[0], a[0][1], sys_alloc_count())
x = nil
print(sys_alloc_count())
