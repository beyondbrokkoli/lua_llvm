-- EXPECT: 1
-- The descendant keep's boundary, kept visible: a row borrowed through
-- a borrower (`s = outer[0]`) is housed in `outer`'s own row. The store
-- detaches that row into `outer`'s keeping — whole, `s`'s row inside
-- it — and `outer`'s death releases it with everything it houses. `s`
-- outlives its base's borrower here, and the read dies on the row the
-- release freed. The judge prints 1. The release now spares the rows
-- live bindings still borrow (Card 8b, S9.4); flipped 12-06 in the
-- bridge, relocked the same day.
local a = { { {1} } }
local outer = a[0]
local s = outer[0]
a[0] = { {9} }
outer = nil
print(s[0])
