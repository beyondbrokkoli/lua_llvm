-- EXPECT_BUILD_FAIL: line 15: Lifetime Error: 'sub' may be moved here — reads through a possibly-moved name are rejected at compile time
-- The aliased sub-table in the displaced-row reclaim: the ctor entry
-- MOVES `sub` into the row, so the second `t[1] = { sub }` reads a
-- possibly-moved name and is rejected at compile time. The runtime
-- reclaim (free_tbl with an empty keeps slice over the displaced row)
-- can therefore never see an aliased child through a local name — it
-- is safe by construction for this shape, and the poisoned-header
-- guard stays the alarm for any future lowering that mints a second
-- owner. The read-side twin (storing a row read through the same sub)
-- is the borrow_escape_store_rejected family — also excluded at the
-- mint.
local sub = { 42 }
local t = {}
t[1] = { sub }
t[1] = { sub }
