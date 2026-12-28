-- O3.5 pin (A8): the BoxedBorrower keep whose box teardown covers
-- nothing. r is captured (boxed into g's env cell) as a borrower whose
-- box has no poisoned_cell_frees entry and no planned release — the box
-- relies on a planned release or a pending death, and neither existed:
-- the row leaked (+1) while g still read it. Fix #4 registers the
-- Slot-shaped pending death and the exact-site dedup fires it at r's
-- scope exit: the leak count returns to the A8_nostore baseline (2).
local function mk() return { {1} } end
local m2 = mk
local t = m2()
local r = t[0]
local g = function() print(r[0]) end
t[0] = {9}
g()
