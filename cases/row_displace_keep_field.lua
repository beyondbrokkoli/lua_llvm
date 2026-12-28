-- EXPECT: 1	2	0	7
-- The displacement keep under dot syntax. `a.n` is `a["n"]` — Lua's
-- own law — and the walk reads it the same way: a table-valued field
-- read mints the row ghost the bracket spelling mints, so `r` borrows
-- a["n"]'s row, the store names it, and the row survives the store
-- that replaces it in its cell. Before, the dot read aliased the
-- record's own site: the walk took `r` for a second owner of the row
-- and the store reclaimed it under the borrower. The judge runs this
-- file unedited: both runtimes answer with alm.
local a = { n = { x = 1, y = 2 } }
local r = a.n
a.n = { x = 0, y = 7 }
print(r.x, r.y, a.n.x, a.n.y)
