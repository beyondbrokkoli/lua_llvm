-- EXPECT: 1	2	5	2
-- The dot read is a row read. `r = a.n` borrows: the root drain frees
-- the housing once, and the row `r` still reads is the housing's.
-- Before, the walk bound `r` as an alias of the record's own site and
-- freed the row a second time at exit (DOUBLE FREE, no store needed);
-- the later store into a sibling field hung the compiler, the `decide`
-- rewrite chasing the read's type through every pass. The judge runs
-- this file unedited: both runtimes answer with alm.
local a = { n = { x = 1, y = 2 }, m = { x = 3, y = 4 } }
local r = a.n
a.m = { x = 5, y = 6 }
print(r.x, r.y, a.m.x, a.n.y)
