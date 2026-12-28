-- EXPECT: 1	2	9	8	4
-- The descendant keep under real Lua's own keys, value-observable so
-- the judge can arbitrate: `inner` borrows a row two fields down, the
-- store replaces the record that houses it, and the borrowed row
-- stands while its old siblings go — a tracing GC's answer, reached by
-- the keep instead of a collector. Both runtimes run this file
-- unedited and answer with alm.
local a = { n = { inner = { x = 1, y = 2 }, other = { x = 3 } }, m = { inner = { x = 4 } } }
local inner = a.n.inner
a.n = { inner = { x = 9 }, other = { x = 8 } }
print(inner.x, inner.y, a.n.inner.x, a.n.other.x, a.m.inner.x)
