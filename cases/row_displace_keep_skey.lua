-- EXPECT: 1	2	0	7
-- The displacement keep under real Lua's own keys: string keys read
-- the same slot in both worlds, so the judge runs this file unedited
-- and both runtimes answer with alm. `r` borrows a["n"]; the store
-- replaces that row in its cell; the row survives the store because
-- a live binding still holds it — a tracing GC's answer, reached by
-- the keep instead of a collector.
local a = { ["n"] = { ["x"] = 1, ["y"] = 2 } }
local r = a["n"]
a["n"] = { ["x"] = 0, ["y"] = 7 }
print(r["x"], r["y"], a["n"]["x"], a["n"]["y"])
