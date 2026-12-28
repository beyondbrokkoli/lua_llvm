-- EXPECT: 1	2	0	7
-- EXPECT: 5	2	8	9
-- EXPECT: 3	4
-- EXPECT: 6	6
-- The displacement keep's paths, every one value-observable so the
-- judge can arbitrate: a write through the borrower lands in the kept
-- row and nowhere else; the cell takes a second replacement while the
-- kept row stands; a rebind hands the name a housed row; a borrower
-- born inside a block reads its row until the block ends.
local a = { ["n"] = { ["x"] = 1, ["y"] = 2 }, ["m"] = { ["x"] = 3, ["y"] = 4 } }
local r = a["n"]
a["n"] = { ["x"] = 0, ["y"] = 7 }
print(r["x"], r["y"], a["n"]["x"], a["n"]["y"])
r["x"] = 5
a["n"] = { ["x"] = 8, ["y"] = 9 }
print(r["x"], r["y"], a["n"]["x"], a["n"]["y"])
r = a["m"]
print(r["x"], r["y"])
local b = { ["k"] = { ["x"] = 6, ["y"] = 6 } }
do
    local s = b["k"]
    b["k"] = { ["x"] = 0, ["y"] = 0 }
    print(s["x"], s["y"])
end
