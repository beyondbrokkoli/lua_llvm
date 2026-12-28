-- EXPECT: 42
-- EXPECT: 42
-- Cell-backed locals, the void claims pinned as cases (the dynamic
-- variants): the join/phi machinery carries cell writes across
-- if/else and while joins — memory is the merge, no fold-back
-- needed. The calls ride the arm and the loop body (creations are
-- banned there, not calls — the void case); the cell write lands in
-- the join's read either way.
local x = 2
local function F() x = x + 40 end
if true then F() else x = 0 end
print(x)
x = 2
local cond = false
while cond == false do
    cond = true
    F()
end
print(x)
