-- EXPECT: 1
-- EXPECT: unreached
-- Card F1 opened the V1 gate: the arm-local alias of `Base` mints its
-- env inside the arm, calls there, and drains at the arm close.
local function Base() return 1 end
local t = { [0] = 1 }
if t[0] == 1 then
    local f = Base
    print(f())
end
print("unreached")
