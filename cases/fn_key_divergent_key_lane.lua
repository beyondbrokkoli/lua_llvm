-- EXPECT: 10
-- EXPECT: nil
-- EXPECT_LUA54: nil
-- EXPECT_LUA54: nil
local k = function() return 0 end
local g = function()
    local t = {10, 20, 30}
    print(t[k()])
end
g()
k = function() return "x" end
g()
