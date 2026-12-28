-- EXPECT: 2.5
-- EXPECT: 1
-- EXPECT_LUA54: nil
-- EXPECT_LUA54: nil
local t = {1}
local u = t
t = {2.5}
print(t[0])
print(u[0])
