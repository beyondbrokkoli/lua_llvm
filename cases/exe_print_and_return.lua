-- EXPECT: 3
-- EXPECT: hello
-- EXPECT: 2
-- EXPECT_LUA54: 3
-- EXPECT_LUA54: hello
-- EXPECT_LUA54: 1
print(1 + 2)
print("hello")
local t = {1, 2, 3}
print(t[1])
return t
