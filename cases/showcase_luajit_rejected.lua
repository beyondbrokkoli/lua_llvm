-- FLAGS: --compat=luajit
-- EXPECT_BUILD_FAIL: Syntax Error: '//' is not on this surface — LuaJIT has no floor division; pass --floor-div=allow
-- The luajit preset's half of showcase: the tour's integer floor
-- division dies at the front under the 5.1 grammar. The default
-- surface's own behavior stays pinned by showcase.lua.
local a = 17
local b = 5
print("Int Ops:", a + b, a - b, a * b, a / b, a // b, a % b)
