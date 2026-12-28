-- FLAGS: --compat=luajit
-- EXPECT_BUILD_FAIL: Syntax Error: '//' is not on this surface — LuaJIT has no floor division; pass --floor-div=allow
-- The luajit preset's half of floor_div_neg_one: the -1-divisor law
-- case dies at the front under the 5.1 grammar. The default surface's
-- own behavior stays pinned by floor_div_neg_one.lua.
local y = 0 - 1
print(5 // y, -5 // y, 5 // -1, -5 // -1)
