-- FLAGS: --compat=luajit
-- EXPECT_BUILD_FAIL: Syntax Error: '//' is not on this surface — LuaJIT has no floor division; pass --floor-div=allow
-- The luajit preset's half of div_wrap_guards: the wrap-guard program
-- dies at the front, because the 5.1 grammar has no '//'. The default
-- surface's own behavior stays pinned by div_wrap_guards.lua.
local min = -9223372036854775807 - 1
local mone = 0 - 1
print(min // mone, min % mone, min / mone)
