-- FLAGS: --compat=luajit
-- EXPECT_BUILD_FAIL: Syntax Error: '//' is not on this surface — LuaJIT has no floor division; pass --floor-div=allow
-- The luajit preset's half of fixed_math_canary: the fixed-point
-- canary dies at the front — '//' is not LuaJIT syntax, float divisor
-- or not. The default surface's own behavior stays pinned by
-- fixed_math_canary.lua.
local SCALE = 1024
local v = 1.5
print((v * 1024.0) // 1.0)
print((1024 * 2048) // SCALE)
