-- EXPECT_BUILD_FAIL: Type Error: '//' requires a constant divisor on this surface — a runtime divisor may be zero and the default carries no run-time check; pass --div=runtime
-- A runtime divisor is refused on the default surface: the default
-- carries no run-time zero check, so the divisor must fold. The
-- guarded lane is one flag away -- --div=runtime, what
-- --compat=lua5.4 sets.
local y = 0 - 1
print(5 // y)
