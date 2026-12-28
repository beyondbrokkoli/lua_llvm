-- EXPECT_BUILD_FAIL: Type Error: '//' divisor cannot be constant 0
-- The integer constant 0 is refused under the carve: the default
-- carries no run-time check, so a zero divisor would trap unchecked.
-- --div=runtime admits it, and the zero guard kills it exactly where
-- Lua's own runtime error does.
print(5 // 0)
