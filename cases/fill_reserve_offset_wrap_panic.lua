-- EXPECT: 14	0	4	8
-- EXPECT_LUA54: 0	0	4	8
-- A fill loop whose bound + K_eff would overflow i64, with an early
-- return: has_early_exit declines the fast-lane plan, so no widened
-- pre-header reserve runs and checked stores allocate lazily (printing
-- 14	0	4	8 on alm's base-0 default surface; Lua prints 13	0	4	8).
local function fill()
  local t = {}
  local i = 0
  while i < 9223372036854775807 do
    t[i + 5] = i
    i = i + 1
    if i > 8 then return t end
  end
end
local t = fill()
print(#t, t[5], t[9], t[13])
