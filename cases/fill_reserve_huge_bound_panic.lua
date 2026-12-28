-- EXPECT: 9
-- EXPECT_LUA54: 8
-- An early return inside a fill loop declines the fast-lane reserve:
-- the pre-header does not materialize the raw maxinteger bound, and
-- checked stores allocate lazily (printing 9 on alm's base-0 default
-- surface; --compat=lua5.4 prints Lua's 8).
local function fill()
  local t = {}
  local i = 0
  while i < 9223372036854775807 do
    t[i] = i
    i = i + 1
    if i > 8 then return t end
  end
end
local t = fill()
print(#t)
