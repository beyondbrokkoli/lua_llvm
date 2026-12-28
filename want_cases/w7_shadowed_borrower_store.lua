local function mk() return { {1}, {2} } end
local m2 = mk
local function f(t, c)
  local r = t[0]
  if c then
    local s = { {7} }
    local r = s[0]
    t[0] = {9}
  end
  return r[0]
end
print(f(mk(), true))
