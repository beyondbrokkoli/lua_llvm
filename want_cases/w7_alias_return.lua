local function mk() return { {1} } end
local m2 = mk
local function f(t)
  local r = t[0]
  t[0] = {9}
  local y = r
  return y
end
local a = { {1} }
local v = f(a)
print(v[0])
