local function mk() return { {1} } end
local m2 = mk
local function f(t)
  local y
  do
    local r = t[0]
    y = r
  end
  t[0] = {9}
  return y[0]
end
local a = { {1} }
print(f(a))
