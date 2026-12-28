local function mk() return { {1}, {2} } end
local m2 = mk
local function f(t)
  local r = t[0]
  do
    local r = t[1]
    r = {2}
  end
  t[0] = {3}
  return r[0]
end
local a = mk()
print(f(a))
