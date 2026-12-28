local function mk() return { {1} } end
local m2 = mk
local function f(t)
  local q = t[0]
  local i = 0
  while i < 2 do
    t[0] = {9}
    i = i + 1
  end
  return q[0]
end
print(f(mk()))
