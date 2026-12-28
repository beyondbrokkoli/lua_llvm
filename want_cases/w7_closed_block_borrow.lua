local function mk() return { {1} } end
local m2 = mk
local t = m2()
do
  local r = t[0]
  print(r[0])
end
t[0] = {9}
print(t[0][0])
