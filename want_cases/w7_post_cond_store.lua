local function mk() return { {1} } end
local m2 = mk
local t = m2()
local r = t[0]
if true then
  print(1)
end
t[0] = {9}
print(r[0])
