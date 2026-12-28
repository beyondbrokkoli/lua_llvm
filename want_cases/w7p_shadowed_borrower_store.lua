local function mk() return { {1} } end
local m2 = mk
local t = m2()
local r = t[0]
if true then
  local r = {99}
  t[0] = {2}
end
print(r[0])
