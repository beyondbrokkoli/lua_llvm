local a = { {1}, {2} }
local g = function()
  a[0] = {10}
  a[0] = {20}
end
local r = a[0]
g()
print(r[0])
