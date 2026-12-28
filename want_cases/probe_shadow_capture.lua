local a = { {3}, {4} }
local g = function()
  return a[0][0]
end
local a = { {99} }
print(g() + a[0][0])
