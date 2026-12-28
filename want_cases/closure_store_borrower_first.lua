local a = { {1}, {2} }
local r = a[0]
local g = function() a[0] = {0, 7} end
g()
print(r[0])
