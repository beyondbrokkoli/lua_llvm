local a = { {1}, {2} }
local g = function() a[0] = {0, 7} end
local r = a[0]
g()
print(r[0])
g()
print(r[0])
