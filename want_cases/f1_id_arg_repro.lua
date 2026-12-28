local a = { {1} }
local r = a[0]
local id = function(t) return t end
local f = function(t) t[0] = {0, 7} end
f(id(a))
local z = {9}
print(r[0])
