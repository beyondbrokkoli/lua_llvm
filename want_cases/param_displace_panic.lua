local a = { {1}, {2} }
local r = a[0]
local f = function(t) t[0] = {0, 7} end
f(a)
print(r[0])
