local a = { {1}, {2} }
local g = function(t) return t[0] end
local r = g(a)
local f = function(t) t[0] = {0, 7} end
f(a)
print(r[0])
