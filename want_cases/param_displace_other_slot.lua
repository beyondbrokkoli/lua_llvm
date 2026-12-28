local a = { {1}, {2} }
local s = a[1]
local f = function(t) t[0] = {0, 7} end
f(a)
print(s[0])
