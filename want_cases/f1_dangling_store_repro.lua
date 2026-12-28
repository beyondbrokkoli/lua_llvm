local a = {}
a[0] = {0, 0, 0, 3, 4}
local r = a[0]
local f = function(t) if t[0][3] < t[0][4] then t[0] = {0, 7} end end
f(a)
local z = {9}
r[0] = 42
print(z[0])
