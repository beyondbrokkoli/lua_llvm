local a = { {1}, {2} }
local r = a[0]
local f = function(t)
  t[0] = {0, 7}
  t[0] = {8, 9}
end
f(a)
print(r[0])
