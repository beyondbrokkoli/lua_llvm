local a = { {1} }
local f = function(t)
  local old = t[0]
  t[0] = {0, 7}
  return old
end
local r = f(a)
local z = {9}
print(r[0])
