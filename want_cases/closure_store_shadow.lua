local a = { {1}, {2} }
local g = function() a[0] = {0, 7} end
do
  local a = { {3} }
  local q = a[0]
  g()
  print(q[0])
end
print(a[0][0])
