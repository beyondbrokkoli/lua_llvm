-- EXPECT: 3	4
-- Freeing a nested table while keeping two of its rows: the keeps
-- ride a slot array the callee walks, so the module must assemble.
local a = {1}
local b = {2}
do
  local t = { {3}, {4} }
  a = t[0]
  b = t[1]
end
print(a[0], b[0])
