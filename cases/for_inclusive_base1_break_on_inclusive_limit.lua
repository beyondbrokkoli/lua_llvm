-- FLAGS: --index-base=1 --for-limit=inclusive
-- EXPECT: 1
-- EXPECT: 10
-- EXPECT: 5
-- Combines the break-path unstored-row free, base-1 zero-start
-- hash storage, and the inclusive limit: trip 0 is housed in sparse_map,
-- trip 1 is housed in t[1] (count = 5), and trip 2 (the inclusive
-- boundary trip) breaks before the store and reclaims its 2-level child.
local t = {}
local bp = 2
for i = 0, 2 do
  local child = { { i * 10 } }
  if i == bp then break end
  t[i] = child
end
print(#t)
print(t[1][1][1])
print(sys_alloc_count())
