-- FLAGS: --index-base=1 --for-limit=inclusive
-- EXPECT: 5
-- EXPECT: 1
-- EXPECT: 40
-- EXPECT: 6
-- Exercises the row ctor reserve before the store face under base-1
-- inclusive limits: trip i = 0 sizes the row from the enclosing
-- loop's pre-header bound and houses it at physical -1 in sparse_map;
-- trips 1..4 house at 0..3 (count = 6, zero leaks at exit).
local t = {}
for i = 0, 4 do
  t[i] = { i, i * 10 }
end
print(#t)
print(t[1][1])
print(t[4][2])
print(sys_alloc_count())
