-- FLAGS: --index-base=1 --for-limit=inclusive
-- EXPECT: 4
-- EXPECT: 4
-- EXPECT: 11
-- EXPECT: 32
-- EXPECT: 5
-- t[0] = { 0 } (physical -1 under --index-base=1) houses in
-- sparse_map, so all four trips succeed with zero leaks; the IR lock
-- keeps checked faces, and tests/neg_key_pins.rs pins the genuine-null-row abort.
local t = {}
for i = 0, 3 do
  t[i] = { i }
  for j = 1, 2 do
    t[i][j] = i * 10 + j
  end
end
print(#t)
print(#t[1])
print(t[1][1])
print(t[3][2])
print(sys_alloc_count())
