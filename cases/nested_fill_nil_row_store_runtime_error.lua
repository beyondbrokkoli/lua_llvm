-- FLAGS: --index-base=1
-- EXPECT: 3
-- EXPECT: 3
-- EXPECT: 11
-- EXPECT: nil
-- EXPECT: 4
-- Physical -1 (user key 0 under --index-base=1) routes into t's
-- overflow/sparse map, so t[0] = { 0 } is housed as a live row and
-- t[0][j] writes into it cleanly (no null-row abort). Both stores
-- still ride the checked face (verified by its .ll lock); the
-- genuine-null-row loop abort is pinned in tests/neg_key_pins.rs and
-- cases/nested_oob_row_store_runtime_error.lua.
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
