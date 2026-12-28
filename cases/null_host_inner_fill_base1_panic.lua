-- FLAGS: --index-base=1
-- EXPECT: 3
-- EXPECT: 3
-- EXPECT: 11
-- EXPECT: nil
-- EXPECT: 4
-- t[0] = { 0 } (physical -1 under --index-base=1) houses in
-- sparse_map, so the inner fill t[0][j] writes into a live row and
-- exits cleanly with zero leaks (matching LuaJIT). The IR lock still
-- pins that both stores ride checked alm_tbl_set_row / alm_tbl_set
-- with no inline GEP; the genuine-null-row runtime abort is pinned
-- in tests/neg_key_pins.rs and nested_oob_row_store_runtime_error.lua.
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
