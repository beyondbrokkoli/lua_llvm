-- EXPECT: 2
-- EXPECT: 0
-- Non-STR_KEY_TAG negative physical keys (such as k = -1) now route
-- into the table's overflow/sparse map rather than being refused:
-- t houses {1} in sparse_map without touching #t (still 0), so both
-- t and {1} are live at sys_alloc_count() (2) and free_tbl reclaims
-- {1} cleanly at exit with zero leaks. The refuse-reclaim arm for
-- STR_KEY_TAG-range keys is pinned in rt/tests.rs and neg_key_pins.rs.
-- The base-0 twin of the base-1 constructor spelling
-- (index_base1_ctor_zero_key_row_reclaimed).
local k = -1
local t = {}
t[k] = {1}
print(sys_alloc_count())
print(#t)
