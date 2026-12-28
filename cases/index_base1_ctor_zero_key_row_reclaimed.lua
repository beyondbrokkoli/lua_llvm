-- FLAGS: --index-base=1
-- EXPECT: 2
-- EXPECT: 0
-- Base-1 constructor spelling of housing an owned row at user key 0
-- (physical -1): [0] shifts to -1 at parse mint, the checked store
-- parks {1} in u's overflow/sparse map without touching #u (0), so
-- both u and {1} are alive at sys_alloc_count() (2) and free_tbl
-- reclaims {1} cleanly at exit with zero leaks. Refuse-reclaim for
-- STR_KEY_TAG-range keys is pinned in rt/tests.rs and neg_key_pins.rs.
-- Completes ctor_zero_key_noop's scalar law with an owned row.
local u = { [0] = {1} }
print(sys_alloc_count())
print(#u)
