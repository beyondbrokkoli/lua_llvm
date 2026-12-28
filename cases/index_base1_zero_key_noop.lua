-- FLAGS: --index-base=1
-- EXPECT: 5
-- User key 0 under --index-base=1 translates to physical -1, which
-- is disjoint from STR_KEY_TAG and routes into the table's
-- overflow/sparse map rather than being silently dropped; the store
-- keeps 5 in the map without touching #t or growing the dense span,
-- and the read translates the same way and answers 5 (matching
-- LuaJIT's hash-part handling of key 0).
--
-- The zero key is no longer silently dropped; it routes to the map.
local t = {}
t[0] = 5
print(t[0])
