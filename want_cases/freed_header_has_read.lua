-- freed_header_has_read — Card 54: the presence face reads a released
-- row's header. The release is the length pin's; the read is a guarded
-- one, r[k] against a scalar, which lowers to alm_tbl_has before any
-- load. The key sits past the row's extent, so the stale len answers
-- "absent", no load follows, and nothing else touches the row: at the
-- Card 54 baseline the program printed false and exited 0 on a header
-- its owner had already freed. The Luas keep the row alive through r
-- and print false; alm names the release and dies. The key is a local:
-- the read sits on the print line, and the rig shifts literal keys.
local a = { {1} }
local r = a[0]
local id = function(t) return t end
local f = function(t) t[0] = {0, 7} end
f(id(a))
local z = {9}
local k = 5
print(r[k] == 1)
