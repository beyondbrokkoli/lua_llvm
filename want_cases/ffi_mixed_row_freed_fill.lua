-- ffi_mixed_row_freed_fill — mixed ffi.new + borrowed-row fill loop on a
-- released row. detect_fill_loop must refuse fast-lane claims whenever a
-- binding mixes a local site with a ghost/root alias, and pre_satisfied
-- must require every site to be an uncaptured ffi.new mint. Before the
-- fix, --dump-ir panicked in render.rs on a Growing fast store, and the
-- loop skipped alm_tbl_reserve and ran TableSetFast on the freed row
-- (SIGSEGV, rc 139). After the fix, stores stay on the checked lane and
-- die loudly with alm fatal.
local ffi = require("ffi")
ffi.cdef("int cell[4];")
local a = { {1, 2, 3, 4} }
local r
if 0 > 1 then
  r = ffi.new("cell")
else
  r = a[0]
end
local id = function(t) return t end
local kill = function(t) t[0] = {9} end
kill(id(a))
local i = 0
while i < 4 do
  r[(i)] = i
  i = i + 1
end
print(r[0])
