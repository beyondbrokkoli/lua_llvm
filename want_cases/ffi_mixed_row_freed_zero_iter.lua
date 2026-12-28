-- ffi_mixed_row_freed_zero_iter — 0-iteration fill loop on a mixed
-- ffi.new + borrowed-row binding after the borrowed row is released.
-- Refusing fast-lane claims on mixed real+ghost bindings ensures no
-- TableSetFast, TableSpanSeal, or TableBorderSeal is emitted (and
-- --dump-ir does not panic), so the 0-iter loop never touches the freed
-- header silently, and the following #r dies loudly in alm_tbl_len.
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
local n = 0
local i = 0
while i < n do
  r[(i)] = i
  i = i + 1
end
print(#r)
