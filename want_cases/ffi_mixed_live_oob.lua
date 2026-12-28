-- ffi_mixed_live_oob — live mixed ffi.new(cell[4]) + borrowed-row arm
-- filled past cell's capacity (0..63). Before the fix, pre_satisfied
-- skipped alm_tbl_reserve and TableSetFast wrote out of bounds past the
-- 1-element borrowed row (heap corruption) while --dump-ir panicked.
-- After the fix, the mixed binding stays on the checked lane, grows the
-- borrowed row safely, and prints the exact sum 2080 across all lanes.
local ffi = require("ffi")
ffi.cdef("int cell[4];")
local a = { {1} }
local r
if 0 > 1 then
  r = ffi.new("cell")
else
  r = a[0]
end
local i = 0
while i < 64 do
  r[(i)] = i + 1
  i = i + 1
end
local sum = 0
local j = 0
while j < 64 do
  sum = sum + r[(j)]
  j = j + 1
end
print(sum)
