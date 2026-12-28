-- ffi_captured_alias_fill — captured ffi.new binding freed through a
-- closure alias before a fill loop runs. Because buf is captured,
-- pre_satisfied must not skip pre-header alm_tbl_reserve, so
-- header_is_sane catches the freed header with alm fatal instead of
-- running TableSetFast into nulled data (SIGSEGV, rc 139).
local ffi = require("ffi")
ffi.cdef("int cell[4];")
local buf = ffi.new("cell")
local g = function()
  local i = 0
  while i < 4 do
    buf[(i)] = i
    i = i + 1
  end
end
local f = function()
  local u = buf
end
f()
g()
print("reached")
