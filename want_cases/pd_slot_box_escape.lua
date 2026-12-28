-- O3.5 pin (A5, the catalogued O6 residual): the Slot-shaped pending
-- death's row escapes through a RETURNED CLOSURE. The return's value is
-- Closure-typed, so the closure-escape guard drops every captured
-- carrier's pending death — conservative (a non-escaping closure of the
-- same name loses its death too; the residual is the catalogued A5/O6
-- leak class, never a UAF): the row leaks, the closure still reads it,
-- and no free fires on the escaped row. The pin holds the residual (rc
-- 0, out 1 1, leak 3) and the drop assertion: no premature free, no
-- double free.
local function mk() return { {1} } end
local m2 = mk
local function h()
  local t = m2()
  local r = t[0]
  local g = function() print(r[0]) end
  t[0] = {9}
  return g
end
local g = h()
g()
g()
