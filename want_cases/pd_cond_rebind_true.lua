-- O3.5 pin (A7b, taken arm): the conditional keep then a rebind. With
-- `death_planned` retired, the store registers the pending death and
-- the rebind `r = {8}` fires it at the rebind site (the legacy's own
-- release is absent here), so the taken arm no longer leaks the extra
-- row: the leak count returns to the A7b_nostore baseline (2). On the
-- untaken arm the store never ran, the row never detached, and the
-- death no-ops at the runtime.
local c = true
local function mk() return { {1} } end
local m2 = mk
local t = m2()
local r = t[0]
if c then
  t[0] = {9}
end
r = {8}
print(r[0])
print(t[0][0])
