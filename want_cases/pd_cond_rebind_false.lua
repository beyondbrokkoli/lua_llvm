-- O3.5 pin (A7b, untaken arm): the same conditional-keep shape with the
-- arm not taken — the store never executed, the row never detached,
-- and the pending death (registered by the store's verdict domain, not
-- by the taken path) no-ops at the runtime. The IR may keep the keep;
-- the leak count holds the A7b_nostore baseline (2).
local c = false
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
