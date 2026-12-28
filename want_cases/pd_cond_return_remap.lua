-- O3.5 pin (A7a): the conditional keep inside a helper whose both arms
-- return the row. The return edge must not free the returned register
-- (the premature free at O3b freed the row before the call phi carried
-- it — the caller's index read died the presence-test fatal, rc 134, on
-- both inlined instances); the death rematches onto the call result and
-- resolves after the caller's last read.
local function mk() return { {1} } end
local m2 = mk
local function h(c)
  local t = m2()
  local r = t[0]
  if c then
    t[0] = {9}
  end
  return r
end
print(h(true)[0])
print(h(false)[0])
