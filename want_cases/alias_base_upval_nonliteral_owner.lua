-- Card O2 (the pack's P3-live): the non-literal owned capture. The
-- captured cell's initializer is a call result (`local t = mk()`), so
-- the legacy syntactic classification left the box non-owning while
-- the alias's exit free freed the row the box's teardown also freed.
-- Card O2 classifies the cell from the solve (the mk() result is a
-- Fresh return — the cell owns it) and discharges the alias's exit
-- free. C-5 order law: the post-capture read (`r = t[0]`) precedes
-- the creation — a read after it refuses at compile time.
local function mk() return { {1} } end
local t = mk()
local r = t[0]
local f = function()
  local u = t
  u[0] = {0, 7}
end
f()
print(r[0])
