-- Card O2 (the pack's P6c; the task's P6 spelling is not compilable —
-- `print(u[0])` prints a table — this is the corrected twin). The
-- factory's captured parameter cell holds the CALLER's row (minted at
-- the call site's scope, not by the factory), so the provenance rule
-- classifies it BoxedBorrower: the box's teardown must not sweep the
-- caller's row (the caller's own root free frees it). Both closure
-- instances' alias exit frees are discharged; each factory's row
-- frees exactly once.
local function make(x)
  local f = function()
    local u = x
    print(u[0][0])
  end
  return f
end
local a = { {1} }
local b = { {2} }
local f1 = make(a)
local f2 = make(b)
f1()
f2()
