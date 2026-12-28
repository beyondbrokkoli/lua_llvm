-- Card O2.5 (the audit's S2b; the review's O2A-Q2 pin): the
-- Fresh-arg twin of the temp-arg factory capture. `make(mk())`
-- passes a Fresh return instead of a ctor temp and dies the same
-- released-row fatal — the seam is the call-boundary temp escape,
-- not the ctor. TRACKING WITNESS pinned as-is: O6's
-- stmt_temp_frees migration owns the fix.
local function mk() return { {1} } end
local function make(x)
  local g = function()
    local u = x
    print(u[0][0])
  end
  return g
end
local f1 = make(mk())
local f2 = make(mk())
f1()
f2()
