-- Card O2.5 (the audit's S2; the review's O2A-Q2 pin): the temp-arg
-- factory capture. `make({ {1} })` passes a fresh ctor temp; the
-- caller's stmt-temp free releases the row after the call while the
-- callee's captured env box still houses it (the classification is
-- already right — the captured param cell is BoxedBorrower, the
-- provenance rule working). Measured rc 134 at the cut SHAs,
-- identically pre- and post-O2. TRACKING WITNESS pinned as-is: O6's
-- stmt_temp_frees migration owns the fix (the capture evidence must
-- keep a temp alive across a call boundary into a captured env).
local function make(x)
  local g = function()
    local u = x
    print(u[0][0])
  end
  return g
end
local f1 = make({ {1} })
local f2 = make({ {2} })
f1()
f2()
