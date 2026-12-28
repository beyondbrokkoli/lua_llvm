-- Card 78 · the border seal's re-entry gate — the D-A defect, healed.
-- A sealed fill at the top level of a nested closure, called twice
-- with a smaller bound: the exit seals stamp the guard variable's
-- runtime value, so the second call's smaller bound re-stamped the
-- extent DOWN (alm printed 3 1 1 where the Luas print 7 1 1 — the
-- recorded D-A face, alive at 3dfa61e under the arbitrated
-- --compat=lua5.4 lane). The card withholds both exit stamps (the
-- border stamp and the run-lane span stamp) for a closure body whose
-- bound is not a literal — the exact minimal soundness condition:
-- top-level loops run once, a literal bound cannot differ between
-- calls. The drain answers the extent honestly instead (the checked
-- arm the 12-15 pack's A/B measured CORRECT at noise-level wall
-- cost). The while spelling; the for twin is
-- closure_fill_reentry_for.
local function outer()
  local t = {}
  local function fill(n)
    local j = 1
    while j < n do
      t[j] = 1
      j = j + 1
    end
  end
  fill(8)
  fill(4)
  print(#t, t[2], t[3])
end
outer()
