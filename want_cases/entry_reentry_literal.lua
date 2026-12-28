-- entry_reentry_literal — the entry fact's re-entry law, the
-- regression guard (Appendix A P7). The inner guard's establishing
-- decl (local j = 0) sits INSIDE the outer body: it re-executes on
-- every outer iteration, so the entry fact (0) is exact on every
-- entry and the claim KEEPS its fast store and its seal. The re-entry
-- law must not cost this shape its lane.
-- Frames: the stores key on the dynamic j; the literal reads on the
-- print line are held (--@, Frame A).
local t = {}
local n = 4
local i = 0
while i < n do
  local j = 0
  while j < n do
    t[j] = 7
    j = j + 1
  end
  i = i + 1
end
print(t[0], t[1]) --@
