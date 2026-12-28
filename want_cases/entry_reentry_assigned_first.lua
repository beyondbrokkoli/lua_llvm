-- entry_reentry_assigned_first — the entry fact's re-entry law, the
-- textual-order face (Appendix A P8). The outer body increments i
-- BEFORE the copy (local k = i), so the scan's ConstEnv holds no
-- constant for i at the copy: the entry fact is None already at HEAD
-- and the claim never mints. The law pins that this spelling stays
-- declined — the re-entry epoch rule must not loosen it.
-- Frames: the stores key on the dynamic k; the literal reads on the
-- print line are held (--@, Frame A).
local t = {}
local n = 4
local i = 0
while i < n do
  i = i + 1
  local k = i
  while k < n do
    t[k] = 7
    k = k + 1
  end
end
print(t[0], t[1]) --@
