-- Card O2.5 (the review's B1 rider): the nested early return of an
-- outer upvalue alias. The exit-suppression lookup at Before(return)
-- reconstituted the carrier's key at the CURRENT walk depth (the
-- then-arm's) while the own facts record the suppression at the
-- DECLARING depth — the planned scope-exit free of the alias fired
-- on the early-return path and the owner box's teardown freed the
-- row again (measured rc 134 DOUBLE FREE at the cut SHAs, printing
-- 1 first). The bare/nil return forms are host-boundary (R15) — the
-- valued form carries the face. C-5 order law: the post-capture read
-- precedes the creation.
local t = { {1} }
local r = t[0]
local c = true
local f = function()
  local u = t
  if c then return 0 end
end
f()
print(r[0])
