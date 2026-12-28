-- Card O2.5 (the audit's S4b; pack finding F1): the rebind of an
-- outer upvalue alias inside an if-arm. The C-1 suppression lookup
-- reconstituted the carrier's key at the CURRENT walk depth (the
-- arm's), while the own facts key the rebind at the DECLARING depth
-- (the walk's find-map) — the legacy nil-site release fired inside
-- the arm and the owner box's teardown freed the row again (measured
-- rc 134 DOUBLE FREE at the cut SHAs, printing 1 first). O2.5 stamps
-- decl_depth on the lowerer's Local at declare_var, so the lookup
-- keys the declaring binding wherever it runs. C-5 order law: the
-- post-capture read precedes the creation.
local t = { {1} }
local r = t[0]
local c = true
local f = function()
  local u = t
  if c then u = nil end
end
f()
print(r[0])
