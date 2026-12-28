-- Card O2.5 (the audit's S4c; F1): the same miss inside a do-block —
-- a real walk scope. The declaring-depth lookup (O2.5's decl_depth
-- stamp) is what makes the C-1 suppression fire here. C-5 order law:
-- the post-capture read precedes the creation.
local t = { {1} }
local r = t[0]
local f = function()
  local u = t
  do u = nil end
end
f()
print(r[0])
