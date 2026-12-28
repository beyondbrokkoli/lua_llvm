-- Card O2.5 (the audit's S4d; F1): the same miss inside a while body
-- (the loop's walk scope). The declaring-depth lookup (O2.5's
-- decl_depth stamp) is what makes the C-1 suppression fire here.
-- C-5 order law: the post-capture read precedes the creation.
local t = { {1} }
local r = t[0]
local c = true
local f = function()
  local u = t
  while c do u = nil c = false end
end
f()
print(r[0])
