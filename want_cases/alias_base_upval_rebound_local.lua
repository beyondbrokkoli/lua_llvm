-- Card O2 (the pack's P5-live; C-1): the rebound alias. Inside the
-- closure `u = t` then `u = { {9} }` — the legacy rebind GRANT freed
-- u's OLD value (the caller's row, whose continued ownership the walk
-- inside the closure cannot see) and the box teardown freed it again
-- (measured DOUBLE FREE rc 134 at the cut SHAs, printing 9 then 1).
-- Card O2 suppresses the rebind release when the pre-overwrite state
-- borrows an upvalue (C-1) and discharges the alias's exit free; the
-- rebound row (owned at exit) keeps its own death free. C-5 order
-- law: the post-capture read precedes the creation.
local t = { {1} }
local r = t[0]
local f = function()
  local u = t
  u = { {9} }
  print(u[0][0])
end
f()
print(r[0])
