-- O4a pin (p5c, verbatim): the interproc move law. The callee's
-- param store moves the caller's argument exactly as the inline store
-- moves the local — the solve's converged param effects move the
-- caller's `u` cell at the call — and the read of the moved binding
-- afterwards (`u.v`) refuses at compile time with the local law's
-- exact wording. The O3.5 runtime was correct only by the keep
-- machinery's luck (rc 0, out `100 1`); the policy refuses the
-- unprovable class rather than keep the luck.

local function park_it(t, u)
  t[100] = u
end
local u = {v = 1}
local t = {}
park_it(t, u)
local i = 0
while i < 200 do
  t[i] = {w = i}
  i = i + 1
end
print(t[100].w, u.v)
