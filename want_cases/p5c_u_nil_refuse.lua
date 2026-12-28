-- O4a pin (p5c_u_nil, verbatim): the interproc released-housing read.
-- The callee's param store parks `u`'s row in the caller's own table
-- (the housing rides the call — the caller's shape never sees it), so
-- the caller's `u = nil` lowers the detached free the local twin's
-- still-housed predicate would have suppressed, and the later read
-- through the housing loads a released row. The runtime fatal (rc 134,
-- `alm fatal: load through a released row`) never reaches the
-- runtime: the solve's own state — the parked row claimed by no live
-- cell after the release — refuses the read at compile time.

local function park_it(t, u)
  t[100] = u
end
local u = {v = 1}
local t = {}
park_it(t, u)
u = nil
print(t[100].v)
