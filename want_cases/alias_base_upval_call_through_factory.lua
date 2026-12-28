-- Card O2.5 (the audit's S3; the review's O2A-Q3 pin): the
-- aliased-callee (call-through) factory. `m2 = mk; t = m2()` mints
-- the callee instance and the O2 classification lands (t is
-- BoxedOwner, the Fresh return), but the legacy walk's alias lattice
-- carries no row-read for the call-through return, so the store
-- inside f plans no displace-keep for r and the displaced row
-- releases under r (measured rc 134 at the cut SHAs — the current
-- face dies the presence test on the released row). TRACKING
-- WITNESS pinned as-is: O3b's derived `displace_keeps` (reading the
-- own AllocId + slot-borrow graph) owns the flip to `exe: agree`.
-- C-5 order law: the post-capture read precedes the creation.
local function mk() return { {1} } end
local m2 = mk
local t = m2()
local r = t[0]
local f = function()
  local u = t
  u[0] = {0, 7}
end
f()
print(r[0])
