-- Card O2.5 (the review's S1d; finding A1): the depth-2 still-housed
-- descendant, no store. s borrows a[0][0]'s row through slot
-- (a[0], 0); the row hangs two hops deep in the captured owner's
-- tree (A0 -> A1 -> A2), whose env teardown sweep frees it. The
-- 1-hop covered_by_owner_box test only matched the owner's OWN exit
-- rows, so s's root free was not discharged and freed the swept row
-- again (measured rc 134 DOUBLE FREE at the cut SHAs, printing 1
-- twice first). O2.5's G_live reachability (reachable from the
-- BoxedOwner roots through undisplaced live slot edges) is the
-- discharge test. C-5 order law: the post-capture read precedes the
-- creation.
local a = { { {1} } }
local s = a[0][0]
local f = function()
  local u = a
  print(u[0][0][0])
end
f()
print(s[0])
