-- Card O2.5 (the review's A3 descendant-arg): the callee displaces
-- the argument's DESCENDANT slot through a local alias
-- (`inner = t[0]; inner[0] = {9}` displaces (a[0], 0), not the
-- argument's own slot) — the top-level arg filter drops the record,
-- and the runtime's store reclaims the displaced row with no keep
-- for the caller's borrower s (measured rc 134, the presence test on
-- the released row, at the cut SHAs). O2.5 lands the RECORDING (the
-- transitive caller_displaced propagation — the facts-level unit
-- pin); the runtime keep that saves s is the derived displace_keeps'
-- (O3b — the same ruling logic as the review's O2A-Q3 for S3), so
-- this pin rides as a catalogued fatal witness until then.
-- DEVIATION note: the review's pin list named this face exe: agree;
-- the measured store semantics (plain set_row reclaims the row's
-- whole subtree) make the keep — not the recording — the healing
-- half, and the keep is O3b's.
local a = { { {1} } }
local s = a[0][0]
local function mutate(t)
  local inner = t[0]
  inner[0] = {9}
end
mutate(a)
print(s[0])
