-- Card 9 (S15): the other-slot control beside the swap idiom. The
-- callee reads slot 1's row into its own local and stores over slot 0:
-- the read's borrower ghost carries key 1, the store's key is 0, the
-- key mismatch means no borrower of the displaced row, and the store
-- lowers keepless — the runtime reclaims slot 0's old row (nobody
-- holds it) and slot 1's row rides untouched in q. Clean at HEAD,
-- clean here: the cell ghost must not widen the keep past the key it
-- borrowed (the Card 7 leak law — a keep sparing a row the store does
-- not displace strands it detached with no releaser).
local a = { {1}, {2} }
local f = function(t)
  local q = t[1]
  t[0] = {0, 7}
  return q[0]
end
local r = f(a)
print(r)
