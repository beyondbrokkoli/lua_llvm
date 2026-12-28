-- Card 7 (S14, F2): the dynamic-key displacement whose key HITS the
-- borrowed row. At HEAD this program was correct and leak-free — the
-- None-key slot keep spared the borrower's row (the runtime key
-- displaced exactly it), marked it detached, and the borrower's
-- scope exit freed it through the detached lane. It is the cost side
-- of the D6 trade: the callee's key is dynamic, so the planner cannot
-- prove the displaced row is the borrower's, and the refusal now
-- takes the whole family — this correct program included. The lead
-- rules whether the trade stands (D6) or the shape returns behind a
-- runtime-conditional keep (an ABI event, declined under the
-- zero-runtime-overhead law).
local a = { {1}, {2} }
local r = a[0]
local f = function(t, i) t[i] = {0, 7} end
f(a, 0)
print(r[0])
