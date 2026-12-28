-- Card 13d, ruled (B): a proven-nil read flows exactly as Any does
-- today. A fresh local accepts it (`local x = t[2]` is a zero-tax read
-- — the main case prints it), but reassigning it INTO a scalar-typed
-- local refuses at unify(Integer, Any) — the same conflict every Any
-- value meets, with no nil carve-out. The scalar-to-Any phi widening a
-- boxing join would need in a loop is split-presence work (Tier 3),
-- not a 13d carve. On the default surface the reassignment stores the
-- Integer 0 and x renders 0 where the Luas render nil.
local t = {10}
local x = 1
x = t[2]
print(x)
