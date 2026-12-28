-- skey_ghost_two_fields — Card 60: two string-key reads of one record
-- could not be told apart. The read-side ghost's mint carried no key
-- for a variable-held key, and ghost_key_eq's wildcard makes None
-- equal every key — so the second borrower died the one-row-one-owner
-- law ("the row read into 's' is already owned by 'r'") for rows that
-- are distinct cells (n and m of the same record). The OPEN.md
-- spelling (local r = a.n; local s = a.m) was already healed — Field
-- reads and literal bracket reads mint GhostKey::Str — so the
-- surviving defect is the variable-key spelling of the same class.
-- The fix: the walk pins a binding's compile-time key value
-- (Binding.key_const — a literal, a copy of one, invalidated on
-- reassignment, joined to None when joined sources disagree) and the
-- read resolves it into the mint's key. Distinct resolved keys are
-- distinct rows; the wildcard stays for keys the walk cannot pin.
-- Honest answer: 1	1 — two different rows, two owners.
local function g() return {} end
local a = g()
a.n = {1}
a.m = {2}
local k1 = "n"
local k2 = "m"
local r = a[k1]
local s = a[k2]
print(#r, #s)
