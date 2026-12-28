-- ikey_ghost_two_fields — Card 60's int twin, the same mechanism one
-- lane over: two variable-held integer keys of one base minted keyless
-- ghosts and collided under ghost_key_eq's wildcard, refusing the
-- second borrower for rows that are distinct cells (slots 1 and 2).
-- The resolved consts adjust by the surface's index base exactly as
-- the stores' literal keys do, so the identity holds on every lane;
-- the store lines hold their literal keys in Frame A (--@) so the
-- base-1 materialization keeps them aligned with the unshifted inits.
-- Honest answer: 1	1 — two different rows, two owners.
local function g() return {} end
local a = g()
a[1] = {1} --@
a[2] = {2} --@
local i1 = 1
local i2 = 2
local r = a[i1]
local s = a[i2]
print(#r, #s)
