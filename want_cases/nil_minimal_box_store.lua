-- Tier 3b (nil-presence-design §2, the box-on-exit row): the
-- Table<Any> store face — the routing half of Card 19's destination
-- gate (Q10's amendment: `a[i] = u[j]` into an Any row is expressible
-- alm — the row holds ALM_ANY_NIL — so it routes to box-on-exit, never
-- a fatal trap). The destination `a = {1, "s"}` is the measured legal
-- Table<Any> spelling: the lattice joins Integer and String into Any
-- (site 0 elem Any), the checker accepts the mixed ctor against the
-- joined face, and Card 19's evaluator already routed the store's RHS
-- candidate OUT of the store trap. Card 20 completes the route: the
-- store's direct RHS read lowers as the guarded value — present packs
-- the typed load (pack_any at the store, the source table stays 100%
-- unboxed), absent mints load_any_nil — so the store LANDS the nil
-- value exactly as the Luas store nil, instead of the zero-fill miss
-- the plain get would land (0 stored where the Luas store nil —
-- measured live on both lanes before the card). The present-copy
-- control a[1] = u[0] rides the same diamond and agrees everywhere
-- (present cells copy, never trap — Card 19's control law). The
-- default lane keeps the zero-render law (the catalogued
-- zero-render-absent split); the toggle lane must AGREE with the Luas
-- outright. Base parity rides the shift.
local a = {1, "s"}
local u = {10, 20}
local j = 100
a[0] = u[j]
print(a[0])
a[1] = u[0]
print(a[1])
