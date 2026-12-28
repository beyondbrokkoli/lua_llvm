-- Card 32 probe: the row-valued fill faces — the exit seals aimed at
-- the fills whose stores carry rows. The birth store `t[i] = {...}`
-- mints its fast store through the pre_header route (row_reserve
-- false — the walk classifies the base by its flat store), so Card
-- 29's len seal already fires for the shapes whose bodies never read
-- the base: the ctor carries the entries, and a body row store
-- `t[i][0] = v` READS t (the obj chain) — the honest kill, the
-- bridge's null-row law. The border face was the gap: the FillProof's
-- sole_writer conjunct refused every row-valued claim (the mint
-- inserts the base into row_stored), so under --len=run the row fills
-- stayed on the checked lane — correct, but the unification's
-- remaining hole. Card 32 widens the proof: sole_writer drops the
-- row_stored conjunct (the second-store face it also guarded is
-- other_writes' jurisdiction — every non-minted store to the base
-- lands there), and a new border_kills ledger carries the
-- binding-identity kills (a mid-loop rebind or shadow of the base)
-- and the conditional-store kill to the border proof — the cell-read
-- kills stay the len seal's alone (a read observes len, never
-- border). Frame-Table Declaration (Per-Table Frame Coherence, the
-- D-shift ruling; Card S2): Frame A — t, u, s, m, w, the five
-- #-observed tables: every dynamic access unmarked, and t's literal
-- bound probe holds base-exact with --@ (the twin must probe the
-- exact bound — a traveled t[9] would probe bound + 1, and the
-- coinciding-absent blind spot would hide the tear). Frame S — the
-- inner rows r and s[p], never # observed: their literal row-origin
-- stores (r[0], r[1], s[p][0]) travel to the base-1 spelling and
-- exercise true base-1 physical slot 0, and the two colliding dynamic
-- reads opt into Frame S with the [(b)] travel mark so the twin reads
-- the traveled slot. The faces (the outer tables' border and extent
-- faces, plus row-content reads through DYNAMIC keys — the reads are
-- the literal/dynamic collision the travel mark exists to arbitrate;
-- every face reads the same slot on every lane and agrees with the
-- Luas outright):
-- (1) the ctor-entry row fill — both seals ride; # is the Luas' under
--     --len=run, the reserved span on the default (the catalogued
--     len-reserve-base0 law's territory).
-- (2) the absent face past the seal's extent.
-- (3) the body-local row fill (local r = {}; r[0] = j; u[j] = r) —
--     the same seals; the row's own stores are checked (r is
--     body-local, never a planned base) and its values agree with the
--     Luas outright.
-- (4) the row stores as statements — the reads kill both seals; the
--     arm keeps its maintenance; every face stays honest (the
--     bridge's null-row law, pinned compiler-side).
-- (5) the stride row fill — the contiguity conjunct kills the border
--     proof; the len seal's extent rides (last written + 1).
-- (6) the fill that starts at key 1 — the base-1 unification face:
--     at base-1 the claim admits (entry 1 + k -1 = physical 0) and
--     the widened proof rides the fast lane; at base-0 the proof's
--     starts_at_phys_zero declines (the fill starts at physical 1)
--     and the checked lane walks the frontier.
local t = {}
local i = 0
while i < 8 do
    t[i] = { i, i + 1 }
    i = i + 1
end
print(#t)
print(t[8] == nil) --@
local u = {}
local j = 0
while j < 4 do
    local r = {}
    r[0] = j
    r[1] = j + 1
    u[j] = r
    j = j + 1
end
print(#u)
local a = 2
local b = 0
print(u[a][(b)])
local s = {}
local p = 0
while p < 6 do
    s[p] = {}
    s[p][0] = p
    p = p + 1
end
print(#s)
print(s[a][(b)])
local m = {}
local q = 1
while q < 6 do
    m[q] = {}
    q = q + 2
end
print(#m)
local w = {}
local g = 1
while g < 9 do
    w[g] = { g }
    g = g + 1
end
print(#w)
