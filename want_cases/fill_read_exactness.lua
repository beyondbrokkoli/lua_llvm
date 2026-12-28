-- Card 33: the mid-loop-read exactness upgrade — the len seal's
-- any-read kill made exact. Card 29 killed a claim's exit seal on ANY
-- mid-loop read of the claimed base: a read consults the running
-- extent (get, has and the trap faces all predicate on len, the
-- written extent), and the sealed shape's arm is bare — len stays at
-- its entry value until the exit seal stamps it. But the two extents
-- AGREE wherever the read's cell is not yet written: the sealed
-- shape's stale extent answers absent and the honest running extent
-- answers absent there too — the dishonesty is exactly the
-- already-written cell (the stale extent says absent while the honest
-- answer is the stored value). The upgrade: a read whose key is the
-- claim's own guard shifted at or ahead of the claim's store key
-- (before the store: k_r >= k_s; after it: k_r >= k_s + 1) never
-- touches a written cell at any execution, so the seal survives it;
-- every other read observes the running extent and keeps the kill.
-- Faces: (1) the ahead-read fill — t[i] = i*2 with an in-loop
-- `t[i + 1] == nil` probe AFTER the store: the cell the next
-- iteration will write is absent under both shapes, the probe counts
-- 8, and the seal fires (the extent lands on 8: t[7] present, t[8]
-- absent); (2) the before-store ahead read — w[m + 1] read BEFORE
-- w[m] is stored: absent under both shapes, the seal fires; (3) the
-- same-key read AFTER the store — u[j] = j*3 then print(u[j]): the
-- read observes the running extent (the cell is already written), so
-- the kill stands, the arm keeps its maintenance, and the prints are
-- the honest values — the tripwire: a seal that fired here would
-- answer absent and print nil instead. The Luas agree with the
-- default surface on every line. No # prints — the
-- len-mode lanes stay identical (the fill_span_seal discipline); the
-- len and border faces live there. Frame-Table Declaration
-- (Per-Table Frame Coherence, the D-shift ruling; Card S2): Frame A —
-- t, w and u entire: every dynamic access unmarked and every literal
-- read held base-exact with --@, so the fills' dynamic keys and the
-- post-loop literals share one cell world and every lane reads the
-- same slot (no Frame S member exists — the case has no traveled
-- spelling).
local t = {}
local c = 0
local i = 0
while i < 8 do
    t[i] = i * 2
    if t[i + 1] == nil then
        c = c + 1
    end
    i = i + 1
end
print(c)
print(t[7]) --@
print(t[8]) --@
local w = {}
local m = 0
while m < 8 do
    print(w[m + 1])
    w[m] = m
    m = m + 1
end
print(w[7]) --@
print(w[8]) --@
local u = {}
local j = 0
while j < 8 do
    u[j] = j * 3
    print(u[j])
    j = j + 1
end
print(u[7]) --@
print(u[8]) --@
