-- Card 8 (S16) residual — the arm-gated store with a DYNAMIC key and a
-- live borrower. The callee's store key is the parameter i, so the
-- may-displace fact records the None key: the call-site claim forms,
-- but the slot keep requires a constant key (Card 7's law — a dynamic
-- key cannot be proven to hit the borrower's row, and the keep's
-- imprecision is exactly the leak), and the may-displace policy never
-- refuses (the skip-side spelling of this program is correct: the arm
-- skips, no displacement, the borrower survives). With no keep and no
-- refusal the arm's firing side displaces the borrower's row keepless
-- and the net holds it loud: the released-row fatal on every lane,
-- rc 134, deterministic under Card 2's quarantine. The borrower and
-- the store ride the SAME dynamic value k so the displacement hits
-- the borrowed row on every lane — a bare-literal key cannot (alm
-- base-adjusts dynamic key values at run time, so a literal argument
-- lands one slot lower under --index-base=1 and misses the row
-- entirely; measured: fatal 16, agree 18 on the literal spelling).
-- The D6-consistent refusal for dynamic keys applies to RECORDED
-- displacements (fn_displace_params); a may-displace dynamic key is
-- neither keepable nor refusable, so the fatal stands until a card
-- can see through the arm.
local a = { {0, 0, 0, 3, 4}, {5} }
local k = 1
local r = a[k]
local f = function(t, i) if t[0][3] < t[0][4] then t[i] = {0, 7} end end
f(a, k)
print(r[0])
