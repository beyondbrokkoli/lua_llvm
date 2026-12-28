-- lane_unrelated_same_name — Card 45 (V3), a promotion pin: b()
-- stores t[30] = 60 into its OWN table, which shares the fill base's
-- name t with a()'s proven prefix fill. The other_writes ledger was
-- keyed by NAME, so b's store demoted a's proof — the unrelated
-- function's write reached across into a()'s lane: --len=run lost
-- the fast arm (fast=0 bseal=0, IR before) while the output stayed
-- honest (7 60, the checked lane). The law: a write-ledger subject
-- is the table the event touched — keyed by allocation site where
-- the scan can name it — so b's store keys b's own site and a()'s
-- claim stands: fast=1 bseal=1 after, byte-identical with and
-- without b in the program. Before (at HEAD 9798651): --len=run
-- fast=0 seal=1 bseal=0; the output never moved (7 60 before and
-- after — the promotion pin). The default lane keeps the catalogued
-- reserve split (8 vs the Luas' 7).
-- Card 78: the run lane's 7 was the border seal's stamp (the guard
-- value 8 minus the base-0 offset) — a(8) fills t[0..7], 8 cells —
-- and the seal now withholds on this closure-bodied non-literal-bound
-- loop, so the lane answers the honest base-0 extent: 8 60. The
-- divergence is the catalogued base0-rows law, anchored by its own
-- exe@ pin; the promotion pin's stability now rides the honest face.
local function a(n)
  local t = {}
  local i = 0
  while i < n do
    t[i] = i
    i = i + 1
  end
  print(#t)
end
local function b()
  local t = {}
  t[30] = 60
  print(t[30])
end
a(8)
b()
