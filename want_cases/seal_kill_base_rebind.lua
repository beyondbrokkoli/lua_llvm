-- seal_kill_base_rebind — Card 46's kill × proof matrix, the
-- BaseRebound row (the decl-shadow spelling). Card 46 measured the
-- name radius at f5e4619: default fast=1 seal=0 bseal=0 (the mints
-- survived the kill — only the proofs died), --len=run fast=0
-- seal=0 bseal=0 (no proof, no Stamp promotion — the checked lane).
-- Card 48 keyed the lane: a recorded scoped shadow mints a NEW
-- binding key, so it claims nothing — the ORIGINAL binding's claim
-- is untouched and BOTH proofs stand (default fast=1 seal=1;
-- --len=run fast=1 with the Stamp promotion and the border seal;
-- IR movement, both frozen lane pins holding: 8 default, 7 run —
-- the .want is unchanged). The ASSIGNMENT rebind spelling (`t = {}`
-- under the loop) still never reaches this cell: the walker's
-- mutated-name law refuses the plan outright (no reserve, no claim
-- — measured), and keyed, a recorded rebind's key IS the plan's, so
-- BaseRebound still kills it wherever the walker admits it. The
-- default lane keeps the catalogued reserve split (8 vs the Luas'
-- 7).
local t = {}
local i = 0
while i < 8 do
  t[i] = i
  local t = {}
  i = i + 1
end
print(#t)
