-- entry_loose_negative — the loose entry-value probe's memory face
-- (path B with a negative runtime entry). The outer i takes n - 15
-- (-5 at runtime, shape Other); the shadowing inner `local i = 0`
-- REPLACED the num_assigns list with [Lit(0)] and survived the scope
-- exit, so the old shape-derived entry_lb read 0 AND the nonneg gate
-- read the replaced list — a negative runtime guard minted the fast
-- arm, whose unconditional span write landed at data - 5, corrupting
-- the heap header (the exe died `free(): invalid size` at exit). The
-- exact entry fact (the scan's ConstEnv constant) is None here, so
-- the claim never mints: the checked lane parks every key — negative
-- keys included — and every read answers exactly what the Luas
-- answer.
local n = 10
local t = {}
local i = n - 15
do
  local i = 0
end
while i < n do
  t[i] = 7
  i = i + 1
end
print(t[-5], t[0], t[1], t[4], t[5], t[9]) --@
