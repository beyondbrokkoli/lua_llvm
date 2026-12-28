-- nil_minimal_in_span_hole — the in-span hole, pinned (Card 23; Q4's
-- named law; pack-d1.md §5.3's receipt) — RE-DERIVED by Card 28
-- (D2-rulings.md, the cap/span_len split): `len` is the written dense
-- extent (span_len) and `cap` the allocated capacity, so the amortized
-- growth tail DIED — the ctor {7, 11} still rounds its cap to 8 slots,
-- but span_len stays 2 and the reads past it answer ABSENT.
--
-- The faces, one per printed line (the Luas' 1-based reading of the
-- same text agrees with every line now):
--   print(t[4])     — the const key PROVES absent (13d): nil; the
--                     Luas say nil.
--   print(t[j])     — the SAME slot, dynamic key: the read misses the
--                     written extent and the absent path renders nil
--                     (was: the span predicate answered PRESENT and
--                     the zeroed cell loaded — 0 on every alm surface,
--                     the hole). The Luas say nil; alm agrees now.
--   t[j] == 0       — the eq-scalar face: the absent path bakes
--                     nil == 0's false — the Luas' own answer (was:
--                     the present path loaded the zero, 0 == 0's true).
--   t[j] == t[j]    — the two-probe face: both absent, nil == nil's
--                     true — agreeing with the Luas by the reduction's
--                     own law now (was: both present, 0 == 0's true,
--                     agreement by tail parity).
--   print(t[100])   — the out-of-span control: proven absent, nil.
--   print(b[k])     — the Table<Bool> tail face: the read misses and
--                     the absent path renders nil (was: the zeroed
--                     byte, false). The Luas say nil; alm agrees now.
-- What remains of the hole is NOTHING since Card 34 (D3-rulings.md,
-- the contiguous-write law): a jump write parks instead of advancing
-- len, so the interior dense gap is unconstructible on every surface —
-- the `in-span-hole` law retired with its territory (this case's
-- tables never jump-write, so its faces are unchanged; the law's one
-- corpus exhibit, fill_span_seal's stride face, closed in the same
-- commit).
-- The base-1 twin is byte-identical (measured): t[4] shifts to t[5]
-- and maps to the same internal slot, the loop constant never moves,
-- and the absent answer is slot-independent — shift: on is the clean
-- shape; a --@ base-exact marker would split the const and dynamic
-- faces onto different internal slots.
local t = {7, 11}
local j = 0
while j < 4 do j = j + 1 end
print(t[4])
print(t[j])
print(t[j] == 0)
print(t[j] == t[j])
print(t[100])
local b = {true, false}
local k = 0
while k < 4 do k = k + 1 end
print(b[k])
