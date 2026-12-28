-- contiguous_write_law — the in-span hole's retirement pinned (Card
-- 34; D3-rulings.md). Under the contiguous-write law a jump write
-- (`t[5] = 2` with len 1) PARKS in the overflow map instead of
-- advancing `len`, so `[0, len)` is fully written and the runtime's
-- span predicate IS presence — the interior dense gap is
-- unconstructible on every surface. The faces, one per printed line
-- (the Luas' 1-based reading of the same text agrees with every line):
--   print(t[3])     — the const key PROVES absent (13d): nil —
--                     unchanged, the proof route never reaches the
--                     runtime.
--   print(t[j])     — the SAME slot, dynamic key: the diamond's
--                     absent path renders nil (was: the span
--                     predicate answered PRESENT and the zeroed cell
--                     loaded — 0, the hole). alm agrees with the
--                     Luas now, and with its own const-key proof —
--                     the pre-card compiler answered nil here and 0
--                     there in ONE program.
--   t[j] == nil     — the probe face: the presence call answers
--                     ABSENT, `== nil` is true (was: has said PRESENT,
--                     false).
--   t[j] == 0       — the eq-scalar face: the absent path bakes
--                     nil == 0's false (was: 0 == 0's true).
--   t[j] == t[3]    — the two-probe mixed reduction: the absent side
--                     IS the nil value, the surviving read's presence
--                     alone answers — nil == nil's true (was: false —
--                     the compiler contradicting its own 13d fold).
--   print(b[k])     — the Table<Bool> gap face: the absent path
--                     renders nil (was: the zeroed byte, false).
-- Base parity rides the shift and is the nil family's standing law;
-- the lanes here grade the law's own faces at base-0.
local t = {}
t[0] = 1
t[5] = 2
print(t[3])
local j = 3
print(t[j])
print(t[j] == nil)
print(t[j] == 0)
print(t[j] == t[3])
local b = {}
b[0] = true
b[5] = false
local k = 2
print(b[k])
