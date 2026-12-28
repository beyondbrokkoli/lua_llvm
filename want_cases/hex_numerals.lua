-- Card 77 · the hex family — the numeral family's M scope (the lead's
-- 12-16 ruling: accept & queue). `0x1A` lexes as ONE Integer (the
-- Luas' integer face — hex_ctrl: 26 in both; the `e` is a hex digit,
-- the hex exponent is `p`: 0x1e is 30, not 1e3); the hex floats ride
-- the dot form (0x.8 — NO p required, measured valid in BOTH Luas —
-- 0x1A.5, 0x1.8) and the p form (0x.8p-1, 0xA23p-4, 0x0.1E) into ONE
-- Float each. The parse: the mantissa's hex digits accumulate into a
-- u128; mantissas ≤ 2^53 are exact (the u128→f64 conversion of a
-- small integer is exact, and scaling by a power of two shifts the
-- exponent without touching the mantissa); larger mantissas round to
-- 53 bits, round-to-nearest-even (strtod's own face).
--
-- The pin's surface is the both-Luas-agree face only: the integers
-- below 2^53 and the NON-INTEGRAL hex floats. The integral hex
-- floats (0x1A. -> lua5.4 26.0 / luajit 26; 0x.8p1 -> 1.0/1; 0x1p2
-- -> 4.0/4; 0x1.8p1 -> 3.0/3; 0x1P+1 -> 2.0/2) ride the ORACLE's
-- integral-float split and stay out (the 2E10 lesson). The overflow
-- tail stays out on a split the Luas have among THEMSELVES:
-- 0xFFFFFFFFFFFFFFFF -> lua5.4 -1 (the hex integer WRAPS) vs luajit
-- 1.844674407371e+19 (float); 0x7fffffffffffffff ->
-- 9223372036854775807 vs 9.2233720368548e+18 — alm's i64-overflow
-- Lexer error is the accepted third behavior there (documented,
-- never a wrong value). The malformed tails (0x bare, 0xg, 0x8p,
-- 0x.8p, 0x1p, 0x.8.) die 'malformed number' in both Luas and the
-- parser's syntax error in alm — pinned in hex_numerals_malformed.
print(0x1A)
print(0X1A)
print(0xABCD)
print(0x1e)
print(0xe)
print(0x1Ae)
print(0x.8)
print(0x.8p0)
print(0x.8p-1)
print(0xA23p-4)
print(0x0.1E)
print(0x1A.5)
print(0x1.8)
local t = {[0x1A] = 1}
print(t[0x1A])
