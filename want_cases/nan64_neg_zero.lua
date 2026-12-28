-- NaN64 (Card 15): IEEE equality says -0.0 == +0.0. The negative zero
-- rides the neg path (a LoadFloat(-0.0) literal is asserted away — the
-- literal identity fadd 0.0, X answers +0.0), packs through
-- any_pack_float, and compares against +0.0 in the next cell: pre-15's
-- raw i128 compare answered false; NaN64 answers true, as IEEE
-- mandates. The cell's own print keeps alm's rendering (hand-measured
-- per lane).
local z = 0.0
local n = -z
local t = {}
t[0] = n
t[1] = 0.0
t[2] = "s"
print(t[0] == t[1])
print(t[0])
