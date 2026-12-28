-- NaN64 (Card 15): the IEEE equality law in Any cells. 0.0 / 0.0 rides
-- the canonicalizing pack — every NaN becomes 0x7FF8_0000_0000_0000
-- before the XOR, so the negative-NaN indefinite can never land its top
-- 16 bits in the low-tag collision zone (it must not decode as Int(0)).
-- The eq law is Ruling 2: NaN == NaN is false even for two identical
-- canonical cells — pre-15's raw i128 compare answered true. The print
-- spelling is alm's own (the Luas disagree on the sign; hand-measured).
local t = {}
t[0] = 0.0 / 0.0
t[1] = 1
local u = {}
u[0] = 0.0 / 0.0
u[1] = 2
print(t[0])
print(t[0] == t[0])
print(t[0] == u[0])
