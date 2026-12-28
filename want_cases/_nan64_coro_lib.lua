-- nan64_coro_any_neg's resident module (Card 41's two-stage shape,
-- Card 61's mint per NaN64-design.md §10). The entry row is the
-- boundary Any row — reading arg without consuming it concretely
-- stays Any (kind 4) — so the resume's in_kind == 4 arm forwards the
-- caller's cells verbatim (NaN64-design.md §6.1 arm 1): the Int(-1)
-- word arrives as Int(-1) and prints -1, not the subnormal Float
-- decode pre-15 died of, and the Float/Str cells keep their tags the
-- same way. The prints are the pins' payload; the resume's own return
-- rides the driver's last line.
local a = arg[0]
local b = arg[1]
local c = arg[2]
print(a)
print(b)
print(c)
return arg
