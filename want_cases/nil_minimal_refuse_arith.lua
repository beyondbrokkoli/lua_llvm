-- Card 13d: the type ripple of an absent read under --nil=minimal. On
-- the default surface t[2] is the Integer 0, so both lines are scalar
-- arithmetic and the default lane prints 1 and true. Under the flag the
-- read is Ty::Any: '+' refuses (the dialect has no Any arithmetic) and
-- the refusal is the catalogued law — the Luas die at runtime on the
-- same program, so the Luas' failure is the arbiter here. The '<' line
-- shares the law (the same numeric_operand refusal fires first).
local t = {10}
print(t[2] + 1)
print(t[2] < 1)
