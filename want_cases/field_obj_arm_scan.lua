-- Card 53 · S1 (field-obj-arm-scan): `plan_arm_temp_frees_in_expr` must
-- descend `Expr::Field`'s `obj` so short-circuit `and`/`or` operands
-- inside a record whose field is read immediately free their arm temps.
local r1 = ({ n = 1 == 1 and ({1})[0] == 1 }).n
local r2 = ({ n = 1 == 2 and ({2})[0] == 2 }).n
local r3 = ({ n = 1 == 1 or ({3})[0] == 3 }).n
local r4 = ({ n = 1 == 2 or ({4})[0] == 4 }).n
local r5 = ({ n = ({5})[0] == 5 and ({6})[0] == 6 }).n
local r6 = ({ a = ({ b = 1 == 1 and ({7})[0] == 7 }).b }).a
local r7 = ({ n = 1 == 1 and ({{8}})[0][0] == 8 }).n
print(r1, r2, r3, r4, r5, r6, r7)
