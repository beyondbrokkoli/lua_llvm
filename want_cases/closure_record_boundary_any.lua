-- Card 63 probe (hook #4, the ctor seam, closure-record spelling): a
-- record holding a closure field beside a boundary-Any field. The
-- boundary's Any binds at finalize, after the closure-record scalar
-- law checked the ctor, and the ctor's row mints the pre-finalize
-- scalar kind while the field stores through the elem-Any face — the
-- runtime's register-cell-face law refuses the row. The honest answer
-- is the Luas': the program runs and prints 1.
local function f() return 1 end
local r = { n = f, s = arg[0] }
print(r.s == arg[0])
