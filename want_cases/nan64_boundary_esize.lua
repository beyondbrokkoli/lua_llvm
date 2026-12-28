-- nan64_boundary_esize — Card 41, the two-stage case shape's first
-- resident: the --lib boundary esize pin NaN64-design.md §11.2 asks
-- for. The lib: pre-build compiles _nan64_boundary_lib.lua --lib into
-- this lane's work directory — its boundary report pins esize=8
-- through liberr, the first esize pin in the corpus — then this
-- program loads the module the way a program names one:
-- require("ffi") hands the dialect's FFI module, and ffi.load
-- resolves a bare name against the process's own directory (the
-- runtime prefixes ./). Both Luas fail the source — lua5.4 has no
-- ffi module, and luajit's cannot open the .so outside the lane
-- directory — so the oracle rides along and alm's stdout pins
-- outright.
local ffi = require("ffi")
local lib = ffi.load("_nan64_boundary_lib.so")
print("loaded ok")
