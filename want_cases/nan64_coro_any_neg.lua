-- nan64_coro_any_neg — Card 61's mint per NaN64-design.md §10: the
-- coroutine boundary's negative-int face plus the Any-row caller's
-- verbatim forwarding. The driver loads the resident module
-- (_nan64_coro_lib.lua, the lib: pre-build), creates the async lane,
-- and resumes it with a row it seeds to Any FIRST — args[9] = arg[0]
-- is the one store that fixes the row's elem to Any (the boundary
-- read's Any face; no adoption conflict) — before the mixed payload
-- lands: args[0] = -1, args[1] = 2.5, args[2] = "hi". The callee's
-- entry row is boundary-Any too (kind 4), so the resume's
-- in_kind == 4 arm takes the cells verbatim: -1 prints -1 (not a
-- subnormal Float — the pre-15 truncation is the defect the pin
-- retires), 2.5 keeps its Float tag, hi keeps its Str tag. The
-- completed lane's resume answers the drain word
-- 0x0005_0000_0000_0000 = 1407374883553280, printed as a plain int
-- (the drain-word law's positive face). The Luas fail the source (no
-- ffi module on lua5.4; luajit has ffi but no async module), so the
-- oracle rides along and alm's stdout pins outright — the
-- nan64_boundary_esize pattern. NaN64-design.md §6.1.
local ffi = require("ffi")
local async = require("async")
local lib = ffi.load("_nan64_coro_lib.so")
local co = async.create(lib)
local args = {}
args[9] = arg[0]
args[0] = -1
args[1] = 2.5
args[2] = "hi"
local r = async.resume(co, args)
print(r)
