-- async_cross_kind_spawn_refuses — Card 61's ruling execution, option
-- (a) 12-14: EVERY cross-kind async spawn refuses. The driver builds
-- an all-Float args row (a Float ctor stays Float-kind — in_kind 1)
-- and resumes the resident module whose boundary is kind 0 (the lib
-- consumes arg[1] concretely as Int). Before the ruling the raw copy
-- path (kind 0/1 with any scalar in_kind) passed the words verbatim
-- and the callee decoded Float(2.5)'s IEEE bits as the integer
-- 4612811918334230528 (0x4004000000000000) — the cross-homogeneous
-- mis-decode Card 61's probe measured. After: async_thread_fn refuses
-- before the body runs — the named fatal carries BOTH kinds
-- ("the spawn table holds kind 1 cells but the module's boundary is
-- kind 0") — and the same guard covers the tagged-spawn face (in_kind
-- 4 into a scalar boundary) and the kind-3 boundary (no forwarding
-- branch, no silent zero-fill). The raw path survives only for
-- in_kind == kind (the match-kind spawn stays the fast silence). The
-- Luas fail the source outside the lane (lua5.4 has no ffi; luajit
-- has no async module), so the oracle rides along — the
-- nan64_boundary_esize pattern. matrix: minimal keeps the two-stage
-- build to the default lane.
local ffi = require("ffi")
local async = require("async")
local lib = ffi.load("_async_cross_kind_lib.so")
local co = async.create(lib)
local args = { -1.0, 2.5, 3.5 }
local r = async.resume(co, args)
print(r)
