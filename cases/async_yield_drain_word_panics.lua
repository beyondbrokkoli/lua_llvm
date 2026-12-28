-- The drain sentinel moved with the async rename (compiler 106a169):
-- i64::MIN (the canonical NaN's encoding under NaN64) now streams
-- through async.yield unchanged, and the reserved NaN64 cell tag
-- 0x0005_0000_0000_0000 is the drain word. The first yield must run
-- (a regression to the old i64::MIN refusal dies here instead); the
-- second is the drain word and dies with the named fatal.
-- EXPECT_PANIC: alm fatal: async.yield of 1407374883553280
-- EXPECT_PANIC: the drain word (0x0005000000000000, a reserved NaN64 cell) is reserved
local async = require("async")
async.yield(-9223372036854775807 - 1)
async.yield(1407374883553280)
