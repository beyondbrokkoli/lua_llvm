-- The old drain sentinel (i64::MIN = canonical NaN's encoding) must not be
-- refused; the reserved NaN64 cell tag 0x0005_0000_0000_0000 is the drain word.
local async = require("async")
async.yield(-9223372036854775807 - 1)
async.yield(1407374883553280)
