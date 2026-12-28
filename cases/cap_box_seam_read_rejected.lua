-- EXPECT: 42
-- Box-identity seam, read side, landed green. The closure's
-- expansion writes the shared cell and the pop fold-back re-reads it
-- into the definer's register (the slot located exactly by the
-- mint-time scope id), so `return n` sees the callee's write. The
-- retired build-fail pin was live back when the definer's register
-- went stale (alm printed 41).
-- LuaJIT: 42 · alm pre-shame: 41
local function Make()
    local n = 41
    local function Bump() n = n + 1 return n end
    local b = Bump
    b()
    return n
end
print(Make())
