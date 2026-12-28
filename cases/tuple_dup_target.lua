-- EXPECT: 1
-- The store-order tripwire: duplicate cell targets store
-- right-to-left — the judge's order — so the FIRST target's store is
-- the last to land and wins. LuaJIT 2.1 and PUC Lua both print 1;
-- the dialect's desugar emits the stores right-to-left and matches.
-- Observable ONLY through duplicate targets, which is why this case
-- exists.
local o = {0}
o[0], o[0] = 1, 2
print(o[0])
