-- EXPECT: 0
-- FLAGS: --len=run
-- Landed by 13.x1 (--len=run): the run border is the contiguous
-- prefix; every EXPECT line matches the LuaJIT judge verbatim
-- (LuaJIT 2.1.1795119671). The old pin recorded the declared
-- reserve-border divergence; the envelope retired with the law.
local s = {}
s[0] = 7
local t = {}
t[0] = #s
print(t[0])
