-- EXPECT: 0
-- FLAGS: --len=run
-- Landed by 13.x1 (--len=run): the run border is the contiguous
-- prefix; every EXPECT line matches the LuaJIT judge verbatim
-- (LuaJIT 2.1.1795119671). The old pin recorded the declared
-- reserve-border divergence; the envelope retired with the law.
local t = {}
local b = 3
local n = 0
local function Shrink()
    b = 1
    return 0
end
while n < b do
    t[n] = n * 2
    n = n + 1
    Shrink()
end
print(#t)
