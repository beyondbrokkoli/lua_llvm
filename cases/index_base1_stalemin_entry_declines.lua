-- FLAGS: --index-base=1 --len=run
-- EXPECT: 3
-- Landed by 13.x1 (--len=run): the run border is the contiguous
-- prefix; every EXPECT line matches the LuaJIT judge verbatim
-- (LuaJIT 2.1.1795119671). The old pin recorded the declared
-- reserve-border divergence; the envelope retired with the law.
local t = {}
local s = 0
s = 1
local i = s
while i < 4 do
  t[i] = i
  i = i + 1
end
print(#t)
