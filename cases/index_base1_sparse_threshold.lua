-- FLAGS: --index-base=1 --len=run
-- EXPECT: 1
-- EXPECT: 0
-- EXPECT: 2
-- Landed by 13.x1 (--len=run): the run border is the contiguous
-- prefix; every EXPECT line matches the LuaJIT judge verbatim
-- (LuaJIT 2.1.1795119671). The old pin recorded the declared
-- reserve-border divergence; the envelope retired with the law.
local t = {}
t[50000*2+1] = 1
print(t[100001])
print(#t)
local i = 0
while i < 3 do
  t[i + 1] = i
  i = i + 1
end
print(t[3])
t = nil
