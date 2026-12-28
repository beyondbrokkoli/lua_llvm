-- ARGS: alpha beta
-- EXPECT: 3
-- EXPECT: 69999
-- EXPECT: 0
-- EXPECT: 2
-- FLAGS: --len=run
-- Landed by 13.x1 (--len=run): the run border is the contiguous
-- prefix; every EXPECT line matches the LuaJIT judge verbatim
-- (LuaJIT 2.1.1795119671). The old pin recorded the declared
-- reserve-border divergence; the envelope retired with the law.
local t = {1, 2, 3}
print(#t)
local i = 3
while i < 70000 do
  t[i] = i
  i = i + 1
end
print(#t)
local s = {}
s[200000] = 7
print(#s)
print(#arg)
return t
