-- EXPECT: 1
-- EXPECT: 1
-- FLAGS: --len=run
-- Landed by 13.x1 (--len=run): the run border is the contiguous
-- prefix; every EXPECT line matches the LuaJIT judge verbatim
-- (LuaJIT 2.1.1795119671). The old pin recorded the declared
-- reserve-border divergence; the envelope retired with the law.
do
  print(#{[0 + 1] = 7})
end
do
  local k = 1
  local t = {1, [k] = 2}
  print(#t)
end
