-- EXPECT: 7
-- EXPECT: 40	nil
-- EXPECT: 9	6
-- EXPECT: 9	nil
-- EXPECT: 3
-- EXPECT_LUA54: 7
-- EXPECT_LUA54: 40	nil
-- EXPECT_LUA54: 9	5
-- EXPECT_LUA54: 9	nil
-- EXPECT_LUA54: 3
-- RE-DERIVED by the Card 36b bridge sync: u[0]'s interior gap answered
-- the in-span zero under the retired hole law; Card 34 parks the far
-- store, the gap answers nil — the Luas' own answer, and alm's pin
-- now agrees with the EXPECT_LUA54 line above.
do
  local k = 1
  local t = {[0 + 1] = 7}
  print(t[1])
  local u = {[k * 2] = 40}
  print(u[2], u[0])
  local pos = {5, [k - 1] = 9, 6}
  print(pos[0], pos[1])
  local neg = {[k - 2] = 9}
  print(neg[-1], neg[0])
  print(#{1, 2, 3})
end
