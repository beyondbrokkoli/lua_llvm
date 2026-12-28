-- lane_captured_single_fill — Card 44's regression guard (P20): ONE
-- fill of a locally allocated table, with a never-called closure that
-- merely CAPTURES a (no second store). The single claim is the sole
-- writer: its fast store, its seal and its border seal must survive
-- both of Card 44's rules — (a) re-keys no tracked register, (b)
-- drops no locally allocated base. The Luas say 9; the --len=run
-- lane rides the Stamp promotion and answers 9.
local a = {}
local i = 0
while i < 10 do
  a[i] = i
  i = i + 1
end
local function f()
  return a[0]
end
print(#a)
