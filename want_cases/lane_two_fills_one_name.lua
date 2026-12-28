-- lane_two_fills_one_name — Card 44's control (P16): both fills in
-- ONE function on one locally allocated table. Two claims on one name
-- break sole_writer, so neither fill proofs — the checked lane keeps
-- every answer exact and # is the honest 9. Already right at HEAD;
-- this case pins that neither of Card 44's rules moves it.
local a = {}
local i = 0
while i < 10 do
  a[i] = i
  i = i + 1
end
local j = 0
while j < 4 do
  a[j] = j
  j = j + 1
end
print(#a)
