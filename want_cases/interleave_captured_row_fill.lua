-- interleave_captured_row_fill — Card 42, audit-#2 interleaving 5:
-- the same-row aliasing invariant (the walk's birth-site check)
-- across a closure-captured table, the row-valued spelling. The
-- never-called closure captures t; the fill of rows rides whatever
-- lane the capture admits (P20's scalar shape measured sound; this
-- is its row face, built here because P18's parameter spelling is
-- Card 44's pin and must not be duplicated). The leak oracle is the
-- exactly-once judge. Frame-Table Declaration: Frame A — t (every
-- access dynamic, base-exact on both sides), the body-local rows
-- are Frame S (their literal stores travel; the colliding row read
-- carries the [(b)] travel mark with b = 0).
local t = {}
local f = function()
  return t[0]
end
local i = 0
while i < 4 do
  local r = {}
  r[0] = i
  t[i] = r
  i = i + 1
end
local a = 0
local b = 0
print(t[a][(b)])
