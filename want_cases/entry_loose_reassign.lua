-- entry_loose_reassign — the loose entry-value probe (path A: the
-- straight-line reassignment). The guard's pre-loop shape list is
-- [Lit(0), Lit(5)] (the decl and the plain assignment), so the
-- reserve plan's entry_lb — a MIN over shapes, not an entry value —
-- reads 0 while the runtime entry is 5. The last assignment
-- dominates, so every run enters the loop at 5: the fill's first
-- store lands at physical 5, and a fast arm minted off entry_lb
-- would make the slots below it readable. The honest answer: the
-- checked lane parks the jump writes and every never-written key
-- reads nil, like the Luas.
local t = {}
local i = 0
i = 5
while i < 10 do
  t[i] = 7
  i = i + 1
end
print(t[0], t[1], t[4], t[5], t[9]) --@
