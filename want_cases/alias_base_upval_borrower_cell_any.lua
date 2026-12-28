-- Card O2 (the pack's P8, unpinned at the cut SHAs): the borrower-cell
-- twin with the displacing store through the alias. The literal
-- `u[0] = {0, 7}` borrower spelling refuses on cell-kind (the row's
-- cells hold one scalar kind), so the Any-row twin is the accessible
-- form. Card O2's still-housed pruning removes the poisoned teardown's
-- second free; the store's fresh row rides a's tree sweep (the runtime
-- marks the housing row's contains_tables at the store). The
-- observable reads through the stored row (`a[0][0][1]` = 7) — the
-- `#a[0]` spelling splits unnamed on the len lanes (the border face
-- of a row stored through an alias), so the deep read is the
-- length-free witness.
local a = { {} }
local t = a[0]
local f = function()
  local u = t
  u[0] = {0, 7}
end
f()
print(a[0][0][1])
