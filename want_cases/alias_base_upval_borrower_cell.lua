-- Card O2 (the pack's P7, unpinned at the cut SHAs): the borrower-cell
-- capture. `local t = a[0]` is captured while Borrowed (BoxedBorrower)
-- and the poisoned_cell_frees teardown freed a's row a second time at
-- root exit (measured DOUBLE FREE rc 134 at the cut SHAs — the case
-- header's "clean today" never held for this spelling). Card O2 prunes
-- the still-housed borrower from poisoned_cell_frees (C-2: the
-- solve-side predicate — undisplaced slot, rows still housed); a's own
-- tree sweep frees the row exactly once.
local a = { {1} }
local t = a[0]
local f = function()
  local u = t
  u[1] = 7
end
f()
print(a[0][0])
