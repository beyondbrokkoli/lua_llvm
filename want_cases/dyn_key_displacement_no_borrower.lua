-- Card 7 (S14, F2): the no-borrower control. The callee's dynamic-key
-- store displaces a row nobody holds; with no borrower the call site
-- claims nothing, no keep is planned, and the store lowers plain —
-- the runtime reclaims the displaced row keepless. Unchanged by the
-- card: the slot keep's constant-key requirement only bites where a
-- borrower claims the record, and this shape never had one. The
-- read-back rides the same dynamic key inside the callee (a bare
-- integer argument cannot arbitrate across the shift — alm's internal
-- key 1 is not Lua's slot 1), and the row's element read shifts with
-- the base, so every lane prints the stored row's first element.
local a = { {1}, {2} }
local f = function(t, i) t[i] = {0, 7} print(t[i][0]) end
f(a, 1)
