-- Card 10 (S16): the alias-base store through an UPVALUE, the shape
-- that stays. The callee aliases its captured binding (`local u = t`)
-- and stores through the alias: the alias's scope-exit free fires on
-- the caller's record — the walk cannot see the caller's ownership —
-- and when the upvalue's cell OWNS the record (its initializer is its
-- own construction, Card 6's classification) the cell's runtime walk
-- frees the same tree at the caller's exit: prints 1, then the exit
-- DOUBLE FREE, rc 134, on every lane. A refusal is not the answer
-- here without new machinery: the hazard needs the owner-cell
-- classification in the walk (the borrower-cell spelling is clean
-- today, and suppressing the free there would leak the record — the
-- alias's death free is the record's only free on that route).
-- Pinned fatal under Card 2's net; the residual is the
-- alias-of-upvalue ownership class (D7/S10.2 territory).
local t = { {1} }
local r = t[0]
local f = function()
  local u = t
  u[0] = {0, 7}
end
f()
print(r[0])
