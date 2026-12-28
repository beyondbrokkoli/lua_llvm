-- Card 10 follow-up (the alm_bridge leak class, 12-09): the root rebind
-- of a captured owner to a fresh ctor, with two alias readers of the
-- closure. At HEAD (6ee354d) this leaked exactly 1 allocation at exit
-- (semantics correct on every lane). The mechanism: the closure copies
-- sever the captured binding (the possibly-moved law — the outer
-- name's register IS the cell after boxing), so `t`'s shape is
-- MOVED_ROOT when the rebind walks it; rebind_death saw no displaced
-- sites and granted nothing, and the old record {1} lost its freer —
-- the cell is a borrower (the rebind demoted it, Card 6) so the env's
-- reclaim stops at the cell. The fix: sever_creation_captures archives
-- the binding's real sites before the poison erases them, and
-- rebind_death consults the archive when the old shape is poison-only
-- — the grant lane's lowering frees the cell's current content,
-- exactly the value the poison displaced. A MOVE poison outside the
-- capture sever must never grant (the receiver owns the moved value),
-- which is why the archive is the capture sever's own.
local t = {1}
local g = function() print(t[0]) end
local h = g
t = {2}
h()
g()
