-- nil_no_indexed_release — the indexed-release law's wording, pinned
-- (D3-rulings.md §5.3, Gate 3's hygiene note resolved). A nil LITERAL
-- never enters a table's cell: there is no key deletion, so the
-- refusal is total — every elem face, on every surface. The walk
-- types Expr::Nil as Conflict, which
-- used to let the store's elem decision die the generic one-scalar-kind
-- wording at whatever later read reported the lattice — incidental,
-- never naming nil, and not even guaranteed to fire at the store's own
-- line. The law's own wording now fires at the store, the same message
-- the checker's nil-literal law carries (one law, one wording, two
-- faces). The spellings all die the same death through this one seam:
-- the pinned bracket literal, the dot spelling t.k = nil, and the
-- dynamic key t[i] = nil (each verified; a refusing compile dies at
-- the first, so the pin carries the first face's line). The
-- ABSENT-READ route stays expressible — a Table<Any> destination holds
-- ALM_ANY_NIL through Card 20's box-on-exit; only the literal refuses.
local t = {}
t[0] = nil
print(t)
