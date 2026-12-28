-- nan64_boundary_esize's resident module (Card 41, the two-stage case
-- shape). Reading arg seeds the boundary element to Any (an arg no
-- read consumes concretely stays Any); the returned table is the
-- boundary Any row with mixed words. The --lib build's boundary
-- report ([alm host] boundary: …) is the only runtime surface that
-- prints the row's esize, and NaN64 made it 8 — the case's liberr pin
-- carries that fact. NaN64-design.md §11.2.
local first = arg[0]
local t = {}
t[0] = 1
t[1] = 2.5
t[2] = true
t[3] = "hi"
t[4] = first
return t
