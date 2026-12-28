-- Card 8 (S16): the skip-side twin of param_displace_cond_panic — the
-- arm-gated displacement whose gate is false at run time. The callee's
-- store lives inside an if arm that skips, so no row is displaced; the
-- borrower's row survives and prints its own content. The may-displace
-- claim forms and the slot keep is PLANNED for this shape too (the
-- claim does not know the arm will skip) — the keep is harmless when
-- the arm skips: no keep instruction lowers into the skip path, the
-- row is never displaced, never detached, and the borrower's
-- byte-gated detached release no-ops while the owner's tree frees the
-- row exactly once. Refusing this shape would be the false refusal
-- the may-displace policy exists to prevent: the compile cannot prove
-- which way the arm goes, and this spelling is a correct program.
local a = { {0, 0, 0, 3, 4} }
local r = a[0]
local f = function(t) if t[0][3] > t[0][4] then t[0] = {0, 7} end end
f(a)
print(r[0])
