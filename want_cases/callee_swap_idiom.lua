-- Card 9 (S15): the callee's own borrower — the natural swap idiom.
-- The callee reads the record's row into its own local, stores a fresh
-- row over the slot, and reads the old row back: the borrower lives
-- INSIDE the callee, so no call-site claim can see it (the caller's
-- scopes hold no borrower of this key) and the walk read the body at
-- its definition, where the param carried no aliases and typed
-- Pending — no ghost for q, no base for the store's planner to match,
-- the store lowered keepless, and the runtime reclaimed the row under
-- q. At HEAD (353f842) the read after the store died the released-row
-- fatal, rc 134, on every lane; the Luas print 1.
-- Card 9's fix: the stored param's walk binding carries a cell ghost
-- whose mint the call sites feed with the argument's aliases (the
-- ret-read fiction's twin), the read through the param mints a
-- borrower ghost chained to that base, and the store's root keep path
-- finds q and plans Keep::Name(q) — no call-site envelope needed (the
-- keep is per-call sound: it spares q's actual row whatever the key
-- hits, and q's death releases it through the detached lane).
local a = { {1} }
local f = function(t)
  local q = t[0]
  t[0] = {0, 7}
  return q[0]
end
local r = f(a)
print(r)
