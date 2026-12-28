-- Card 10 (S16): the alias-base store through a param, the callee's
-- own borrower. The callee aliases its param (`local u = t`) and
-- stores through the alias: at HEAD (e159849) the store recorded
-- NOTHING (the obj is not a param name), so the param carried no cell
-- ghost, the alias copied no aliases, and the store lowered keepless —
-- the runtime reclaimed the row under q and the read after the store
-- died the released-row fatal, rc 134, on every lane. Card 9's
-- breadcrumb hypothesized the alias copied G_t; the measurement
-- corrected it: the ghost's existence is gated on fn_store_params,
-- which is syntactic and saw only the param's own name as a store
-- base. The fix follows the alias chain in the stored-param fact and
-- records the alias-base store under the param's own displacement
-- fact, so the read through the alias mints the borrower ghost and
-- the store's root keep path plans Keep::Name(q) — Card 9's
-- mechanism, reached through the alias.
local a = { {1} }
local f = function(t)
  local u = t
  local q = u[0]
  u[0] = {0, 7}
  return q[0]
end
print(f(a))
