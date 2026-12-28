-- Card 10 (S16): the alias-base store through a param, the caller's
-- borrower. The letter's spelling: the callee displaces a row the
-- CALLER still holds, and no call-site fact could see it — the
-- alias-base store recorded nothing, so no claim formed, no refusal
-- fired and no keep planned; the store lowered keepless and the print
-- after the call died the released-row fatal, rc 134. After the fix
-- the store records under the param's own fact, the call-site claim
-- forms, and the slot keep plans under the standing envelope (a
-- constant key, the sole store, exactly one site, called once) — the
-- direct-store twin's verdict, reached through the alias.
local a = { {1} }
local r = a[0]
local f = function(t)
  local u = t
  u[0] = {0, 7}
end
f(a)
print(r[0])
