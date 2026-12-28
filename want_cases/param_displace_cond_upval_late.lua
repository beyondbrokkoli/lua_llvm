-- Card 8 (S16): the arm-gated displacement through an UPVALUE with the
-- borrower declared after the closure — the may-displace fact's
-- upvalue route. The walk descends into the closure body at its
-- definition, before the borrower exists, so the root path finds no
-- borrower and plans no Name keep; the gated store records a
-- may-displace upval key, the call site claims the borrower at that
-- key, and the slot keep plans on the gated store. At HEAD this shape
-- died the released-row fatal on the arm's firing side (measured at
-- 3bccf7f: rc 134) — no claim formed because fn_displace_upvals only
-- recorded unconditional stores. With the borrower declared BEFORE the
-- closure the shape was already correct (the root path's precise Name
-- keep covers it — dyn_key_displacement_upval_covered's mechanism at
-- constant key); this case holds the later-borrower half that needed
-- the may-displace fact. Same envelope as the param route: one call
-- site, root extent, sole store to the key, constant key.
local a = { {0, 0, 0, 3, 4} }
local g = function() if a[0][3] < a[0][4] then a[0] = {0, 7} end end
local r = a[0]
g()
print(r[0])
