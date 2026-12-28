-- Card 10 (S16): the param-rebind residual (Card 9's breadcrumb #2).
-- The callee rebinds its param to another record (`t = b`) and stores
-- through it: at HEAD the body's scope-exit site free fired on b's
-- record — the walk cannot see the caller's ownership — and the
-- caller's own binding death freed it again: prints 1, then the exit
-- DOUBLE FREE, rc 134. The fix is the breadcrumb's own direction: a
-- param never owns — the rebind's incoming record's real sites (the
-- ones the body did not mint) are marked borrowed, and the body's
-- scope-exit free never fires on them. The old value's release at the
-- rebind already filtered the param's cell ghost (Card 9).
local a = { {1} }
local b = { {7} }
local f = function(t)
  local q = t[0]
  print(q[0])
  t = b
  t[0] = {0, 7}
end
f(a)
