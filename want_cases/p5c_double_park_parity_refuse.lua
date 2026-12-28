-- O4a pin (p5c_double_park, verbatim): the interproc parity twin of
-- p5_local_double_park. The second park re-moves `u` — the call's
-- argument read happens while the first park's move is already
-- recorded — so the refusal is the SAME pattern the local twin
-- produces at its second store: `'u' may be moved here`. Parity is
-- the pin: the callee boundary must move the argument exactly as the
-- inline store moves the local.

local function park_it(t, u)
  t[100] = u
end
local u = {v = 1}
local t = {}
local t2 = {}
park_it(t, u)
park_it(t2, u)
print(t[100].v, t2[100].v)
