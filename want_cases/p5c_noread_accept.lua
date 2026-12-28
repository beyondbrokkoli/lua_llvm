-- O4a pin (p5c_noread, verbatim): the displacing loop with no later
-- read of `u` — the relaxation's second proof face, accept. The
-- loop's stores displace the parked slot, the keep machinery rides
-- `u`'s pending death exactly as O3.5 left it, and the moved-read
-- arm stays silent (the only read is through the loop's fresh rows).
-- Clean run, no leak, byte-identical to the O3.5 binary on the whole
-- corpus. The loop's variable-index store breaks the shift-up's
-- literal rewrite (the shifted Lua reads the 101st store's w), so
-- this case is dialect: shift: off runs the verbatim file on every
-- surface, and matrix: off keeps the single default lane — the exe
-- and both Luas agree on the verbatim program's own 100.

local function park_it(t, u)
  t[100] = u
end
local u = {v = 1}
local t = {}
park_it(t, u)
local i = 0
while i < 200 do
  t[i] = {w = i}
  i = i + 1
end
print(t[100].w)
