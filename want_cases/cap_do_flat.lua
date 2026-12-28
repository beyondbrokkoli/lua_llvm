-- cap_do_flat (the mini shape): the same caller do-local shadow, but
-- the closure is created at the factory's TOP level — the alternate
-- env-construction path. The raw-index-first lookup hit the caller's
-- row here too (printed 999 999 at fd071d4); identity resolution
-- prints 10 then 999.
local function factory(p)
  local g = function() return p[0] end
  print(g())
end
do
  local p = {999}
  factory({10})
  print(p[0])
end
