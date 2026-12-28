-- cap_do_shadow (the s4_shadow trap): the caller's do block declares
-- a local p — a DIFFERENT binding than the callee's parameter p. The
-- old capture_owner tried the raw scope-stack index first, and the
-- merged inline stack's slot at the walk depth held the CALLER's p:
-- the closure silently captured the caller's row and printed 999
-- where the program prints 10. Resolution is by binding identity
-- (name + declaring walk depth + generation), innermost-first, so
-- the factory prints 10 and the caller's own p stays 999.
local function factory(p)
  do
    local g = function() return p[0] end
    print(g())
  end
end
do
  local p = {999}
  factory({10})
  print(p[0])
end
