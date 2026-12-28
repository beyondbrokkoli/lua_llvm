-- cap_do_nested (the s4 shape): a factory's parameter captured by a
-- closure created inside a nested do block, the call itself standing
-- in a caller do block. The lowerer's capture_owner used to try the
-- raw scope-stack index FIRST — but the callee's scopes ride the
-- caller's inlined stack, so the walk depth indexed the MERGED stack
-- and could land on a caller scope. With no same-name caller local
-- the shadowed map still answered, so this shape compiled correctly
-- before and after the identity-based fix: the no-shadow regression
-- guard (the closure must read the parameter, print 10, then done).
local function factory(p)
  do
    local g = function() return p[0] end
    print(g())
  end
end
do
  factory({10})
end
print("done")
