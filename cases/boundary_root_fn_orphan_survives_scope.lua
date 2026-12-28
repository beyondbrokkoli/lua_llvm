-- EXPECT: 7
-- EXPECT: 1
-- A fn entry rides its name's binding depth: `assign_fn_binding`
-- scans the master scopes stack for the binding's home depth, so a
-- fn-ness assignment inside a `do` block over a binding with no fn
-- entry at any depth (`arg`, the boundary root) is written at the
-- root, not parked in the block's fn_scopes map — it survives the
-- block's exit and the call prints 7. The decl-assigned twin
-- (block_fn_rebind) covers the binding whose entry already exists;
-- the shadow twin below keeps its inner face while the outer fn
-- entry survives the inner decl untouched.
do
  arg = function() return 7 end
end
print(arg())
local g = function() return 1 end
do
  local g = 5
end
print(g())
