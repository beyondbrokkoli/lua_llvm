-- EXPECT: 2
-- Lua law: a same-scope redeclaration shadows — the new binding
-- replaces the old in this frame, and the walk plans the displaced
-- binding's release at its rebind death, so the shadow can neither
-- hijack an existing closure's capture nor leak its row. The judge
-- prints 2.
local x = 1
local x = 2
print(x)
