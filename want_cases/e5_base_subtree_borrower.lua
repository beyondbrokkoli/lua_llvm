-- O7-audit pin (E1): the derived keep-temps base's subtree can hold a
-- LIVE upvalue's row — the base's free_except spares it (the surviving
-- borrowers strictly below the freed alloc — the binding-keyed lane's
-- keeps rule, mirrored; the keep-lane renders first, so the spare
-- precedes the binding's own free). Measured RED against the O7
-- binary: the maximal-base deep free killed `keep` inside the orphan
-- ctor's sweep — the presence-test fatal (a legal program, a real
-- UAF face the runtime caught loudly).
local keep = {11, 22}
local function f() return ({ a = keep, b = {33} }).b end
local b = f()
print(keep[0])
print(keep[1])
print(b[0])
