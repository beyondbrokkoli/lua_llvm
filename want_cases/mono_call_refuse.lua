-- mono_call_refuse — the monomorphic-call refusal, pinned (P10; Card
-- 39, the plan's A.5 prop ii). The first call fixes the callee's
-- signature (Integer); the second passes a String and the checker
-- refuses — calls are monomorphic. The pin is the load-bearing wall
-- for every NodeId-keyed fact computed inside a callee body (the
-- monomorphism ledger, facts.rs): expansion clones the body keeping
-- NodeIds, so all instances share every node, and this refusal is
-- what keeps every instance ruling every type-dependent fact the
-- same way. Its companion pins the ledger's other prop:
-- mono_call_arg_escape.
local function f(x) return x end
print(f(1))
print(f("s"))
