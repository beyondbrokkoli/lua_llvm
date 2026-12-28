-- mono_call_arg_escape — call-arg escape, the monomorphism ledger's
-- other prop (the plan's A.5 prop i). A table passed to a call has
-- every absence proof on it killed (note_nil_escape, nil.rs), so the
-- callee's parameter read x[2] must not fold at compile time: it
-- lowers the presence call (the IR carries table-has, not a constant)
-- and the runtime answers. {10, 20} fills keys 0,1 on the base-0
-- surface, so [2] is absent everywhere and every side prints true —
-- but by the runtime presence answer, never by a fold: a fold here
-- would be keyed to the callee's node and shared by every instance of
-- f, while the table each call site passes is that site's own. The
-- refusal pinning the law's other half is mono_call_refuse.
local function f(x) return x[2] == nil end
local a = {10, 20}
print(f(a))
