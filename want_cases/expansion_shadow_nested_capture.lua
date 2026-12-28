-- expansion_shadow_nested_capture — Card 59's pin (Card 11's
-- residual, the false refusal): a same-scope shadow declared in an
-- expansion body BETWEEN an inner closure's creation and its call
-- hijacked the NESTED closure's capture stamp. The walk pins h's
-- capture of x to the parameter (the pinning precedes the shadow
-- textually), but h's creation stamp runs inside g's expansion —
-- after the shadow replaced the parameter's frame entry — and the
-- depth-indexed live lookup answered for the shadow: `x + 1` refused
-- "'+' requires numeric operands" at HEAD (measured at deef075).
-- The honest answer: the program compiles and prints 2 — the capture
-- stamp reads the displacement archive (the type the recorded
-- binding had when the shadow displaced it) before the live stack;
-- the flat Card 11 shape, same-binding rebinds, and a shadow the
-- walk DID pin are the honest walls (the commit carries them).
local f = function(x)
  local g = function()
    local h = function() return x + 1 end
    return h()
  end
  local x = "s"
  return g()
end
print(f(1))
