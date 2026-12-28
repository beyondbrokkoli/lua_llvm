-- Card 10 (S16): the nested closure sharing the cell, the ICE. The
-- store is the DIRECT param store (no alias): at HEAD the compiler
-- itself aborted — the return arm's escape-keep gate called ptr_of on
-- the return's value register, a scalar (the read `g()[0]` lowers to
-- an Int), and ptr_of panics on a repr mismatch instead of returning
-- Err — the "a scalar return skips it entirely" gate was dead code
-- that panicked on its own skip path. The gate now reads the variant:
-- a scalar return escapes nothing, so the keep-frees fire with their
-- own planned keeps alone and the detached release rides its own lane.
-- The walk's reach for the return is the callee's (the call's ret
-- reach), which over-approximates the row escape; the escape skip is
-- what makes that harmless.
local a = { {1} }
local f = function(t)
  local q = t[0]
  local g = function() return q end
  t[0] = {0, 7}
  return g()[0]
end
print(f(a))
