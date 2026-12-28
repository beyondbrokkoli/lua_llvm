-- mint_caps_shadow — Card 48's mint_caps pin (the by-name false
-- refusal): an inner scope's ffi.new bound cap 4 to the NAME `buf`
-- and mint_caps had no scope-exit or binding-identity cleanup, so the
-- OUTER same-named plain table was measured against a mint its
-- binding never held — `buf[9] = 5` refused at compile time (measured
-- at 783548f: "Table Bounds Error: 'buf' is a declared buffer of
-- capacity 4 — key 9 is beyond it"). The honest answer: the program
-- compiles — the wall answers for the binding that holds the mint,
-- keyed by the walk's recorded binding resolution (the shadow is a
-- different key); the outer table stores at 9 freely and prints
-- reached. The Luas have no ffi module — the oracle is declared
-- lua-fails, each Lua pinning its own failure wording. The honest
-- walls for bindings that DO hold the mint are the bridge's
-- ffi_static_key_over_capacity (direct) and the shadow's own
-- in-cap store below (key 0 < 4, compiles). Card 44's verify note is
-- answered here too: an ffi.new mint resolves a real lattice site
-- (pre_satisfied's site derivation reads it — measured, the FFI fill
-- family keeps its lane).
local ffi = require("ffi")
ffi.cdef("int cell[4];")
local buf = {}
do
  local buf = ffi.new("cell")
  buf[0] = 1
end
buf[9] = 5
print("reached")
