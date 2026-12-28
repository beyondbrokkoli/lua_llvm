-- O4a pin (p5c_valid_transfer, verbatim): the relaxation's proof
-- face, accept. The park with no later read of `u`: the move is
-- recorded, but no read of the moved binding ever happens, so the
-- read-time refusal never fires and the compile accepts — a clean
-- run, no leak. The displaced slot's row stays claimed by the moved
-- cell (the allocs ride the move), so the released-housing arm
-- cannot fire either.

local function park_it(t, u)
  t[100] = u
end
local u = {v = 1}
local t = {}
park_it(t, u)
print(t[100].v)
