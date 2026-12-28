-- Card 64: the boundary-typed store rides the adopt-flip. The audit's
-- program: a[0] = arg[0] fixes the boundary to Int (the single-typed
-- boundary law), then b[0] = arg[1] stores the boundary-typed read into
-- the Float row. Before the card the store refused 'type conflict —
-- Float vs Integer' on every surface; now it rides the adopt-flip like
-- the literal b[0] = 1 does — the default and --dynamic=any surfaces
-- widen b to elem Any, and --dynamic=minimal reports the Mix tax at the
-- store's line. The alm run's fatal is the pre-existing nil-store death
-- of the empty arg table (the boundary read's absent-slot face, OPEN.md
-- — every rig lane runs no args); the Luas store the absent slot as
-- plain absence and print ok.
local a = {1}
a[0] = arg[0]
local b = {2.5}
b[0] = arg[1]
print("ok")
