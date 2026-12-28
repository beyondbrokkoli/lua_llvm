-- span_park_nil_write — the nil write has no runtime path (Card 68,
-- D1; runtime.md §2). There is no key deletion in this runtime: a nil
-- literal never enters a cell, and `t[k] = nil` refuses at the store
-- itself, for a key beyond the written extent as for any other. So
-- the lead's invariant "a nil write to a parked cell clears its bit"
-- has no code to hold it — nothing can clear a park's bit from the
-- source language — and no clear-bit path was invented for it. This
-- is the dynamic-key spelling of the indexed-release refusal (Card
-- 36's law, nil_no_indexed_release); the expressible route for a nil
-- into a cell is the absent read, pinned by span_park_boxed_nil. The
-- Luas have key deletion and print nil — a dialect refusal, graded by
-- the refusal's own wording.
-- Frames: dynamic keys.
local t = {}
local k = 500
t[k] = 7
t[k] = nil
print(t[k])
