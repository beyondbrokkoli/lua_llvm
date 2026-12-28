-- reverse_fill_border — the drain-border law (Card 49; PLAN.md
-- Appendix A's P9). A descending fill parks every store above the
-- cursor (the contiguous-write law, runtime.md §2); the lowest store
-- then appends at 0 and the catch-up drain (Card 37) heals the parked
-- run back into the span. The drain left `border` to the parks'
-- stamps, and a park stamps only at the contiguity frontier — here
-- slot 1's park is the lone stamp — so the healed extent reported
-- #t = 1 where the Luas report 7. The honest answer: the parks'
-- stamps cannot describe the healed extent; after a drain every
-- border inside (0, len) is invalid and the written extent's own
-- border is always valid. The ruled lift (the lead's Card 49 ruling,
-- superseding runtime.md §3's "border stays untouched"): under
-- --len=run, after a drain set_core raises border to that border —
-- len - 1 at base-0, len at base-1 — and only when it stands lower;
-- the Reserve surface is untouched and the fast lane never passes
-- through set_core. So both --len=run lanes answer the Luas' 7, and
-- a forward fill of the same extent prints the same 7 (the ruling's
-- verify item; len_run_border's first face). The default surface
-- keeps the catalogued len-reserve-base0 split: # renders the
-- reserve's stamp, 8.
-- Residual, measured and NOT fixed — outside the ruling's spelling:
-- a reverse fill ANCHORED AT KEY 1 under index base 0 (keys 1..8
-- descending) never appends (its lowest store is slot 1), so no
-- drain fires and # stays 1 where the Luas report 8. Measured after
-- the lift, the same program through each: alm --len=run → 1 ·
-- lua5.4 → 8 · luajit → 8 (alm default → 9, the reserve's stamp).
-- Frames: the store keys on the dynamic i; the literal reads on the
-- print line are held (--@, Frame A), so every lane runs this file
-- verbatim.
local t = {}
local n = 8
local i = n - 1
while i >= 0 do
  t[i] = i
  i = i - 1
end
print(#t, t[0], t[7]) --@
