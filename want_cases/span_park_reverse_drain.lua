-- span_park_reverse_drain — the catch-up drain over span-resident
-- parks, across bitmap word boundaries (Card 68; runtime.md §3). A
-- descending fill parks keys 129..1 in their own span cells: three
-- words of the bitmap — the first with bit 0 clear, the second FULL,
-- two bits in the third. The last store appends at 0 and the drain
-- walks the run a word at a time: 63 bits from offset 1, a full word
-- (run == 64, the all-ones mask arm), then 2 bits. `len` lands at 130.
-- `#t` is Card 49's lift: under --len=run a healed span reports the
-- written extent's own border, len - 1 at base-0 — 129, the Luas'
-- border for the full sequence 0..129. A drain that stops at a word
-- boundary leaves the lift short and this line red on the run lane.
-- The default lane keeps the catalogued len-reserve-base0 split: the
-- parks' high-water stamp, 130.
-- Frames: the store keys are the loop variable (dynamic); the print
-- line's literals are held (--@).
local t = {}
local n = 130
local i = n - 1
while i >= 0 do
  t[i] = i
  i = i - 1
end
print(#t, t[0], t[63], t[64], t[127], t[129]) --@
