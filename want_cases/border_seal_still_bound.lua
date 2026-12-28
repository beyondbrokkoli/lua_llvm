-- border_seal_still_bound — the still-bound law (Card 69; PLAN.md's
-- Card 69, the border seal under a shrinking enclosing bound). The
-- border seal is a PLAIN assignment (`border = entered ? final + k :
-- 0`), re-stamped at every exit of the sealed loop. Nested under an
-- enclosing loop that LOWERS the inner bound, each later exit stamps
-- below the cells the first entry wrote: at ff1fa2e this program
-- answered #t = 5 under --len=run where the Luas print 7, on a full
-- sequence (its length is defined — not a border choice). The law: a
-- nested loop keeps its border proof only while its bound cannot sit
-- lower on a later entry; this one's cannot be shown to (n = n - 1),
-- so the proof dies, the table is minted under the Run policy, and the
-- checked lane's stamp_border walks the contiguity frontier to 7. The
-- default lane keeps the catalogued len-reserve-base0 split (the
-- reserve's stamp, 8).
-- Frames: the store keys on the dynamic j; the literal reads on the
-- print line are held (--@, Frame A), so every lane runs this file
-- verbatim.
local t = {}
local n = 8
local i = 0
while i < 3 do
  local j = 0
  while j < n do
    t[j] = 1
    j = j + 1
  end
  n = n - 1
  i = i + 1
end
print(#t, t[6], t[7]) --@
