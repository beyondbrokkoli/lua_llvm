-- entry_reentry_skipped — the entry fact's re-entry law, the honesty
-- face (Appendix A P2). The inner loop sits under an if that skips
-- the first outer iteration; its guard k copies the outer i, whose
-- decl sits outside the outer loop. The frame's entry fact was
-- stamped from the first scan (k = i = 0), but the loop's real first
-- entry has k = 1: the minted arm wrote t[0] nothing wrote (an
-- unwritten cell read as present-0) and the seal stamped len 6 from
-- a first store that never landed at physical zero. The law makes
-- the entry fact None here (the copy carries i's provenance —
-- established outside the enclosing loop), so the claim rides the
-- checked lane: t[0] stays nil. The default lane's #t is 6 — the
-- pre-header reserve's stamp (the reserve plan is the walk's, and it
-- still stands; the catalogued len-reserve-base0 law) — and the
-- --len=run lane agrees with the Luas at 5.
-- Frames: the stores key on the dynamic k; the literal reads on the
-- print line are held (--@, Frame A).
local t = {}
local m = 6
local i = 0
while i < 3 do
  if i > 0 then
    local k = i
    while k < m do
      t[k] = 1
      k = k + 1
    end
  end
  i = i + 1
end
print(t[0], t[1], #t) --@
