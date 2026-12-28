-- entry_reentry_negative — the entry fact's re-entry law, the memory
-- face (Appendix A P1). The inner loop's guard k is a COPY of the
-- outer j (local k = j), and j descends across the outer loop's
-- iterations (j = j - 1). The lane scans each loop once, so the
-- frame's entry fact was stamped from the FIRST entry only (k = 0):
-- the minted fast arm wrote at data - 8*|k| on the later outer
-- iterations (k = -1, -2, ...) and the exe died `free(): invalid
-- size` (exit 134) at exit. The law: a constant is an entry fact at a
-- loop only if the literal decl that established it executes inside
-- every enclosing loop — j's decl sits outside the outer loop, so the
-- copy's provenance makes the entry fact None here and the claim
-- rides the checked lane, where set_core parks the negative keys and
-- every read answers what the Luas answer.
-- Frames: the stores key on the dynamic k (no literals); the reads
-- on the print line are held (--@, Frame A) so every lane reads the
-- same table cells.
local t = {}
local n = 4
local j = 0
local i = 0
while i < n do
  local k = j
  while k < n do
    t[k] = 7
    k = k + 1
  end
  j = j - 1
  i = i + 1
end
print(t[0], t[1]) --@
