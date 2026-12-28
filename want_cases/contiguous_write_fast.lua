-- contiguous_write_fast — the Q4 tripwires and the stale-park guard
-- (Card 34; D3-rulings.md). Four shapes, one law:
--
-- (1) the stale park + claimed fill: the pre-loop store `t[3] = 99`
--     parks (key 3 > len 0), the claimed fill's FAST stores cover the
--     parked key without evicting (the raw span write bypasses
--     set_core), and the read cores consult the span predicate BEFORE
--     the overflow map — so t[3] reads the fresh 3, never the stale
--     99. Without the span-first swap this exact program reads the
--     stale parked entry.
-- (2) the offset fill `o[a + 3] = a` (D3 Q4 conjunct 1): the claim's
--     first key lands at 3, not physical zero — the claim declines to
--     the checked lane, every store parks, and the skipped slots 1..2
--     answer ABSENT (nil; was: the sealed extent stamped len to 8 and
--     the zeroed cells loaded — 0, the hole).
-- (3) the strided fill `s[p] = p` with step 2 (conjunct 2): the frame
--     pop poisons the claim (the in-arm maintenance and the seal's
--     general-step extent both advance len past the skipped slots);
--     the skipped odd slots answer nil (was: 0 under the sealed
--     stride face).
-- (4) the conditional fill (conjunct 3): the store mints under an if,
--     so it declines; the skipped slots 1..2 answer nil (was: the
--     in-arm maintenance jumped len at the first taken store).
-- Every written key reads back through the overflow map (o[3], o[7],
-- s[6], c[5]); the Luas agree with every line — the pre-card compiler
-- disagreed on the three skipped faces. The case is wholly Frame A
-- (every literal-key line held with --@): the stored values are
-- key-coupled, so a shifted twin would read different cells and print
-- different numbers — base-exact is the honest spelling for a
-- presence-law pin.
local t = {}
t[3] = 99 --@
local i = 0
while i < 8 do
  t[i] = i
  i = i + 1
end
print(t[3]) --@
print(t[7]) --@
local o = {}
local a = 0
while a < 5 do
  o[a + 3] = a
  a = a + 1
end
print(o[1]) --@
print(o[3]) --@
print(o[7]) --@
local s = {}
local p = 0
while p < 8 do
  s[p] = p
  p = p + 2
end
print(s[1]) --@
print(s[6]) --@
local c = {}
local q = 0
while q < 6 do
  if 2 < q then
    c[q] = q
  end
  q = q + 1
end
print(c[1]) --@
print(c[5]) --@
