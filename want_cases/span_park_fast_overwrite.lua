-- span_park_fast_overwrite — the fast lane's raw store over a
-- span-resident park (Card 68; runtime.md §2, the stale-park
-- invariant; the targeted shape behind contiguous_write_fast's first
-- face). A park at 3 sets its bit. On the default surface the claimed
-- fill's FAST stores write cells 0..7 raw and stamp `len` at the exit
-- — no runtime call, so nothing evicts and nothing clears the bit: it
-- stays set below `len`, STALE. Every reader consults [0, len) before
-- the bit, so the stale bit is unreachable: the fresh value answers on
-- the plain get and on the arithmetic face alike. On --len=run the
-- claim's store rides the checked lane (the span seal still stands),
-- where the append at 3 goes through the runtime — that lane is the
-- control. Then the table goes on as an ordinary one: a park at 10,
-- two appends through the runtime to its doorstep and across it, and
-- the next key absent. Every lane answers the Luas outright.
-- Frames: dynamic keys except the held print lines (--@).
local t = {}
local k = 3
t[k] = 99
local i = 0
while i < 8 do
  t[i] = i
  i = i + 1
end
print(t[3], t[3] + 1000, t[7], t[8]) --@
local m = 10
t[m] = 100
local j = 8
while j < 10 do
  t[j] = j
  j = j + 1
end
print(t[8], t[9], t[10], t[11]) --@
