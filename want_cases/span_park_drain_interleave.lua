-- span_park_drain_interleave — a drain that interleaves the two
-- housings (Card 68; runtime.md §3). Four parks on a fresh table, and
-- the doubling envelope sorts them (`index + 1 <= max(2 * cap, 1024)`):
-- 2000 is past the floor and parks in the map; 1023 is the floor's
-- last key and parks in its span cell (the span grows to 1024); 1999
-- and 2001 sit within one doubling of that span and park in theirs.
-- So the run waiting above key 1998 is bit, map, bit. The fill rides
-- the checked lane (a parameter fill, Card 44), so every store is
-- set_core's and the append at 1998 reaches the doorstep: the drain
-- takes bit 1999, finds bit 2000 clear, takes key 2000 from the map,
-- and bit 2001 after it — one run, two housings, `len` at 2002.
-- `#t` makes that observable (Card 49's lift): under --len=run the
-- healed extent reports 2001, the Luas' border for 0..2001. A drain
-- that cannot resume after a map hit stops at 2000 and reports 1999.
-- The default lane keeps the catalogued len-reserve-base0 split: the
-- parks' high-water stamp, 2002.
-- Frames: the store keys are literals held (--@) or the loop variable
-- (dynamic); the print line's literals are held.
local function fill(u, n)
  local i = 0
  while i < n do
    u[i] = i
    i = i + 1
  end
end
local t = {}
t[2000] = 7 --@
t[1023] = 8 --@
t[1999] = 9 --@
t[2001] = 10 --@
fill(t, 1999)
print(#t, t[1998], t[1999], t[2000], t[2001], t[2002], t[0]) --@
