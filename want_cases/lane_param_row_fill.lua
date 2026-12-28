-- lane_param_row_fill — Card 44 (b), P18: the callee's ROW-valued
-- fill (t[i] = {i}) over its parameter displaced the caller's owned
-- rows — the raw arm's stores overwrote the span slots the caller's
-- rows housed, and the death sweep reclaimed neither side cleanly:
-- `alm leak error: 4 allocation(s) leaked at exit` on both surfaces
-- (the leak oracle is the ownership witness; #a is the border face).
-- The law: no local allocation, no claim — the callee's fill rides
-- the checked lane, set_core's displacement keeps own the slots, and
-- the leak oracle answers clean. The Luas say 9.
local function fill(t, n)
  local i = 0
  while i < n do
    t[i] = {i}
    i = i + 1
  end
end
local a = {}
local i = 0
while i < 10 do
  a[i] = {i}
  i = i + 1
end
fill(a, 4)
print(#a)
