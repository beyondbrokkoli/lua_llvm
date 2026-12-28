-- span_park_strided_witness — the span-resident park's own shape: a
-- strided fill and its witness reads (Card 68; runtime.md §2). Every
-- store of a stride-2 fill to 5000 and a stride-3 fill to 3000 jumps
-- past the written extent, so under the contiguous-write law each one
-- parks and `len` never moves; under Card 68 each park the doubling
-- envelope admits lives in its own span cell, present on its bit. The
-- fills cross the floor (1024 cells) and three doublings of the span,
-- so the floor's first parks and the envelope's later ones both ride.
-- The skipped keys sit INSIDE the allocated span as holes and must
-- read absent. The witnesses: each sum loop reads the whole stride
-- through the arithmetic face (a hole there is the nil-arithmetic
-- fatal, never a zero), and the print lines read a present key on
-- either side of 1024 and the holes beside them. Nothing here depends
-- on the housing — every lane answers the Luas outright.
-- Frames: the store keys are the loop variables (dynamic, Frame A);
-- the print lines' literals are held (--@), so every lane and both
-- Luas run this file verbatim.
local a = {}
local i = 0
while i < 5000 do
  a[i] = i
  i = i + 2
end
local b = {}
local j = 1
while j < 3000 do
  b[j] = j * 10
  j = j + 3
end
local sa = 0
i = 0
while i < 5000 do
  sa = sa + a[i]
  i = i + 2
end
local sb = 0
j = 1
while j < 3000 do
  sb = sb + b[j]
  j = j + 3
end
print(sa, a[4998], a[1022], a[1023], a[1024], a[1025]) --@
print(sb, b[2998], b[0], b[1023], b[1024]) --@
