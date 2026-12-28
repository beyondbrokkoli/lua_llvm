-- Card 14: the --dynamic=minimal plumbing receipt on a program with
-- no adopt-flip: homogeneous cells only, no Any in sight. The flag
-- parses and changes nothing — the default and --dynamic=minimal
-- lanes compile and render identically, and the combined
-- --nil=minimal --dynamic=minimal lane runs green too (a
-- proven-absent read never touches the witness map: zero tax on both
-- minimal flags at once).
local t = {1, 2, 3}
local u = {}
u[0] = 7
u[1] = 8
print(t[0], u[0], u[1], t[1] + u[0])
