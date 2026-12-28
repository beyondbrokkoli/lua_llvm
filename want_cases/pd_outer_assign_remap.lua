-- O3.5 pin (A6c3): the kept row escapes its scope by ASSIGNMENT — the
-- inner `y = r` must re-key the pending death onto the receiving
-- binding (the row's single free follows the row onto y's scope exit).
-- At O3b the death stayed keyed to the inner r and fired at the
-- do-block's pop, freeing the row y still reads — the presence test on
-- a released row, rc 134 (the A6c3_nostore control keeps the same
-- catalogued rc-134 face; this pin chases the assignment face only).
local function mk() return { {1} } end
local m2 = mk
local y
do
  local t = m2()
  local r = t[0]
  t[0] = {9}
  y = r
end
print(y[0])
