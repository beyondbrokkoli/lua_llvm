-- O3.5 pin (A3b): the pending death's row escapes into a table-housing
-- store — `out[0] = r` re-houses the kept row, so the store's parent is
-- the row's sole owning owner and the pending death must DROP (a fired
-- death would free the re-housed row on its stale detached flag and the
-- housing's sweep would free the poisoned header again). At O3b the
-- death fired at the do-block's pop after the housing store and the
-- read died the presence-test fatal, rc 134.
local function mk() return { {1} } end
local m2 = mk
local out = { {} }
do
  local t = m2()
  local r = t[0]
  t[0] = {9}
  out[0] = r
end
print(out[0][0])
