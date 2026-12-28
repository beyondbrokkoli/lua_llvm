-- O3.5 pin (A3): the kept row owned ONLY by its pending death is
-- RETURNED. The returned register is the call phi's input, so a
-- register-id remap cannot cross the call boundary: the return edge must
-- REMATCH the death onto the frame's return channel and the call site
-- re-keys it onto the caller's receiving binding (`local res = h()`),
-- whose scope exit fires the single free. At O3b the death fired on the
-- return edge itself, freeing the row before the phi carried it — the
-- caller's read died the presence-test fatal, rc 134. The leak parity
-- rides the local-read control (the same helper reading r[0] locally
-- instead of returning it), measured first: leak 2.
local function mk() return { {1} } end
local m2 = mk
local function h()
  local t = m2()
  local r = t[0]
  t[0] = {9}
  return r
end
local res = h()
print(res[0])
