-- Card 14: --dynamic=minimal refuses the adopt-flip. This program
-- mixes every witnessed shape: the hook #1 store flip (m[0] = 2.5
-- widens {1}'s Integer cells), the hook #2 heterogeneous constructor
-- ({1, "s"}), the nested mix (a = {{1}} re-bound to {{"s"}} — the
-- inner kinds meet under a Tbl(Any) top-level join), a function-local
-- flip the name-keyed adopt_lines map cannot see, and an anonymous
-- constructor flip with no binding at all. The default surface accepts
-- all of it (dynamic cells; the Luas arbitrate the output below).
-- --dynamic=minimal refuses at the minimum (line, kind, site) witness
-- — here line 2, 'mixes Integer and Float — pass --dynamic=any' —
-- receipted by hand: the rig cannot pin a toggle-lane refusal message
-- yet (exit criterion 6 in A1-nil-design.md). The live receipts for
-- the other shapes on this tree: {1, "s"} alone refuses 'mixes
-- Integer and String' at its line; the nested rebind alone refuses
-- 'adopts a dynamic Any value' at line 1 (the inner {1} site adopts
-- the widened outer's Any inner on a later fixpoint pass — the
-- Propagate witness rides the outer ctor's line and wins the
-- (line, rank) minimum); the fn-local and anonymous flips refuse
-- 'mixes Integer and Float' at their lines. The combined
-- --nil=minimal --dynamic=minimal lane refuses identically: a
-- proven-absent read never touches the witness map, so the refusal
-- here is the flip's alone.
local m = {1}
m[0] = 2.5
local h = {1, "s"}
local a = {{1}}
a = {{"s"}}
local function f()
  local g = {1, 2.5}
  return g[0]
end
print(m[0], h[0], a[0][0], f(), ({1, 2.5})[0])
