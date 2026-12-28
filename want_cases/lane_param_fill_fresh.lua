-- lane_param_fill_fresh — Card 44 (b), P17/P13, the honest parameter
-- fill: fill() fills its parameter t [0..6) and returns #t; the
-- caller allocates a fresh table and hands it over. At HEAD the
-- callee's fill planned a reserve on the parameter (the plan is keyed
-- by bare name) whose stamp answered #t = 6 on the default lane
-- (the Luas say 5), and the minted fast store on the Growing layout
-- ICEd --dump-ir at src/ir/render.rs:457 ("a fast store on a Growing
-- layout has no corpus witness") — the renderer's assert was the
-- tripwire; it stays. The law: no local allocation, no claim — the
-- plan drops the param base, the stores ride the checked lane, and
-- both lanes answer the Luas' 5 5; --dump-ir exits 0 (the commit's
-- manual receipt).
local function fill(t, n)
  local i = 0
  while i < n do
    t[i] = i
    i = i + 1
  end
  return #t
end
local a = {}
print(fill(a, 6), #a)
