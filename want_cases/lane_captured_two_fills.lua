-- lane_captured_two_fills — Card 44 (a), P19: the caller fills its
-- locally allocated a [0..10); a closure capturing a holds a second
-- fill (never called). The closure's stores ran through the captured
-- register — not the ctor's register the policy map is keyed by — so
-- the store lane read the hardcoded Reserve default and, under
-- --len=run, the caller's honest 9 was stamped over: #a answered 0.
-- The law: the untracked-policy default is the SURFACE's policy,
-- never a hardcoded Reserve — under --len=run an unknown register's
-- table is Run, the checked lane, and #a answers the Luas' 9. (The
-- default lane's 10 is the reserve's stamp — the catalogued
-- len-reserve-base0 law; the never-called closure keeps it.)
local a = {}
local i = 0
while i < 10 do
  a[i] = i
  i = i + 1
end
local function f()
  local j = 0
  while j < 4 do
    a[j] = j
    j = j + 1
  end
end
print(#a)
