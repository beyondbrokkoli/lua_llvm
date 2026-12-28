local function helper(t)
  local q = t[0]
  t[0] = {9}
  return q[0]
end
local function rec(n, t)
  if n <= 0 then return helper(t) end
  return rec(n - 1, t)
end
local a = { {1} }
print(rec(2, a))
