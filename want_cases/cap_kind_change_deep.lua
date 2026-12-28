local n = 1
local g = function() local h = function() n = true end h() end
g()
print(n)
