local x = { {1}, {2} }
local y = x[0]
local g = function() return y[0] end
print(g())
