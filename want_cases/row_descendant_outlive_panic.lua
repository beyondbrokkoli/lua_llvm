local a = { { {1} } }
local outer = a[0]
local s = outer[0]
a[0] = { {5} }
outer = nil
print(s[0])
