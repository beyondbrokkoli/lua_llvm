local a = {1, 2}
local b = {3, 4}
local i = 0
a[i], a, i = 9, b, 1
print(a[0], i)
