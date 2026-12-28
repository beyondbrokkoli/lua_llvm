local t = { 10, 20 }
local n = sys_alloc_count()
if n < 0 then print("negative allocations") end
print(t[0])
print(t[1])
