-- EXPECT: 0
local a, b
a = function(n)
    if n > 0 then
        return b(n - 1)
    end
    return 0
end
b = function(n)
    if n > 0 then
        return a(n - 1)
    end
    return 0
end
print(a(3))
