-- EXPECT: 41
-- Cell-backed locals: the face's
-- type is stamped depth-aware (var_type_at_depth): the Str shadow in
-- the do-block cannot split the face from Make's Int n, so the
-- judge-legal program compiles and returns 41 instead of the loud
-- false reject the depth-blind face stamp once produced.
local function Make()
    local n = 41
    local function F() return n end
    do
        local n = "hi"
        local f = F
        return f()
    end
end
print(Make())
