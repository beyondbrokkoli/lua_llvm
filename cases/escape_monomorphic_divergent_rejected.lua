-- EXPECT: 6
-- Card F6b Stage 2a (the W6 lift): the divergent choice now rides the
-- fat-closure dispatch — `Choose` returns the {SimA, SimB} set and
-- `Drive` dispatches through the fat value. Card F6b Stage 2b (the
-- Ruling 3 lift): the compiled twin compiles too — the capture-free
-- targets join the set, the return fold mints the fat value's fn word
-- per edge, and the dispatch selects SimA at runtime.
local function SimA(x) return x + 1 end
local function SimB(x) return x * 2 end
local function Choose(c, a, b)
    if c then
        return a
    else
        return b
    end
end
local function Drive(f, n) return f(n) end
print(Drive(Choose(true, SimA, SimB), 5))
