-- EXPECT: 1	7
-- The displacement keep's boundary, kept visible: a row read out of a
-- function (`return t[0]`) reaches the caller untracked — the ghost
-- is minted on a parameter the walk never aliases — so the caller's
-- binding is no borrower the store can name. The judge prints 1 7.
-- The param row alias landed (Card 6, S9.2); flipped 12-06 in the
-- bridge, relocked the same day.
local a = { {1, 2}, {3, 4} }
local first = function(t)
    return t[0]
end
local r = first(a)
a[0] = {0, 7}
print(r[0], a[0][1])
