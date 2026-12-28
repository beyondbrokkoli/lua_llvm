-- Card 4 (S11.2): a nil store to a captured table owner. The closure
-- body sees the capture at its definition-site type (Card 11's stamp,
-- Card 3's lookup), so the Nil branch accepts and hold_entry keeps the
-- binding's type; the lowerer stores null through the cell and the
-- owning cell's runtime reclaim frees the housing — keepless, correct
-- with no borrower. lua5.4 prints released; the leak oracle stays
-- silent (the housing and its row are freed exactly once).
local a = { {5} }
local g = function() a = nil end
g()
print("released")
