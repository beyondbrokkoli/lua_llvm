-- Card 4 (S11.2): the card's cited fatal half, the housing REBIND
-- through a closure with a live borrower (`a = { {6} }` displacing the
-- housing r borrows into). Card 6's rebind lanes already clean it —
-- the demoted cell's displaced row frees unboxed except r's keep — so
-- this pin holds the after-state the card demanded ("the borrower
-- shape lands as its measured after-state"): accept, prints 5
-- (base-1), rc 0, leak-free. The nil twin of this shape is
-- nil_through_closure_borrower.
local a = { {5} }
local r = a[0]
local g = function() a = { {6} } end
g()
print(r[0])
