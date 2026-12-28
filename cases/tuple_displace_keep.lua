-- EXPECT: 0	7
-- EXPECT: 3
-- The sugar twin of row_displace_keep. `a[0][1], a[0] = 9, {0, 7}`
-- desugars into a Do block: the first target's obj latches a[0]'s row
-- into `tuple$o0`, the second target's store displaces that row in its
-- cell, the first store then writes through the latch. The latch is
-- the displaced row's borrower — the store spares it, the write lands
-- in it, and the block's exit releases it. The judge's GC answers the
-- same way; both Luas print 0 7. The ledger reads 3: a + its other
-- row + the new row (the latch's block closes before the print).
local a = { {1, 2}, {3, 4} }
a[0][1], a[0] = 9, {0, 7}
print(a[0][0], a[0][1])
print(sys_alloc_count())
