-- the boundary read joins the guarded diamond (Ruling C): an absent
-- slot on the arg table is a boundary (seed) read with an Any face —
-- it rides the guarded BoxAny join and must render as nil, like the
-- Luas (pre-Card-74 it rendered 0). Plain [k] literals, so Frame S:
-- the arbitrated base-1 copy reads arg[1]/arg[2] — same absent slots.
print(arg[0])
print(arg[1] == nil)
