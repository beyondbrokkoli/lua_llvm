-- FLAGS: --index-base=1
-- EXPECT: 0
-- EXPECT: 5
-- EXPECT: 1
-- EXPECT: 10	5
-- EXPECT: 2
-- EXPECT: 1	2	5
-- The literal [0] key under base 1 maps to physical -1 and routes
-- into the table's overflow/sparse
-- map, so t[0], u[0], and v[0] all read back 5 while #t/#u/#v stay
-- untouched (0, 1, 2). A literal [0] key under base 1 mints
-- CtorKey::Const(-1) at the parse choke point -- the first negative
-- Const in the compiler's history (at base 0 a bare Expr::Integer is
-- never negative; negative literals parse as UnaryOp(Neg) and ride
-- CtorKey::Expr). Every Const consumer is signed: the dedup set holds
-- physical slots, the threshold reads the shifted value, site_slots
-- is keyed i64, and the lowerer emits LoadInt -1 into the checked
-- table_set, where the runtime parks the entry in the overflow/sparse
-- map -- the constructor spelling of t[0] = 5. The border counts only
-- in-domain entries, and positional order is untouched ({10, [0] = 5}
-- and {[0] = 5, 1, 2} keep 1 and 2 cells of payload).
-- (Exact line count preserved for lock/!dbg stability.)
local t = { [0] = 5 }
print(#t)
print(t[0])
local u = { 10, [0] = 5 }
print(#u)
print(u[1], u[0])
local v = { [0] = 5, 1, 2 }
print(#v)
print(v[1], v[2], v[0])
