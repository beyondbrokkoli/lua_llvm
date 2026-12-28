-- moved_name_field_read — Card 80: the Field-read spelling joins the
-- possibly-moved law. A row stored into a cell moves its source name;
-- the pinned law (`row_moved_name_use`) refuses TABLE READS AND STORES
-- through a possibly-moved name, but `check_uses`'s `Expr::Field` arm
-- was EMPTY (`checks.rs:88`), so `u.v` compiled and the vacated
-- binding answered 0 where real Lua prints 1 — the silent wrong value
-- the audit #2 rider measured (the append-path twin: no park, no call
-- boundary needed). The fix wires the Field arm to `check_table_use`
-- exactly as `Expr::Index` does; the Index twin `u["v"]` refused all
-- along (the A/B that named the arm). The sibling audit rode the card:
-- `#u` already refuses (the Len arm carries `check_table_use`), and
-- the call-target face is unreachable (the function-value law refuses
-- a closure entering a computed cell before any move could matter).
local u = {v = 1}
local t = {}
t[0] = u
print(u.v)
