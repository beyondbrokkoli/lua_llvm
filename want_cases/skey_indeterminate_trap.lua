-- skey_indeterminate_trap — Card 50 (Q11 ruled yes 12-14): the str
-- lane joins the trap. Before the card, an Indeterminate string-key
-- read consumed by arithmetic silently rendered the ZERO lane on a
-- string-map miss (get_skey_core's C::from_lane(0) — P14, the str
-- lane's silent zero): this program printed `2` then `1` where both
-- Luas die the nil-arithmetic fatal on the second read. After: the
-- read rides the skey trap twin (alm_tbl_get_trap_skey via
-- get_skey_trap_core) — a HIT returns the value (the first print's
-- `2` is the honesty pin: the trap fires on the map miss only, never
-- on a present key), a MISS dies Lua's own error word-for-word — the
-- card retires a silent wrong answer, not a fatal. The law (nil.md
-- §4, with Card 51's spare): the skey trap fires on a string-map miss
-- without inspecting the dense extent — len, span_len, border are
-- untouched by the face, so the Field-read spare covers the trapping
-- reads too. The const-key ABSENT reads keep F1–F5's compile-time
-- faces exactly (the nil_reads fold precedes the trap; arithmetic on
-- a proven-absent read refuses at compile time). The key is
-- variable-held and the second spelling reassigns it, so the second
-- read is Indeterminate — the trap's exact client. The Luas fail the
-- source on both lanes identically (pair-none, oracle: lua-fails);
-- the fatal is alm's pre-existing wording (NIL_ARITH).
local t = { hp = 1 }
local k = "hp"
print(t[k] + 1)
k = "mana"
print(t[k] + 1)
