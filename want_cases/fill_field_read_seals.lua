-- fill_field_read_seals — Card 51, the Field-read spare (the lead's
-- ruling 12-14). Before the card, ONE string-key read of the claimed
-- fill base inside the loop inserted Kill::FieldRead, and the len
-- seal's gate tolerated only LenObserved — so the fill demoted to the
-- per-store span_len maintenance arm (extent maintained, the
-- loop-carried dependence that defeated the fill loops'
-- auto-vectorization, the defect Card 29 fixed). The spare: a
-- string-key read consults only the string map — get_skey_core and
-- alm_tbl_has's str path return before any len/span_len/border touch —
-- so the stale dense extent is unobservable through it, and the read
-- no longer kills the seal (the border proof already tolerated the
-- kill). The law covers the trapping skey twin too (Card 50): the skey
-- trap fires on a string-map miss without inspecting the dense extent.
-- The program: the fill stores t[i] = i * 2 unconditionally at the
-- body's top level (the Q4 shape); the probe read t.name rides the
-- guarded diamond (table-has miss -> the absent side IS the nil value,
-- so nil == "" folds false — both Luas agree); t.zzz = 1 pre-seeds the
-- str lane so the probe read is Indeterminate (a real runtime face,
-- not a compile-time fold). The prints are shift-invariant on purpose
-- (the fill_span_seal lesson: no literal keys, no # — the base-0
-- dialect split stays out of the pin): t[j] with j = i - 1 is the
-- sealed extent's last written cell (14), t[i] with i = 8 is the first
-- unwritten index answering absent through the box-on-exit diamond's
-- runtime probe (nil — the seal's exactness), hit = false. The IR
-- receipt (not pinnable in the rig): the fill rides extent sealed +
-- one table-span-seal at the loop's exit — the before-dump read extent
-- maintained with no seal.
local t = {}
t.zzz = 1
local hit = false
local i = 0
while i < 8 do
    t[i] = i * 2
    hit = t.name == ""
    i = i + 1
end
local j = i - 1
print(t[j])
print(t[i])
print(hit)
