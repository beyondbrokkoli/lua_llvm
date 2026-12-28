-- moved_name_field_read_park — Card 80: the park-path twin of
-- moved_name_field_read. The store parks (key 100 beyond the written
-- extent) and the Field read of the moved name must refuse exactly as
-- the Index twin does — the park's housing is irrelevant to the move
-- law, and the audit's p5b face (the silent 0 after the caller's own
-- re-store across a call boundary) dies with this arm: the caller's
-- field read through its own vacated binding now refuses at compile
-- time on both lanes.
local u = {v = 1}
local t = {}
t[100] = u
print(u.v)
