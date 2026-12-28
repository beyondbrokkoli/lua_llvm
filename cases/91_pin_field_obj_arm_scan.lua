-- EXPECT: true
-- EXPECT_LUA54: false
-- The lease `field-obj-arm-scan`'s shape, retired into the corpus
-- (S1, Card 53: the arm-temp planner descends a Field's obj). A
-- record ctor serves as a parenthesized Field read's object, and a
-- table ctor sits in the `and` arm's right operand: both stmt temps'
-- deaths are named. The ctor bound directly is the control pin
-- `l1_control_arm_temp_under_record_ctor` in tests/ownership_pins.rs.
-- The `and` arm's index literal rides the base-0 row law
-- (LUA_DIVERGENCES): the compat lane prints lua5.4's own `false`.

local r = ({ n = 1 == 1 and ({1})[0] == 1 }).n
print(r)
