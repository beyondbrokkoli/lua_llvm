//! End-to-end `known_lease/*` xfail pins for the codegen defects
//! surfaced during the G4 verification pass (HEAD `22f87b7`).
//!
//! Each test runs the compiler outside `xfail` so a missing binary,
//! compiler panic, or unexpected early refusal fails loudly; only the
//! assertion of the fixed behaviour sits inside `common::xfail`. When
//! an agent lands a fix, `cargo test` fails loudly naming the lease —
//! retire the lease, promote a corpus case if the chosen surface law
//! wants one, and relock/bless on that card.
//!
//! Every lease was proven to have failure power before it landed: the
//! candidate fix applied in a scratch build turned exactly its own
//! lease red with the "defect is fixed" message.
//!
//! No lease stands in the tree: `field-obj-arm-scan` retired when S1
//! landed (Card 53, the arm-temp planner descends a Field's obj) — its
//! law is a corpus case now, `cases/91_pin_field_obj_arm_scan.lua`,
//! judged against both Lua runtimes. The three
//! float-literal ones (`float-literal-unspellable-{small,max,overflow}`)
//! were retired when `backend::spell_double` landed: that law is a
//! corpus case now, `cases/float_literal_extremes.lua`, judged against
//! both Lua runtimes. The two `-0.0` ones (`float-move-drops-neg-zero`,
//! `float-neg-zero-fsub`) retired when the sign of zero became a law of
//! the surface (D6): their case is `cases/neg_zero_sign.lua`.
//! `floor-div-neg1-sign` retired when the guarded `//` path learned the
//! wrapping negation (B1): its case is `cases/floor_div_neg_one.lua`.
