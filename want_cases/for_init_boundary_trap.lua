-- Card 79 · the for stencil's boundary control reads join the trap
-- face — the init spelling. The desugared for's init decl (`local i
-- = arg[0]`) is only recognizable by the desugar's exact Do shape
-- ([local var, local for$limit, while]); the walk records its bare
-- bracket read on the boundary row and the lowerer admits it to the
-- trap. Pre-card the loop RAN (alm printed 0..9 where the Luas die
-- "bad 'for' initial value (number expected, got nil)") — the worse
-- silent face: a loop that should not run, running. The local twin
-- (`for i = a[5], 10` on a local table) stays compile-refused; the
-- step is not in the dialect (the parse refusal "for-step is not in
-- the dialect" — the audit's recorded face).
for i = arg[0], 10 do
  print(i)
end
print("done")
