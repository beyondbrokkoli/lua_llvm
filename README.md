`alm` is a Lua→LLVM compiler with no garbage collector. Instead, a shape walk proves at compile time when every table allocation can be freed (root exit, scope exit, do-block exit), and a runtime leak oracle (`alm leak error:`) verifies the proofs at run time. Everything in this compiler serves that proof machine.

When the analyzer can prove ownership across a call boundary—via inline instances on the auto lane or interprocedural return and borrow summaries on the compiled lane—it emits deterministic, pointer-identity-guarded releases with zero runtime refcounting. When it cannot prove soundness, it refuses at compile time with a pinned diagnostic whose wording is a published interface, backed by a quarantine allocator that turns any missed displacement into a loud abort rather than silent memory corruption. Machine-checked laws, allowlisted compile-diff refusals, and byte-locked IR goldens keep every lift earned and every boundary visible.


