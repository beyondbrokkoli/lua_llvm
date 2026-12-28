-- Card 8 (S16) residual — TWO arm-gated stores to the same key. The
-- sole-store guard counts gated stores (fn_key_stores is
-- arm-depth-blind), so the keep plans for neither: a second store
-- would displace the first store's value — a row nobody holds — and
-- the slot keep would spare and detach exactly that orphan (the leak
-- param_displace_double_store's guard exists to prevent). The
-- may-displace policy never refuses (the both-skip spelling of this
-- program is correct and clean), so the firing side stays under the
-- net: the released-row fatal on every lane, deterministic under
-- Card 2's quarantine. The unconditional spelling of the same shape
-- refuses (param_displace_double_store) because its stores are
-- recorded displacements and the hazard is provable; the gated one
-- cannot refuse without false-refusing the skip spelling. A finer
-- lowering (keep the first store, plain the second) needs
-- execution-order facts in the planner and is deferred to the lead.
--
-- AUDITED by Card 28 (D2-rulings.md §4, sub-decision B — do NOT
-- blindly re-pin): the original replacement rows {0, 7} / {8, 9} made
-- the second guard read t[0][3] and t[0][4] of a 2-element row whose
-- amortized span was 8 — the tail's silence (present-zero) was
-- load-bearing: it let the comparison proceed to a false skip in alm
-- while the Luas died comparing nil < nil. The split kills the tail
-- (span_len is the written extent), so the unaudited guard would trap
-- FIRST (`attempt to perform arithmetic on a nil value`) and the
-- orphan-displace coverage would die with it. The audit enlarges the
-- replacement rows to five elements so both gated guards read WRITTEN
-- slots: the first guard reads 3 < 4 of {0, 0, 0, 3, 4}, the second
-- reads 5 < 9 of {0, 7, 2, 5, 9} — both stores fire, the second
-- displaces the first store's row (the orphan nobody holds), and the
-- original row stays the one whose released housing print(r[0])
-- touches: the pinned verdict keeps the orphan-displace fatal. The
-- growth-tail-now-traps verdict this case used to carry rides
-- nil_minimal_in_span_hole's re-derivation instead. The Luas run the
-- same enlarged program clean (they manage no memory: r reads the
-- original row, 0) — the alm-vs-Lua divergence is the pinned fatal
-- family's own, graded by the exe pin alone (the
-- param_displace_cond_dyn_key shape).
local a = { {0, 0, 0, 3, 4} }
local r = a[0]
local f = function(t)
  if t[0][3] < t[0][4] then t[0] = {0, 7, 2, 5, 9} end
  if t[0][3] < t[0][4] then t[0] = {8, 9, 1, 6, 3} end
end
f(a)
print(r[0])
