import OMAStatements.S_mo_306207

import Mathlib

/-!
# MathOverflow 306207: Tr(A^k) is the number of closed walks of length k

The (v,v) entry of A^k is the number of walks of length k from v to v; sum over v.
-/

namespace MO306207Corrected
open OMA.S_mo_306207

theorem p91_ncard_walks {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (v : Fin n) :
    ({w : G.Walk v v | w.length = k}.ncard : ℤ) = (G.adjMatrix ℤ ^ k) v v := by
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]

end MO306207Corrected

open OMA.S_mo_306207 MO306207Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_306207.main := by
  intro n d G _ _ k _
  unfold cycleCount
  rw [Matrix.trace, Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ => p91_ncard_walks G k v
