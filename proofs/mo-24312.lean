import OMAStatements.S_mo_24312

import Mathlib

/-!
# MathOverflow 24312: a continuous homomorphism of power series rings sends each variable to a series with nilpotent constant term

Continuity gives l with h(I^l) ⊆ I. Then h(Y_i)^l = h(Y_i^l) has constant coefficient 0, and the constant
coefficient is a ring homomorphism, so the l-th power of the constant coefficient of h(Y_i) is 0.
-/

namespace MO24312Corrected
open OMA.S_mo_24312



end MO24312Corrected

open OMA.S_mo_24312 MO24312Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_24312.main := by
  intro A _ m n h hc i
  classical
  obtain ⟨l, hl⟩ := hc 1
  refine ⟨l, ?_⟩
  have h1 : InPow l (MvPowerSeries.X i ^ l : MvPowerSeries (Fin m) A) := by
    intro d hd
    rw [MvPowerSeries.coeff_X_pow, if_neg]
    rintro rfl
    rw [Finsupp.degree_single] at hd
    exact lt_irrefl _ hd
  have h2 := hl _ h1 0 (by simp)
  rw [← map_pow MvPowerSeries.constantCoeff, ← map_pow h]
  exact h2
