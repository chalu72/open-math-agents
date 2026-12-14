import OMAStatements.S_mo_84165

import Mathlib

/-!
# MathOverflow 84165: the quintic Σ z_i^5 + 5ψ Π z_i is smooth for ψ^5 ≠ -1

If all partial derivatives vanish at z, then z_i^5 = -ψ P for all i with P = Π z_j; either P = 0 and z = 0, or the
product over i gives ψ^5 = -1.
-/

namespace MO84165Corrected
open OMA.S_mo_84165 MvPolynomial



end MO84165Corrected

open OMA.S_mo_84165 MO84165Corrected MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_84165.main := by
  intro ψ hψ z hz _
  by_contra hne
  simp only [not_exists, not_not] at hne
  have h0 := hne 0
  have h1 := hne 1
  have h2 := hne 2
  have h3 := hne 3
  have h4 := hne 4
  simp [F, Fin.sum_univ_five, Fin.prod_univ_five, MvPolynomial.pderiv_X] at h0 h1 h2 h3 h4
  set P : ℂ := z 0 * z 1 * z 2 * z 3 * z 4 with hP
  have a0 : z 0 ^ 5 = -ψ * P := by rw [hP]; linear_combination (z 0 / 5) * h0
  have a1 : z 1 ^ 5 = -ψ * P := by rw [hP]; linear_combination (z 1 / 5) * h1
  have a2 : z 2 ^ 5 = -ψ * P := by rw [hP]; linear_combination (z 2 / 5) * h2
  have a3 : z 3 ^ 5 = -ψ * P := by rw [hP]; linear_combination (z 3 / 5) * h3
  have a4 : z 4 ^ 5 = -ψ * P := by rw [hP]; linear_combination (z 4 / 5) * h4
  by_cases hP0 : P = 0
  · apply hz
    have ha : ∀ i, z i ^ 5 = 0 := by
      intro i
      fin_cases i
      · simpa [hP0] using a0
      · simpa [hP0] using a1
      · simpa [hP0] using a2
      · simpa [hP0] using a3
      · simpa [hP0] using a4
    funext i
    exact pow_eq_zero_iff (n := 5) (by norm_num) |>.mp (ha i)
  · have hc : P ^ 5 = (-ψ * P) ^ 5 := by
      calc P ^ 5 = z 0 ^ 5 * z 1 ^ 5 * z 2 ^ 5 * z 3 ^ 5 * z 4 ^ 5 := by rw [hP]; ring
        _ = (-ψ * P) ^ 5 := by rw [a0, a1, a2, a3, a4]; ring
    have hm : P ^ 5 * (ψ ^ 5 + 1) = 0 := by linear_combination hc
    rcases mul_eq_zero.mp hm with h | h
    · exact hP0 (pow_eq_zero_iff (n := 5) (by norm_num) |>.mp h)
    · exact hψ (by linear_combination h)
