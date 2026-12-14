import OMAStatements.S_oeis_a080244

import Mathlib

/-!
# OEIS A080244: Mathar's recurrence for the sequence read with offset 0

The square root S of R = 1 + 6x + x^2 satisfies S^2 = R, hence 2 R S' = R' S, a three-term recurrence for its
coefficients; the generating function G satisfies (2 + 2x + 2x^2 - 2x^3) G = -1 - x + 2x^2 + S. The six-term relation
is a linear combination of these.
-/

namespace A080244Corrected
open OMA.S_oeis_a080244 PowerSeries

theorem p81_R_eq : R = C 1 + C 6 * X + X ^ 2 := by
  unfold R; simp only [map_one, map_ofNat]

theorem p81_hasSubst : HasSubst (R - 1) := by
  apply HasSubst.of_constantCoeff_zero'
  rw [p81_R_eq]; simp

theorem p81_S_sq : S ^ 2 = R := by
  have hB : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = 1 + X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num,
      PowerSeries.binomialSeries_nat, pow_one]
  unfold S
  rw [← subst_pow p81_hasSubst, hB, subst_add p81_hasSubst, subst_X p81_hasSubst]
  have h1 : subst (R - 1) (1 : PowerSeries ℚ) = (1 : PowerSeries ℚ) := by
    rw [← coe_substAlgHom p81_hasSubst, map_one]
  rw [h1]; ring

theorem p81_deriv :
    2 * R * PowerSeries.derivative ℚ S = PowerSeries.derivative ℚ R * S := by
  have h1 : PowerSeries.derivative ℚ (S * S) = PowerSeries.derivative ℚ R := by
    rw [← sq, p81_S_sq]
  rw [Derivation.leibniz, smul_eq_mul] at h1
  rw [← h1, ← p81_S_sq]; ring

theorem p81_dR : PowerSeries.derivative ℚ R = C 6 + C 2 * X := by
  ext n
  rw [coeff_derivative, p81_R_eq]
  rcases n with _ | _ | n
  · simp
  · simp [coeff_X_pow]; norm_num
  · simp [coeff_X_pow]

theorem p81_srec (k : ℕ) :
    2 * (coeff (k + 3) S * ((k : ℚ) + 3)) + 12 * (coeff (k + 2) S * ((k : ℚ) + 2))
      + 2 * (coeff (k + 1) S * ((k : ℚ) + 1))
      = 6 * coeff (k + 2) S + 2 * coeff (k + 1) S := by
  have h := congrArg (coeff (k + 2)) p81_deriv
  rw [p81_dR, p81_R_eq] at h
  have e1 : 2 * (C 1 + C 6 * X + X ^ 2) * PowerSeries.derivative ℚ S
      = C 2 * PowerSeries.derivative ℚ S + C 12 * (X * PowerSeries.derivative ℚ S)
        + C 2 * (X ^ 2 * PowerSeries.derivative ℚ S) := by
    simp only [map_one, map_ofNat]; ring
  have e2 : (C 6 + C 2 * X) * S = C 6 * S + C 2 * (X * S) := by ring
  rw [e1, e2] at h
  simp only [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul', coeff_derivative] at h
  simp at h
  linear_combination h

theorem p81_grel (m : ℕ) :
    2 * a (m + 3) + 2 * a (m + 2) + 2 * a (m + 1) - 2 * a m = coeff (m + 4) S := by
  set G := ((-1 - X + 2 * X ^ 2 + S)
      * (2 + 2 * X + 2 * X ^ 2 - 2 * X ^ 3 : PowerSeries ℚ)⁻¹) with hG
  have hD : (2 + 2 * X + 2 * X ^ 2 - 2 * X ^ 3 : PowerSeries ℚ) * G = -1 - X + 2 * X ^ 2 + S := by
    rw [hG, mul_comm, mul_assoc, mul_comm _ (2 + 2 * X + 2 * X ^ 2 - 2 * X ^ 3 : PowerSeries ℚ),
      PowerSeries.mul_inv_cancel, mul_one]
    simp
    rw [← map_ofNat C 2, constantCoeff_C]; norm_num
  have h := congrArg (coeff (m + 4)) hD
  have e1 : (2 + 2 * X + 2 * X ^ 2 - 2 * X ^ 3 : PowerSeries ℚ) * G
      = C 2 * G + C 2 * (X * G) + C 2 * (X ^ 2 * G) - C 2 * (X ^ 3 * G) := by
    simp only [map_ofNat]; ring
  have e2 : (-1 - X + 2 * X ^ 2 + S : PowerSeries ℚ) = S - C 1 - X + C 2 * X ^ 2 := by
    simp only [map_one, map_ofNat]; ring
  rw [e1, e2] at h
  simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul', coeff_C,
    coeff_X, coeff_X_pow] at h
  simp at h
  unfold a
  rw [← hG]
  linear_combination h

end A080244Corrected

open OMA.S_oeis_a080244 A080244Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a080244.main := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
  rw [show j + 5 - 1 = j + 4 by omega, show j + 5 - 2 = j + 3 by omega,
    show j + 5 - 3 = j + 2 by omega, show j + 5 - 4 = j + 1 by omega, show j + 5 - 5 = j by omega]
  have e2 := p81_grel (j + 2)
  have e1 := p81_grel (j + 1)
  have e0 := p81_grel j
  have sr := p81_srec (j + 3)
  push_cast at sr ⊢
  linear_combination ((j : ℚ) + 6) / 2 * e2 + (6 * (j : ℚ) + 27) / 2 * e1
    + ((j : ℚ) + 3) / 2 * e0 + 1 / 4 * sr
