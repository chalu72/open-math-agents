import OMAStatements.S_oeis_a108630
import Mathlib

/-!
# A108630: Mathar's recurrence, in the indexing of the entry, proved from the generating function

Let `G = (1 + x - S) / (2 (1 + x + x^2))` with `S^2 = R = 1 - 2x - 7x^2 - 8x^3 - 4x^4`.
Differentiating `S * S = R` gives `2 S S' = R'`, hence `2 R S' = R' S`. With
`S = 1 + x - 2 (1 + x + x^2) G` this is a first-order linear differential equation for `G`
with polynomial coefficients (`ode`):

  (4 - 4x - 32x^2 - 68x^3 - 76x^4 - 48x^5 - 16x^6) G'
    = (-8 - 32x - 36x^2 - 20x^3) G + (4 + 12x + 24x^2 + 24x^3 + 8x^4).

The coefficient of `x^(n-2)` of this identity is four times the recurrence.

The lemma `S_sq` (`S * S = R`) follows the merged file `proofs/oeis-a108630.lean`.
-/

namespace A108630Corrected

open OMA.S_oeis_a108630 PowerSeries

/-- The generating function. -/
noncomputable def G : PowerSeries ℚ := (1 + X - S) * (2 * (1 + X + X ^ 2) : PowerSeries ℚ)⁻¹

lemma lit (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm

/-- `S ^ 2 = R` (as in the merged file proofs/oeis-a108630.lean). -/
lemma S_sq : S * S = R := by
  have hb : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = 1 + X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = ((1 : ℕ) : ℚ) by norm_num,
      PowerSeries.binomialSeries_nat, pow_one]
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])
  rw [← sq, S, ← coe_substAlgHom hs, ← map_pow, hb, map_add, map_one, substAlgHom_X]
  ring

lemma G_eq : 2 * (1 + X + X ^ 2) * G = 1 + X - S := by
  unfold G
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [lit]), mul_one]

/-- Derivative of a numeral. -/
lemma d_ofNat (c : ℕ) [c.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat c : ℚ⟦X⟧) = 0 := by
  rw [lit]; exact derivative_C

lemma d2 : d⁄dX ℚ (2 : ℚ⟦X⟧) = 0 := d_ofNat 2
lemma d4 : d⁄dX ℚ (4 : ℚ⟦X⟧) = 0 := d_ofNat 4
lemma d7 : d⁄dX ℚ (7 : ℚ⟦X⟧) = 0 := d_ofNat 7
lemma d8 : d⁄dX ℚ (8 : ℚ⟦X⟧) = 0 := d_ofNat 8

lemma d_R : d⁄dX ℚ R = -2 - 14 * X - 24 * X ^ 2 - 16 * X ^ 3 := by
  unfold R
  simp only [map_sub, Derivation.leibniz, derivative_pow, derivative_X, d2, d4, d7, d8, derivative_one,
    smul_eq_mul]
  push_cast
  ring

/-- The differential equation of the generating function. -/
lemma ode :
    (4 - 4 * X - 32 * X ^ 2 - 68 * X ^ 3 - 76 * X ^ 4 - 48 * X ^ 5 - 16 * X ^ 6) * d⁄dX ℚ G =
      (-8 - 32 * X - 36 * X ^ 2 - 20 * X ^ 3) * G + (4 + 12 * X + 24 * X ^ 2 + 24 * X ^ 3 + 8 * X ^ 4) := by
  have hS := S_sq
  have hG := G_eq
  -- derivative of S * S = R
  have A : S * d⁄dX ℚ S + S * d⁄dX ℚ S = -2 - 14 * X - 24 * X ^ 2 - 16 * X ^ 3 := by
    have := congrArg (d⁄dX ℚ) hS
    rw [Derivation.leibniz, d_R] at this
    simpa [smul_eq_mul] using this
  -- derivative of 2 (1 + X + X^2) G = 1 + X - S
  have B : 2 * (1 + 2 * X) * G + 2 * (1 + X + X ^ 2) * d⁄dX ℚ G = 1 - d⁄dX ℚ S := by
    have := congrArg (d⁄dX ℚ) hG
    simp only [map_sub, map_add, Derivation.leibniz, derivative_pow, derivative_X, d2,
      derivative_one, smul_eq_mul] at this
    push_cast at this
    linear_combination this
  unfold R at hS
  linear_combination
    2 * (1 - 2 * X - 7 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4) * B
      - (-2 - 14 * X - 24 * X ^ 2 - 16 * X ^ 3) * hG - S * A + 2 * (d⁄dX ℚ S) * hS

lemma a_eq (n : ℕ) : a n = coeff n G := rfl


end A108630Corrected

open OMA.S_oeis_a108630 PowerSeries A108630Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a108630.main := by
  intro n hn
  have hode := ode
  rw [show (4 - 4 * X - 32 * X ^ 2 - 68 * X ^ 3 - 76 * X ^ 4 - 48 * X ^ 5 - 16 * X ^ 6 : ℚ⟦X⟧) * d⁄dX ℚ G
        = C 4 * (X ^ 0 * d⁄dX ℚ G) - C 4 * (X ^ 1 * d⁄dX ℚ G) - C 32 * (X ^ 2 * d⁄dX ℚ G)
          - C 68 * (X ^ 3 * d⁄dX ℚ G) - C 76 * (X ^ 4 * d⁄dX ℚ G) - C 48 * (X ^ 5 * d⁄dX ℚ G)
          - C 16 * (X ^ 6 * d⁄dX ℚ G) by simp only [lit]; ring,
      show (-8 - 32 * X - 36 * X ^ 2 - 20 * X ^ 3 : ℚ⟦X⟧) * G + (4 + 12 * X + 24 * X ^ 2 + 24 * X ^ 3 + 8 * X ^ 4)
        = -(C 8 * (X ^ 0 * G)) - C 32 * (X ^ 1 * G) - C 36 * (X ^ 2 * G) - C 20 * (X ^ 3 * G)
          + (C 4 * X ^ 0 + C 12 * X ^ 1 + C 24 * X ^ 2 + C 24 * X ^ 3 + C 8 * X ^ 4) by simp only [lit]; ring]
    at hode
  rcases Nat.eq_or_lt_of_le hn with rfl | hn8
  · -- n = 7: coefficient of x^5
    have h := congrArg (coeff 5) hode
    simp only [map_sub, map_add, map_neg, coeff_C_mul, coeff_X_pow_mul', coeff_derivative,
      coeff_X_pow] at h
    norm_num at h
    simp only [a_eq]
    norm_num
    linear_combination (1 / 4 : ℚ) * h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    have E4 : k + 6 - 4 + 1 = k + 3 := by omega
    have E5 : k + 6 - 5 + 1 = k + 2 := by omega
    have F2 : k + 6 - 2 = k + 4 := by omega
    have F3 : k + 6 - 3 = k + 3 := by omega
    have i1 : ¬ (k + 6 = 1) := by omega
    have i2 : ¬ (k + 6 = 2) := by omega
    have i3 : ¬ (k + 6 = 3) := by omega
    have i4 : ¬ (k + 6 = 4) := by omega
    have h := congrArg (coeff (k + 6)) hode
    simp only [map_sub, map_add, map_neg, coeff_C_mul, coeff_X_pow_mul', coeff_derivative,
      coeff_X_pow] at h
    norm_num at h
    simp only [E4, E5, F2, F3, i1, i2, i3, i4, if_false, add_zero] at h
    simp only [a_eq]
    push_cast
    linear_combination (1 / 4 : ℚ) * h
