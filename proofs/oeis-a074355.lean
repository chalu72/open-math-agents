import OMAStatements.S_oeis_a074355

import Mathlib

/-!
# OEIS A074355: g.f. with denominator (1 - x - 3x^2)^2

The coefficients of q^0 and q^1 of the defining polynomial recurrence give a linear recurrence with
characteristic polynomial (x^2 - x - 3)^2, hence the g.f.
-/

namespace A074355Corrected
open OMA.S_oeis_a074355 PowerSeries


lemma a074355_nu_succ (n : ℕ) : nu 1 3 (n + 2) = Polynomial.C 1 * nu 1 3 (n + 1) +
    Polynomial.C 3 * (∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i) * nu 1 3 n := by
  rw [nu]

/-- Coefficients of the geometric sum `1 + q + ... + q^(N-1)`. -/
lemma a074355_geo (N j : ℕ) :
    (∑ i ∈ Finset.range N, (Polynomial.X : Polynomial ℤ) ^ i).coeff j = if j < N then 1 else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

/-- The constant coefficients `c0(n)` satisfy `c0(n+2) = c0(n+1) + 3 c0(n)`. -/
lemma a074355_c0 (n : ℕ) :
    (nu 1 3 (n + 2)).coeff 0 = (nu 1 3 (n + 1)).coeff 0 + 3 * (nu 1 3 n).coeff 0 := by
  rw [a074355_nu_succ, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.mul_coeff_zero, a074355_geo, if_pos (Nat.succ_pos n)]
  ring

/-- `a(m+3) = a(m+2) + 3 a(m+1) + 3 c0(m+1)`. -/
lemma a074355_c1 (m : ℕ) :
    a (m + 3) = a (m + 2) + 3 * a (m + 1) + 3 * (nu 1 3 (m + 1)).coeff 0 := by
  unfold a
  rw [a074355_nu_succ (m + 1), Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.mul_coeff_one, a074355_geo, a074355_geo,
    if_pos (Nat.succ_pos (m + 1)), if_pos (by omega : 1 < m + 1 + 1)]
  ring

lemma a074355_v0 : a 0 = 0 := by
  unfold a
  rw [nu]
  exact Polynomial.coeff_one
lemma a074355_v1 : a 1 = 0 := by
  unfold a
  rw [nu]
  exact Polynomial.coeff_C_succ
lemma a074355_v2 : a 2 = 0 := by
  unfold a
  rw [a074355_nu_succ 0, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.mul_coeff_one, a074355_geo, a074355_geo]
  have h0 : (nu 1 3 0).coeff 1 = 0 := a074355_v0
  have h1 : (nu 1 3 (0 + 1)).coeff 1 = 0 := a074355_v1
  rw [h0, h1]
  norm_num
lemma a074355_c00 : (nu 1 3 0).coeff 0 = 1 := by
  rw [nu]
  exact Polynomial.coeff_one_zero
lemma a074355_c01 : (nu 1 3 1).coeff 0 = 1 := by
  rw [nu]
  exact Polynomial.coeff_C_zero
lemma a074355_v3 : a 3 = 3 := by
  have h := a074355_c1 0
  have h1 : a (0 + 2) = 0 := a074355_v2
  have h2 : a (0 + 1) = 0 := a074355_v1
  have h3 : (nu 1 3 (0 + 1)).coeff 0 = 1 := a074355_c01
  rw [h1, h2, h3] at h
  simpa using h
lemma a074355_v4 : a 4 = 15 := by
  have h := a074355_c1 1
  have h1 : a (1 + 2) = 3 := a074355_v3
  have h2 : a (1 + 1) = 0 := a074355_v2
  have h3 : (nu 1 3 (1 + 1)).coeff 0 = 4 := by
    have h4 := a074355_c0 0
    have h5 : (nu 1 3 (0 + 1)).coeff 0 = 1 := a074355_c01
    rw [h5, a074355_c00] at h4
    simpa using h4
  rw [h1, h2, h3] at h
  simpa using h

/-- The order-4 recurrence with characteristic polynomial `(x^2 - x - 3)^2`. -/
lemma a074355_rec (m : ℕ) :
    a (m + 5) = 2 * a (m + 4) + 5 * a (m + 3) - 6 * a (m + 2) - 9 * a (m + 1) := by
  have h1 := a074355_c1 (m + 2)
  have h2 := a074355_c1 (m + 1)
  have h3 := a074355_c1 m
  have h4 := a074355_c0 (m + 1)
  linarith

end A074355Corrected

open OMA.S_oeis_a074355 A074355Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a074355.main := by
  have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : PowerSeries ℤ) = PowerSeries.C (OfNat.ofNat c) :=
    fun c _ => (map_ofNat PowerSeries.C c).symm
  have h1 : ((1 - (PowerSeries.X : PowerSeries ℤ) - 3 * PowerSeries.X ^ 2) ^ 2 : PowerSeries ℤ) =
      1 - PowerSeries.C 2 * PowerSeries.X ^ 1 - PowerSeries.C 5 * PowerSeries.X ^ 2
        + PowerSeries.C 6 * PowerSeries.X ^ 3 + PowerSeries.C 9 * PowerSeries.X ^ 4 := by
    rw [← hC 2, ← hC 5, ← hC 6, ← hC 9]
    ring
  have h2 : (9 * PowerSeries.X ^ 4 + 3 * PowerSeries.X ^ 3 : PowerSeries ℤ) =
      PowerSeries.C 9 * PowerSeries.X ^ 4 + PowerSeries.C 3 * PowerSeries.X ^ 3 := by
    rw [← hC 9, ← hC 3]
  rw [h1, h2, mul_add, mul_add, mul_sub, mul_sub, mul_one,
    mul_left_comm (PowerSeries.mk a) (PowerSeries.C 2) (PowerSeries.X ^ 1),
    mul_left_comm (PowerSeries.mk a) (PowerSeries.C 5) (PowerSeries.X ^ 2),
    mul_left_comm (PowerSeries.mk a) (PowerSeries.C 6) (PowerSeries.X ^ 3),
    mul_left_comm (PowerSeries.mk a) (PowerSeries.C 9) (PowerSeries.X ^ 4)]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_C, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> simp [a074355_v0, a074355_v1, a074355_v2, a074355_v3, a074355_v4]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have e1 : m + 5 - 1 = m + 4 := by omega
    have e2 : m + 5 - 2 = m + 3 := by omega
    have e3 : m + 5 - 3 = m + 2 := by omega
    have e4 : m + 5 - 4 = m + 1 := by omega
    simp only [e1, e2, e3, e4]
    have hr := a074355_rec m
    simp
    linarith

