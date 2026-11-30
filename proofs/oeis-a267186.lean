import OMAStatements.S_oeis_a267186

import Mathlib

/-!
# OEIS A267186 (T(n, 3) of A267181): recurrence for n > 7 and g.f.

For `n ≥ 4` the definition gives `T n 3 = T 3 n + 1`, and `T 3 (m + 4) = T 3 (m + 1) + 1`
(one subtraction step), so `a (m + 7) = a (m + 4) + 1` (`a_step`). With the values
`a 0, ..., a 7 = 0, 2, 3, 0, 5, 6, 2, 6` this gives the recurrence for every `n > 7` and the
coefficients of the generating function.
-/

namespace A267186Corrected
open OMA.S_oeis_a267186 PowerSeries

lemma T_zero (j : ℕ) : T 0 j = 0 := by
  rw [T]
  simp

lemma T_self (i : ℕ) : T i i = 0 := by
  rw [T]
  simp

lemma T_gt (i j : ℕ) (h : j < i) : T i j = T j i + 1 := by
  rw [T, dif_neg (by omega), dif_pos h]

lemma T_lt (i j : ℕ) (hi : i ≠ 0) (h : i < j) : T i j = T i (j - i) + 1 := by
  rw [T, dif_neg (by omega), dif_neg (by omega)]

lemma T12 : T 1 2 = 1 := by rw [T_lt 1 2 (by norm_num) (by norm_num), T_self]
lemma T13 : T 1 3 = 2 := by rw [T_lt 1 3 (by norm_num) (by norm_num), T12]
lemma T21 : T 2 1 = 2 := by rw [T_gt 2 1 (by norm_num), T12]
lemma T23 : T 2 3 = 3 := by rw [T_lt 2 3 (by norm_num) (by norm_num), T21]
lemma T30 : T 3 0 = 1 := by rw [T_gt 3 0 (by norm_num), T_zero]
lemma T31 : T 3 1 = 3 := by rw [T_gt 3 1 (by norm_num), T13]
lemma T32 : T 3 2 = 4 := by rw [T_gt 3 2 (by norm_num), T23]

/-- One subtraction step of the second argument. -/
lemma T3_step (m : ℕ) : T 3 (m + 4) = T 3 (m + 1) + 1 :=
  T_lt 3 (m + 4) (by norm_num) (by omega)

lemma a_big (m : ℕ) : a (m + 4) = T 3 (m + 4) + 1 := T_gt (m + 4) 3 (by omega)

lemma a0 : a 0 = 0 := T_zero 3
lemma a1 : a 1 = 2 := T13
lemma a2 : a 2 = 3 := T23
lemma a3 : a 3 = 0 := T_self 3
lemma a4 : a 4 = 5 := by rw [a_big 0, T3_step 0, T31]
lemma a5 : a 5 = 6 := by rw [a_big 1, T3_step 1, T32]
lemma a6 : a 6 = 2 := by rw [a_big 2, T3_step 2, T_self]

/-- For `n ≥ 4` the sequence satisfies `a(n + 3) = a(n) + 1`. -/
lemma a_step (m : ℕ) : a (m + 7) = a (m + 4) + 1 := by
  rw [a_big (m + 3), T3_step (m + 3), a_big m]

lemma a7 : a 7 = 6 := by rw [a_step 0, a4]

lemma rec_big (m : ℕ) : (a (m + 8) : ℤ) = a (m + 7) + a (m + 5) - a (m + 4) := by
  have h1 : a (m + 8) = a (m + 5) + 1 := a_step (m + 1)
  have h2 : a (m + 7) = a (m + 4) + 1 := a_step m
  rw [h1, h2]
  push_cast
  ring

end A267186Corrected

open OMA.S_oeis_a267186 A267186Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267186.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have e1 : m + 8 - 1 = m + 7 := by omega
    have e2 : m + 8 - 3 = m + 5 := by omega
    have e3 : m + 8 - 4 = m + 4 := by omega
    rw [e1, e2, e3]
    exact rec_big m
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) ^ 2 * (1 + X + X ^ 2) : ℤ⟦X⟧) = 1 - X ^ 1 - X ^ 3 + X ^ 4 := by
      ring
    have h2 : (X * (2 + X - 3 * X ^ 2 + 3 * X ^ 3 - X ^ 5 - X ^ 6) : ℤ⟦X⟧) =
        C 2 * X ^ 1 + X ^ 2 - C 3 * X ^ 3 + C 3 * X ^ 4 - X ^ 6 - X ^ 7 := by
      rw [← hC 2, ← hC 3]
      ring
    rw [h1, h2, mul_add, mul_sub, mul_sub, mul_one]
    ext n
    simp only [map_add, map_sub, coeff_mul_X_pow', coeff_C, coeff_X_pow, coeff_mk]
    rcases Nat.lt_or_ge n 8 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5, a6, a7]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      have e1 : m + 8 - 1 = m + 7 := by omega
      have e2 : m + 8 - 3 = m + 5 := by omega
      have e3 : m + 8 - 4 = m + 4 := by omega
      simp only [e1, e2, e3]
      rw [rec_big m]
      simp
      ring

