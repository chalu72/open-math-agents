import OMAStatements.S_oeis_a267187

import Mathlib

/-!
# OEIS A267187: Barker's recurrence (for n > 9) and generating function

`a(n) = T(n, 4)`. For `n ≥ 5` one has `a(n) = T(4, n) + 1`, and `T(4, m + 4) = T(4, m) + 1`
for `m ≥ 1`, so `a(n + 4) = a(n) + 1` for `n ≥ 5`. This gives the recurrence
`a(n) = a(n-1) + a(n-4) - a(n-5)` for `n ≥ 10`. The g.f. identity is the same recurrence for
`n ≥ 10` together with the ten values `a(0..9) = 0, 3, 1, 4, 0, 6, 4, 7, 2, 7`.
-/

namespace A267187Corrected
open OMA.S_oeis_a267187 PowerSeries


lemma T_zero (j : ℕ) : T 0 j = 0 := by
  rw [T]
  simp

lemma T_diag (i : ℕ) : T i i = 0 := by
  rw [T]
  simp

lemma T_gt {i j : ℕ} (h : j < i) : T i j = T j i + 1 := by
  rw [T]
  rw [dif_neg (by omega), dif_pos h]

lemma T_lt {i j : ℕ} (h0 : 0 < i) (h : i < j) : T i j = T i (j - i) + 1 := by
  rw [T]
  rw [dif_neg (by omega), dif_neg (by omega)]

/-- `T 4 (m + 4) = T 4 m + 1` for `m ≥ 1`. -/
lemma T4_step (m : ℕ) (hm : 1 ≤ m) : T 4 (m + 4) = T 4 m + 1 := by
  rw [T_lt (by norm_num) (by omega)]
  have : m + 4 - 4 = m := by omega
  rw [this]

lemma a_big (n : ℕ) (hn : 5 ≤ n) : a n = T 4 n + 1 := by
  unfold a
  exact T_gt (by omega)

/-- `a (n + 4) = a n + 1` for `n ≥ 5`. -/
lemma a_step (n : ℕ) (hn : 5 ≤ n) : a (n + 4) = a n + 1 := by
  rw [a_big (n + 4) (by omega), a_big n hn, T4_step n (by omega)]

lemma a0 : a 0 = 0 := T_zero 4
lemma a1 : a 1 = 3 := by
  unfold a
  rw [T_lt (by norm_num) (by norm_num), T_lt (by norm_num) (by norm_num),
    T_lt (by norm_num) (by norm_num), T_diag]
lemma a2 : a 2 = 1 := by
  unfold a
  rw [T_lt (by norm_num) (by norm_num), T_diag]
lemma a3 : a 3 = 4 := by
  unfold a
  rw [T_lt (by norm_num) (by norm_num), T_gt (by norm_num), T_lt (by norm_num) (by norm_num),
    T_lt (by norm_num) (by norm_num), T_diag]
lemma a4 : a 4 = 0 := T_diag 4
lemma T41 : T 4 1 = 4 := by
  rw [T_gt (by norm_num), T_lt (by norm_num) (by norm_num), T_lt (by norm_num) (by norm_num),
    T_lt (by norm_num) (by norm_num), T_diag]
lemma T42 : T 4 2 = 2 := by
  rw [T_gt (by norm_num), T_lt (by norm_num) (by norm_num), T_diag]
lemma T43 : T 4 3 = 5 := by
  rw [T_gt (by norm_num), T_lt (by norm_num) (by norm_num), T_gt (by norm_num),
    T_lt (by norm_num) (by norm_num), T_lt (by norm_num) (by norm_num), T_diag]
lemma a5 : a 5 = 6 := by rw [a_big 5 (by norm_num), T4_step 1 (by norm_num), T41]
lemma a6 : a 6 = 4 := by rw [a_big 6 (by norm_num), T4_step 2 (by norm_num), T42]
lemma a7 : a 7 = 7 := by rw [a_big 7 (by norm_num), T4_step 3 (by norm_num), T43]
lemma a8 : a 8 = 2 := by rw [a_big 8 (by norm_num), T4_step 4 (by norm_num), T_diag]
lemma a9 : a 9 = 7 := by rw [a_step 5 (by norm_num), a5]

lemma rec_ (k : ℕ) : (a (k + 10) : ℤ) = a (k + 9) + a (k + 6) - a (k + 5) := by
  have h1 := a_step (k + 6) (by omega)
  have h2 := a_step (k + 5) (by omega)
  have e1 : k + 6 + 4 = k + 10 := by omega
  have e2 : k + 5 + 4 = k + 9 := by omega
  rw [e1] at h1
  rw [e2] at h2
  omega

end A267187Corrected

open OMA.S_oeis_a267187 A267187Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267187.main := by
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
    have e1 : k + 10 - 1 = k + 9 := by omega
    have e4 : k + 10 - 4 = k + 6 := by omega
    have e5 : k + 10 - 5 = k + 5 := by omega
    rw [e1, e4, e5]
    exact rec_ k
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : PowerSeries ℤ) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have hD : ((1 - X) ^ 2 * (1 + X) * (1 + X ^ 2) : PowerSeries ℤ) = 1 - X ^ 1 - X ^ 4 + X ^ 5 := by
      ring
    have hN : (X * (3 - 2 * X + 3 * X ^ 2 - 4 * X ^ 3 + 3 * X ^ 4 - X ^ 7 - X ^ 8) : PowerSeries ℤ) =
        C 3 * X ^ 1 - C 2 * X ^ 2 + C 3 * X ^ 3 - C 4 * X ^ 4 + C 3 * X ^ 5 - X ^ 8 - X ^ 9 := by
      rw [hC 2, hC 3, hC 4]
      ring
    rw [hD, hN, mul_add, mul_sub, mul_sub, mul_one]
    ext n
    simp only [map_add, map_sub, coeff_mul_X_pow', coeff_C, coeff_X_pow, coeff_mk]
    rcases Nat.lt_or_ge n 10 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
      have e1 : k + 10 - 1 = k + 9 := by omega
      have e4 : k + 10 - 4 = k + 6 := by omega
      have e5 : k + 10 - 5 = k + 5 := by omega
      have r := rec_ k
      simp only [e1, e4, e5]
      split_ifs
      all_goals first | omega | contradiction

