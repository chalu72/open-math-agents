import OMAStatements.S_oeis_a107750

import Mathlib

/-!
# OEIS A107750: Barker's g.f. and the recurrence for n > 6

Closed form a(n + 3) = n + 3 + n / 3 (the numbers not congruent to 2 mod 4), from zeros(4m), zeros(4m+1), zeros(4m+2),
zeros(4m+3) = z + 2, z + 1, z + 1, z with z = zeros(m), and the lemma zeros(j) <= zeros(j+1) + 1.
-/

namespace A107750Corrected
open OMA.S_oeis_a107750 PowerSeries

theorem zeros_one_p47 : zeros 1 = 0 := by
  simp [zeros]

theorem zeros_even_p47 (m : ℕ) (hm : 0 < m) : zeros (2 * m) = zeros m + 1 := by
  have h0 : 2 * m ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have h1 : 2 * m % 2 = 0 := by omega
  have h2 : 2 * m / 2 = m := by omega
  unfold zeros
  rw [if_neg h0, if_neg hm0, Nat.digits_def' (by norm_num) (by omega), h1, h2]
  simp

theorem zeros_odd_p47 (m : ℕ) (hm : 0 < m) : zeros (2 * m + 1) = zeros m := by
  have h0 : 2 * m + 1 ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  unfold zeros
  rw [if_neg h0, if_neg hm0, Nat.digits_def' (by norm_num) (by omega), h1, h2]
  simp

theorem zeros_succ_p47 : ∀ j : ℕ, zeros j ≤ zeros (j + 1) + 1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [zeros]
      · rw [zeros_even_p47 m hm, zeros_odd_p47 m hm]
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [zeros]
      · have h := ih m (by omega)
        have e : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
        rw [zeros_odd_p47 m hm, e, zeros_even_p47 (m + 1) (by omega)]
        omega

theorem zeros_4m_p47 (m : ℕ) (hm : 0 < m) : zeros (4 * m) = zeros m + 2 := by
  have e : 4 * m = 2 * (2 * m) := by ring
  rw [e, zeros_even_p47 (2 * m) (by omega), zeros_even_p47 m hm]

theorem zeros_4m1_p47 (m : ℕ) (hm : 0 < m) : zeros (4 * m + 1) = zeros m + 1 := by
  have e : 4 * m + 1 = 2 * (2 * m) + 1 := by ring
  rw [e, zeros_odd_p47 (2 * m) (by omega), zeros_even_p47 m hm]

theorem zeros_4m2_p47 (m : ℕ) (hm : 0 < m) : zeros (4 * m + 2) = zeros m + 1 := by
  have e : 4 * m + 2 = 2 * (2 * m + 1) := by ring
  rw [e, zeros_even_p47 (2 * m + 1) (by omega), zeros_odd_p47 m hm]

theorem zeros_4m3_p47 (m : ℕ) (hm : 0 < m) : zeros (4 * m + 3) = zeros m := by
  have e : 4 * m + 3 = 2 * (2 * m + 1) + 1 := by ring
  rw [e, zeros_odd_p47 (2 * m + 1) (by omega), zeros_odd_p47 m hm]

theorem zeros_3_lt_4_p47 (j : ℕ) : zeros (4 * j + 3) < zeros (4 * (j + 1)) := by
  rw [zeros_4m_p47 (j + 1) (by omega)]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have e : 4 * 0 + 3 = 2 * 1 + 1 := by norm_num
    rw [e, zeros_odd_p47 1 (by norm_num), zeros_one_p47]
    omega
  · have h := zeros_succ_p47 j
    rw [zeros_4m3_p47 j hj]
    omega

theorem a_succ_eq_p47 (n m : ℕ) (h1 : a n < m) (h2 : zeros m ≠ zeros (a n))
    (h3 : ∀ k, a n < k → k < m → zeros k = zeros (a n)) : a (n + 1) = m := by
  have hm : m ∈ {m | a n < m ∧ zeros m ≠ zeros (a n)} := ⟨h1, h2⟩
  have hdef : a (n + 1) = sInf {m | a n < m ∧ zeros m ≠ zeros (a n)} := rfl
  have hs : sInf {m | a n < m ∧ zeros m ≠ zeros (a n)} ∈ {m | a n < m ∧ zeros m ≠ zeros (a n)} :=
    Nat.sInf_mem ⟨m, hm⟩
  have hle : sInf {m | a n < m ∧ zeros m ≠ zeros (a n)} ≤ m := Nat.sInf_le hm
  rw [hdef]
  by_contra hne
  exact hs.2 (h3 _ hs.1 (lt_of_le_of_ne hle hne))

theorem a0_p47 : a 0 = 0 := rfl

theorem a1_p47 : a 1 = 1 := by
  apply a_succ_eq_p47 0 1
  · rw [a0_p47]; norm_num
  · rw [a0_p47]; simp [zeros]
  · intro k hk1 hk2
    rw [a0_p47] at hk1
    omega

theorem a2_p47 : a 2 = 2 := by
  have z2 : zeros 2 = 1 := by
    have h := zeros_even_p47 1 (by norm_num)
    rw [zeros_one_p47] at h
    exact h
  apply a_succ_eq_p47 1 2
  · rw [a1_p47]; norm_num
  · rw [a1_p47, z2, zeros_one_p47]; norm_num
  · intro k hk1 hk2
    rw [a1_p47] at hk1
    omega

theorem a3_p47 : a 3 = 3 := by
  have z2 : zeros 2 = 1 := by
    have h := zeros_even_p47 1 (by norm_num)
    rw [zeros_one_p47] at h
    exact h
  have z3 : zeros 3 = 0 := by
    have h := zeros_odd_p47 1 (by norm_num)
    rw [zeros_one_p47] at h
    exact h
  apply a_succ_eq_p47 2 3
  · rw [a2_p47]; norm_num
  · rw [a2_p47, z2, z3]; norm_num
  · intro k hk1 hk2
    rw [a2_p47] at hk1
    omega

theorem a_step0_p47 (j : ℕ) (h : a (3 * j + 3) = 4 * j + 3) : a (3 * j + 3 + 1) = 4 * (j + 1) := by
  apply a_succ_eq_p47
  · rw [h]; omega
  · rw [h]
    exact (zeros_3_lt_4_p47 j).ne'
  · intro k hk1 hk2
    rw [h] at hk1
    omega

theorem a_step1_p47 (m : ℕ) (hm : 0 < m) (h : a (3 * m + 1) = 4 * m) :
    a (3 * m + 1 + 1) = 4 * m + 1 := by
  apply a_succ_eq_p47
  · rw [h]; omega
  · rw [h, zeros_4m_p47 m hm, zeros_4m1_p47 m hm]
    omega
  · intro k hk1 hk2
    rw [h] at hk1
    omega

theorem a_step2_p47 (m : ℕ) (hm : 0 < m) (h : a (3 * m + 2) = 4 * m + 1) :
    a (3 * m + 2 + 1) = 4 * m + 3 := by
  apply a_succ_eq_p47
  · rw [h]; omega
  · rw [h, zeros_4m1_p47 m hm, zeros_4m3_p47 m hm]
    omega
  · intro k hk1 hk2
    rw [h] at hk1 ⊢
    have e : k = 4 * m + 2 := by omega
    rw [e, zeros_4m1_p47 m hm, zeros_4m2_p47 m hm]

theorem a_closed_p47 : ∀ n : ℕ, a (n + 3) = n + 3 + n / 3 := by
  intro n
  induction n with
  | zero => exact a3_p47
  | succ n ih =>
    obtain ⟨j, hj⟩ : ∃ j, n = 3 * j ∨ n = 3 * j + 1 ∨ n = 3 * j + 2 := ⟨n / 3, by omega⟩
    rcases hj with rfl | rfl | rfl
    · have h := a_step0_p47 j (by rw [ih]; omega)
      rw [h]; omega
    · have e : 3 * j + 1 + 3 = 3 * (j + 1) + 1 := by ring
      rw [e] at ih
      have h := a_step1_p47 (j + 1) (by omega) (by rw [ih]; omega)
      have e2 : 3 * j + 1 + 1 + 3 = 3 * (j + 1) + 1 + 1 := by ring
      rw [e2, h]; omega
    · have e : 3 * j + 2 + 3 = 3 * (j + 1) + 2 := by ring
      rw [e] at ih
      have h := a_step2_p47 (j + 1) (by omega) (by rw [ih]; omega)
      have e2 : 3 * j + 2 + 1 + 3 = 3 * (j + 1) + 2 + 1 := by ring
      rw [e2, h]; omega

theorem a4_p47 : a 4 = 4 := a_closed_p47 1
theorem a5_p47 : a 5 = 5 := a_closed_p47 2
theorem a6_p47 : a 6 = 7 := a_closed_p47 3

theorem rec_big_p47 (m : ℕ) :
    (a (m + 7) : ℤ) = a (m + 6) + a (m + 4) - a (m + 3) := by
  have h7 := a_closed_p47 (m + 4)
  have h6 := a_closed_p47 (m + 3)
  have h4 := a_closed_p47 (m + 1)
  have h3 := a_closed_p47 m
  rw [show m + 4 + 3 = m + 7 by ring] at h7
  rw [show m + 3 + 3 = m + 6 by ring] at h6
  rw [show m + 1 + 3 = m + 4 by ring] at h4
  rw [h7, h6, h4, h3]
  omega

end A107750Corrected

open OMA.S_oeis_a107750 A107750Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a107750.main := by
  refine ⟨?_, ?_⟩
  · have h1 : ((1 - X) ^ 2 * (1 + X + X ^ 2) : ℤ⟦X⟧) = 1 - X ^ 1 - X ^ 3 + X ^ 4 := by
      ring
    have h2 : (X * (1 + X) * (1 + X ^ 2 - X ^ 3 + X ^ 4) : ℤ⟦X⟧) =
        X ^ 1 + X ^ 2 + X ^ 3 + X ^ 6 := by
      ring
    rw [h1, h2, mul_add, mul_sub, mul_sub, mul_one]
    ext n
    simp only [map_add, map_sub, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
    rcases Nat.lt_or_ge n 7 with h | h
    · interval_cases n <;> simp [a0_p47, a1_p47, a2_p47, a3_p47, a4_p47, a5_p47, a6_p47]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      have e1 : m + 7 - 1 = m + 6 := by omega
      have e2 : m + 7 - 3 = m + 4 := by omega
      have e3 : m + 7 - 4 = m + 3 := by omega
      simp only [e1, e2, e3]
      have hr := rec_big_p47 m
      simp
      linarith
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have e1 : m + 7 - 1 = m + 6 := by omega
    have e2 : m + 7 - 3 = m + 4 := by omega
    have e3 : m + 7 - 4 = m + 3 := by omega
    rw [e1, e2, e3]
    exact rec_big_p47 m

