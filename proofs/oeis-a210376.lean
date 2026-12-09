import OMAStatements.S_oeis_a210376

import Mathlib

/-!
# OEIS A210376: g.f., closed form for n > 2 and recurrence for n > 6

a(n) is the coefficient of X^(n+4) in (1 + ... + X^n)^4 = (1 - X^(n+1))^4 / (1 - X)^4, which gives a five-term
inclusion-exclusion formula and a(n) = C(n+7, 3) - 80 for n >= 3.
-/

namespace A210376Corrected
open OMA.S_oeis_a210376 PowerSeries


/-- The count as a fourfold sum of an indicator. -/
lemma a210376_cnt (n : ℕ) : a n = ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), ∑ r : Fin (n + 1),
    ∑ s : Fin (n + 1), if (s : ℕ) + r + q + p = n + 4 then 1 else 0 := by
  unfold a
  rw [Finset.card_filter]
  refine (Fintype.sum_equiv ((Equiv.piCongrRight fun _ : Fin 2 => finTwoArrowEquiv (Fin (n + 1))).trans
      (finTwoArrowEquiv (Fin (n + 1) × Fin (n + 1)))) _
    (fun x : (Fin (n + 1) × Fin (n + 1)) × (Fin (n + 1) × Fin (n + 1)) =>
      if (x.2.2 : ℕ) + x.2.1 + x.1.2 + x.1.1 = n + 4 then 1 else 0)
    (fun M => ?_)).trans ?_
  · have h : (∑ i, ∑ j, (M i j : ℕ)) = (M 1 1 : ℕ) + M 1 0 + M 0 1 + M 0 0 := by
      simp only [Fin.sum_univ_two]
      omega
    rw [h]
    rfl
  · simp only [Fintype.sum_prod_type]

/-- The truncated geometric series `1 + X + ... + X ^ n`. -/
noncomputable def a210376P (n : ℕ) : PowerSeries ℤ := ∑ p : Fin (n + 1), X ^ (p : ℕ)

/-- The coefficients of the fourth power of the truncated geometric series count the 4-tuples. -/
lemma a210376_coeffP (n m : ℕ) : coeff m (a210376P n ^ 4) = ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
    ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), if (s : ℕ) + r + q + p = m then (1 : ℤ) else 0 := by
  have h : a210376P n ^ 4 = ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
      ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), (X : PowerSeries ℤ) ^ ((s : ℕ) + r + q + p) := by
    unfold a210376P
    simp only [pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum, ← pow_add]
  rw [h]
  simp only [map_sum, coeff_X_pow]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl
    fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : (s : ℕ) + r + q + p = m
  · rw [if_pos h1, if_pos h1.symm]
  · rw [if_neg h1, if_neg (fun h2 => h1 h2.symm)]

lemma a210376_a_coeff (n : ℕ) : (a n : ℤ) = coeff (n + 4) (a210376P n ^ 4) := by
  rw [a210376_coeffP, a210376_cnt]
  push_cast
  rfl

lemma a210376_geom (n : ℕ) : a210376P n * (1 - X) = 1 - X ^ (n + 1) := by
  unfold a210376P
  rw [Fin.sum_univ_eq_sum_range (fun i => (X : PowerSeries ℤ) ^ i) (n + 1)]
  exact geom_sum_mul_neg X (n + 1)

/-- The inverse of `(1 - X) ^ 4`. -/
noncomputable def a210376E : PowerSeries ℤ := mk fun j => ((Nat.choose (3 + j) 3 : ℕ) : ℤ)

lemma a210376_E : a210376E * (1 - X) ^ 4 = 1 := by
  have h := mk_one_pow_eq_mk_choose_add ℤ 3
  unfold a210376E
  rw [← h, ← mul_pow, mk_one_mul_one_sub_eq_one, one_pow]

lemma a210376_P4 (n : ℕ) : a210376P n ^ 4 = (1 - X ^ (n + 1)) ^ 4 * a210376E := by
  rw [← a210376_geom, mul_pow, mul_assoc, mul_comm ((1 - X) ^ 4), a210376_E, mul_one]

/-- Inclusion-exclusion: the coefficients of `(1 - X ^ (n + 1)) ^ 4 / (1 - X) ^ 4`. -/
lemma a210376_coef (n m : ℕ) : coeff m ((1 - X ^ (n + 1)) ^ 4 * a210376E) =
    ((Nat.choose (3 + m) 3 : ℕ) : ℤ)
      - 4 * (if n + 1 ≤ m then ((Nat.choose (3 + (m - (n + 1))) 3 : ℕ) : ℤ) else 0)
      + 6 * (if 2 * n + 2 ≤ m then ((Nat.choose (3 + (m - (2 * n + 2))) 3 : ℕ) : ℤ) else 0)
      - 4 * (if 3 * n + 3 ≤ m then ((Nat.choose (3 + (m - (3 * n + 3))) 3 : ℕ) : ℤ) else 0)
      + (if 4 * n + 4 ≤ m then ((Nat.choose (3 + (m - (4 * n + 4))) 3 : ℕ) : ℤ) else 0) := by
  have h4 : (C (4 : ℤ) : PowerSeries ℤ) = 4 := map_ofNat C 4
  have h6 : (C (6 : ℤ) : PowerSeries ℤ) = 6 := map_ofNat C 6
  have hx : (1 - X ^ (n + 1)) ^ 4 * a210376E = a210376E - C 4 * (X ^ (n + 1) * a210376E)
      + C 6 * (X ^ (2 * n + 2) * a210376E) - C 4 * (X ^ (3 * n + 3) * a210376E)
      + X ^ (4 * n + 4) * a210376E := by
    rw [h4, h6]
    ring
  rw [hx]
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', a210376E, coeff_mk]

lemma a210376_ch3 (N : ℕ) (h : 3 ≤ N) :
    (6 : ℤ) * ((Nat.choose N 3 : ℕ) : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have h1 : (m + 3) * Nat.choose (m + 2) 2 = Nat.choose (m + 3) 3 * 3 := Nat.add_one_mul_choose_eq (m + 2) 2
  have h2 : (m + 2) * Nat.choose (m + 1) 1 = Nat.choose (m + 2) 2 * 2 := Nat.add_one_mul_choose_eq (m + 1) 1
  rw [Nat.choose_one_right] at h2
  have h1' : ((m : ℤ) + 3) * ((Nat.choose (m + 2) 2 : ℕ) : ℤ) = ((Nat.choose (m + 3) 3 : ℕ) : ℤ) * 3 := by
    exact_mod_cast h1
  have h2' : ((m : ℤ) + 2) * ((m : ℤ) + 1) = ((Nat.choose (m + 2) 2 : ℕ) : ℤ) * 2 := by
    exact_mod_cast h2
  push_cast
  linear_combination (-2 : ℤ) * h1' - ((m : ℤ) + 3) * h2'

/-- The count for `n ≥ 3`: all compositions minus those with one part exceeding `n`. -/
lemma a210376_big (n : ℕ) (h : 3 ≤ n) : (a n : ℤ) = ((Nat.choose (n + 7) 3 : ℕ) : ℤ) - 80 := by
  rw [a210376_a_coeff, a210376_P4, a210376_coef, if_pos (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  have e1 : 3 + (n + 4 - (n + 1)) = 6 := by omega
  have e2 : 3 + (n + 4) = n + 7 := by omega
  have e3 : Nat.choose 6 3 = 20 := by decide
  rw [e1, e2, e3]
  push_cast
  ring

lemma a210376_cubic (n : ℕ) (h : 3 ≤ n) : 6 * (a n : ℤ) = -270 + 107 * n + 18 * n ^ 2 + n ^ 3 := by
  have h3 := a210376_ch3 (n + 7) (by omega)
  rw [a210376_big n h]
  push_cast at h3
  linear_combination h3

lemma a210376_a0 : a 0 = 0 := by
  have h : (a 0 : ℤ) = 0 := by
    rw [a210376_a_coeff, a210376_P4, a210376_coef]
    norm_num [Nat.choose]
  exact_mod_cast h

lemma a210376_a1 : a 1 = 0 := by
  have h : (a 1 : ℤ) = 0 := by
    rw [a210376_a_coeff, a210376_P4, a210376_coef]
    norm_num [Nat.choose]
  exact_mod_cast h

lemma a210376_a2 : a 2 = 10 := by
  have h : (a 2 : ℤ) = 10 := by
    rw [a210376_a_coeff, a210376_P4, a210376_coef]
    norm_num [Nat.choose]
  exact_mod_cast h

lemma a210376_a3 : a 3 = 40 := by
  have h := a210376_cubic 3 (by norm_num)
  have h2 : 6 * (a 3 : ℤ) = 240 := by
    rw [h]
    norm_num
  omega

lemma a210376_a4 : a 4 = 85 := by
  have h := a210376_cubic 4 (by norm_num)
  have h2 : 6 * (a 4 : ℤ) = 510 := by
    rw [h]
    norm_num
  omega

lemma a210376_a5 : a 5 = 140 := by
  have h := a210376_cubic 5 (by norm_num)
  have h2 : 6 * (a 5 : ℤ) = 840 := by
    rw [h]
    norm_num
  omega

lemma a210376_a6 : a 6 = 206 := by
  have h := a210376_cubic 6 (by norm_num)
  have h2 : 6 * (a 6 : ℤ) = 1236 := by
    rw [h]
    norm_num
  omega

lemma a210376_rec (m : ℕ) : (a (m + 7) : ℤ) =
    4 * a (m + 6) - 6 * a (m + 5) + 4 * a (m + 4) - a (m + 3) := by
  have h0 := a210376_cubic (m + 7) (by omega)
  have h1 := a210376_cubic (m + 6) (by omega)
  have h2 := a210376_cubic (m + 5) (by omega)
  have h3 := a210376_cubic (m + 4) (by omega)
  have h4 := a210376_cubic (m + 3) (by omega)
  push_cast at h0 h1 h2 h3 h4
  linarith

end A210376Corrected

open OMA.S_oeis_a210376 A210376Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a210376.main := by
  refine ⟨?_, fun n hn => a210376_cubic n (by omega), ?_⟩
  · have hc4 : (C (4 : ℤ) : PowerSeries ℤ) = 4 := map_ofNat C 4
    have hc6 : (C (6 : ℤ) : PowerSeries ℤ) = 6 := map_ofNat C 6
    have hc10 : (C (10 : ℤ) : PowerSeries ℤ) = 10 := map_ofNat C 10
    have hc15 : (C (15 : ℤ) : PowerSeries ℤ) = 15 := map_ofNat C 15
    have h1 : ((1 - X) ^ 4 : PowerSeries ℤ) = 1 - C 4 * X ^ 1 + C 6 * X ^ 2 - C 4 * X ^ 3 + X ^ 4 := by
      rw [hc4, hc6]
      ring
    have h2 : (X ^ 2 * (10 - 15 * X ^ 2 + 6 * X ^ 4) : PowerSeries ℤ) = C 10 * X ^ 2 - C 15 * X ^ 4 + C 6 * X ^ 6 := by
      rw [hc6, hc10, hc15]
      ring
    rw [h1, h2, mul_add, mul_sub, mul_add, mul_sub, mul_one,
      mul_left_comm (mk fun n => (a n : ℤ)) (C 4) (X ^ 1), mul_left_comm (mk fun n => (a n : ℤ)) (C 6) (X ^ 2),
      mul_left_comm (mk fun n => (a n : ℤ)) (C 4) (X ^ 3)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
    rcases Nat.lt_or_ge n 7 with h | h
    · interval_cases n <;> simp [a210376_a0, a210376_a1, a210376_a2, a210376_a3, a210376_a4, a210376_a5, a210376_a6]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      have e1 : m + 7 - 1 = m + 6 := by omega
      have e2 : m + 7 - 2 = m + 5 := by omega
      have e3 : m + 7 - 3 = m + 4 := by omega
      have e4 : m + 7 - 4 = m + 3 := by omega
      simp only [e1, e2, e3, e4]
      have hr := a210376_rec m
      simp
      linarith
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have e1 : m + 7 - 1 = m + 6 := by omega
    have e2 : m + 7 - 2 = m + 5 := by omega
    have e3 : m + 7 - 3 = m + 4 := by omega
    have e4 : m + 7 - 4 = m + 3 := by omega
    rw [e1, e2, e3, e4]
    exact a210376_rec m

