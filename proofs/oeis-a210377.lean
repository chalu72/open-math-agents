import OMAStatements.S_oeis_a210377

import Mathlib

/-!
# OEIS A210377: g.f., closed form for n > 3 and recurrence for n > 7

a(n) is the coefficient of X^(n+5) in (1 + ... + X^n)^4 = (1 - X^(n+1))^4 / (1 - X)^4, which gives a five-term
inclusion-exclusion formula and a(n) = C(n+8, 3) - 140 for n >= 4.
-/

namespace A210377Corrected
open OMA.S_oeis_a210377 PowerSeries


/-- The count as a fourfold sum of an indicator. -/
lemma a210377_cnt (n : ℕ) : a n = ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), ∑ r : Fin (n + 1),
    ∑ s : Fin (n + 1), if (s : ℕ) + r + q + p = n + 5 then 1 else 0 := by
  unfold a
  rw [Finset.card_filter]
  refine (Fintype.sum_equiv ((Equiv.piCongrRight fun _ : Fin 2 => finTwoArrowEquiv (Fin (n + 1))).trans
      (finTwoArrowEquiv (Fin (n + 1) × Fin (n + 1)))) _
    (fun x : (Fin (n + 1) × Fin (n + 1)) × (Fin (n + 1) × Fin (n + 1)) =>
      if (x.2.2 : ℕ) + x.2.1 + x.1.2 + x.1.1 = n + 5 then 1 else 0)
    (fun M => ?_)).trans ?_
  · have h : (∑ i, ∑ j, (M i j : ℕ)) = (M 1 1 : ℕ) + M 1 0 + M 0 1 + M 0 0 := by
      simp only [Fin.sum_univ_two]
      omega
    rw [h]
    rfl
  · simp only [Fintype.sum_prod_type]

/-- The truncated geometric series `1 + X + ... + X ^ n`. -/
noncomputable def a210377P (n : ℕ) : PowerSeries ℤ := ∑ p : Fin (n + 1), X ^ (p : ℕ)

/-- The coefficients of the fourth power of the truncated geometric series count the 4-tuples. -/
lemma a210377_coeffP (n m : ℕ) : coeff m (a210377P n ^ 4) = ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
    ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), if (s : ℕ) + r + q + p = m then (1 : ℤ) else 0 := by
  have h : a210377P n ^ 4 = ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
      ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), (X : PowerSeries ℤ) ^ ((s : ℕ) + r + q + p) := by
    unfold a210377P
    simp only [pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum, ← pow_add]
  rw [h]
  simp only [map_sum, coeff_X_pow]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl
    fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : (s : ℕ) + r + q + p = m
  · rw [if_pos h1, if_pos h1.symm]
  · rw [if_neg h1, if_neg (fun h2 => h1 h2.symm)]

lemma a210377_a_coeff (n : ℕ) : (a n : ℤ) = coeff (n + 5) (a210377P n ^ 4) := by
  rw [a210377_coeffP, a210377_cnt]
  push_cast
  rfl

lemma a210377_geom (n : ℕ) : a210377P n * (1 - X) = 1 - X ^ (n + 1) := by
  unfold a210377P
  rw [Fin.sum_univ_eq_sum_range (fun i => (X : PowerSeries ℤ) ^ i) (n + 1)]
  exact geom_sum_mul_neg X (n + 1)

/-- The inverse of `(1 - X) ^ 4`. -/
noncomputable def a210377E : PowerSeries ℤ := mk fun j => ((Nat.choose (3 + j) 3 : ℕ) : ℤ)

lemma a210377_E : a210377E * (1 - X) ^ 4 = 1 := by
  have h := mk_one_pow_eq_mk_choose_add ℤ 3
  unfold a210377E
  rw [← h, ← mul_pow, mk_one_mul_one_sub_eq_one, one_pow]

lemma a210377_P4 (n : ℕ) : a210377P n ^ 4 = (1 - X ^ (n + 1)) ^ 4 * a210377E := by
  rw [← a210377_geom, mul_pow, mul_assoc, mul_comm ((1 - X) ^ 4), a210377_E, mul_one]

/-- Inclusion-exclusion: the coefficients of `(1 - X ^ (n + 1)) ^ 4 / (1 - X) ^ 4`. -/
lemma a210377_coef (n m : ℕ) : coeff m ((1 - X ^ (n + 1)) ^ 4 * a210377E) =
    ((Nat.choose (3 + m) 3 : ℕ) : ℤ)
      - 4 * (if n + 1 ≤ m then ((Nat.choose (3 + (m - (n + 1))) 3 : ℕ) : ℤ) else 0)
      + 6 * (if 2 * n + 2 ≤ m then ((Nat.choose (3 + (m - (2 * n + 2))) 3 : ℕ) : ℤ) else 0)
      - 4 * (if 3 * n + 3 ≤ m then ((Nat.choose (3 + (m - (3 * n + 3))) 3 : ℕ) : ℤ) else 0)
      + (if 4 * n + 4 ≤ m then ((Nat.choose (3 + (m - (4 * n + 4))) 3 : ℕ) : ℤ) else 0) := by
  have h4 : (C (4 : ℤ) : PowerSeries ℤ) = 4 := map_ofNat C 4
  have h6 : (C (6 : ℤ) : PowerSeries ℤ) = 6 := map_ofNat C 6
  have hx : (1 - X ^ (n + 1)) ^ 4 * a210377E = a210377E - C 4 * (X ^ (n + 1) * a210377E)
      + C 6 * (X ^ (2 * n + 2) * a210377E) - C 4 * (X ^ (3 * n + 3) * a210377E)
      + X ^ (4 * n + 4) * a210377E := by
    rw [h4, h6]
    ring
  rw [hx]
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', a210377E, coeff_mk]

lemma a210377_ch3 (N : ℕ) (h : 3 ≤ N) :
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

/-- The count for `n ≥ 4`: all compositions minus those with one part exceeding `n`. -/
lemma a210377_big (n : ℕ) (h : 4 ≤ n) : (a n : ℤ) = ((Nat.choose (n + 8) 3 : ℕ) : ℤ) - 140 := by
  rw [a210377_a_coeff, a210377_P4, a210377_coef, if_pos (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  have e1 : 3 + (n + 5 - (n + 1)) = 7 := by omega
  have e2 : 3 + (n + 5) = n + 8 := by omega
  have e3 : Nat.choose 7 3 = 35 := by decide
  rw [e1, e2, e3]
  push_cast
  ring

lemma a210377_cubic (n : ℕ) (h : 4 ≤ n) : 6 * (a n : ℤ) = -504 + 146 * n + 21 * n ^ 2 + n ^ 3 := by
  have h3 := a210377_ch3 (n + 8) (by omega)
  rw [a210377_big n h]
  push_cast at h3
  linear_combination h3

lemma a210377_a0 : a 0 = 0 := by
  have h : (a 0 : ℤ) = 0 := by
    rw [a210377_a_coeff, a210377_P4, a210377_coef]
    norm_num [Nat.choose]
  exact_mod_cast h

lemma a210377_a1 : a 1 = 0 := by
  have h : (a 1 : ℤ) = 0 := by
    rw [a210377_a_coeff, a210377_P4, a210377_coef]
    norm_num [Nat.choose]
  exact_mod_cast h

lemma a210377_a2 : a 2 = 4 := by
  have h : (a 2 : ℤ) = 4 := by
    rw [a210377_a_coeff, a210377_P4, a210377_coef]
    norm_num [Nat.choose]
  exact_mod_cast h

lemma a210377_a3 : a 3 = 31 := by
  have h : (a 3 : ℤ) = 31 := by
    rw [a210377_a_coeff, a210377_P4, a210377_coef]
    norm_num [Nat.choose]
  exact_mod_cast h

lemma a210377_a4 : a 4 = 80 := by
  have h := a210377_cubic 4 (by norm_num)
  have h2 : 6 * (a 4 : ℤ) = 480 := by
    rw [h]
    norm_num
  omega

lemma a210377_a5 : a 5 = 146 := by
  have h := a210377_cubic 5 (by norm_num)
  have h2 : 6 * (a 5 : ℤ) = 876 := by
    rw [h]
    norm_num
  omega

lemma a210377_a6 : a 6 = 224 := by
  have h := a210377_cubic 6 (by norm_num)
  have h2 : 6 * (a 6 : ℤ) = 1344 := by
    rw [h]
    norm_num
  omega

lemma a210377_a7 : a 7 = 315 := by
  have h := a210377_cubic 7 (by norm_num)
  have h2 : 6 * (a 7 : ℤ) = 1890 := by
    rw [h]
    norm_num
  omega

lemma a210377_rec (m : ℕ) : (a (m + 8) : ℤ) =
    4 * a (m + 7) - 6 * a (m + 6) + 4 * a (m + 5) - a (m + 4) := by
  have h0 := a210377_cubic (m + 8) (by omega)
  have h1 := a210377_cubic (m + 7) (by omega)
  have h2 := a210377_cubic (m + 6) (by omega)
  have h3 := a210377_cubic (m + 5) (by omega)
  have h4 := a210377_cubic (m + 4) (by omega)
  push_cast at h0 h1 h2 h3 h4
  linarith

end A210377Corrected

open OMA.S_oeis_a210377 A210377Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a210377.main := by
  refine ⟨?_, fun n hn => a210377_cubic n (by omega), ?_⟩
  · have hc4 : (C (4 : ℤ) : PowerSeries ℤ) = 4 := map_ofNat C 4
    have hc6 : (C (6 : ℤ) : PowerSeries ℤ) = 6 := map_ofNat C 6
    have hc15 : (C (15 : ℤ) : PowerSeries ℤ) = 15 := map_ofNat C 15
    have hc20 : (C (20 : ℤ) : PowerSeries ℤ) = 20 := map_ofNat C 20
    have h1 : ((1 - X) ^ 4 : PowerSeries ℤ) = 1 - C 4 * X ^ 1 + C 6 * X ^ 2 - C 4 * X ^ 3 + X ^ 4 := by
      rw [hc4, hc6]
      ring
    have h2 : (X ^ 2 * (4 + 15 * X - 20 * X ^ 2 - 4 * X ^ 3 + 6 * X ^ 5) : PowerSeries ℤ) = C 4 * X ^ 2 + C 15 * X ^ 3 - C 20 * X ^ 4 - C 4 * X ^ 5 + C 6 * X ^ 7 := by
      rw [hc4, hc6, hc15, hc20]
      ring
    rw [h1, h2, mul_add, mul_sub, mul_add, mul_sub, mul_one,
      mul_left_comm (mk fun n => (a n : ℤ)) (C 4) (X ^ 1), mul_left_comm (mk fun n => (a n : ℤ)) (C 6) (X ^ 2),
      mul_left_comm (mk fun n => (a n : ℤ)) (C 4) (X ^ 3)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
    rcases Nat.lt_or_ge n 8 with h | h
    · interval_cases n <;> simp [a210377_a0, a210377_a1, a210377_a2, a210377_a3, a210377_a4, a210377_a5, a210377_a6, a210377_a7]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      have e1 : m + 8 - 1 = m + 7 := by omega
      have e2 : m + 8 - 2 = m + 6 := by omega
      have e3 : m + 8 - 3 = m + 5 := by omega
      have e4 : m + 8 - 4 = m + 4 := by omega
      simp only [e1, e2, e3, e4]
      have hr := a210377_rec m
      simp
      linarith
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have e1 : m + 8 - 1 = m + 7 := by omega
    have e2 : m + 8 - 2 = m + 6 := by omega
    have e3 : m + 8 - 3 = m + 5 := by omega
    have e4 : m + 8 - 4 = m + 4 := by omega
    rw [e1, e2, e3, e4]
    exact a210377_rec m

