import OMAStatements.S_oeis_a288933

import Mathlib

/-!
# OEIS A288933: positions of 0 in A288932 - the bounds with the non-strict upper bound, and the limit

a(n) = 3n - 1 - s2(n-1), where s2 is the binary digit sum: zeros 2j and 2j+1 of the next iterate sit at explicit
offsets from zero j of the current one. Hence 3 - a(n)/n = (1 + s2(n-1))/n, which lies in (0, 1] and tends to 0.
-/

namespace A288933Corrected
open OMA.S_oeis_a288933

theorem p85_ex_t (w : List Bool) : expand (true :: w) = true :: expand w := by
  simp [expand]

theorem p85_ex_f (w : List Bool) :
    expand (false :: w) = false :: true :: false :: true :: expand w := by
  simp [expand]

theorem p85_cnt (w : List Bool) : (expand w).count false = 2 * w.count false := by
  induction w with
  | nil => simp [expand]
  | cons b w ih =>
    cases b
    · rw [p85_ex_f]
      simp only [List.count_cons, ih]
      simp
      ring
    · rw [p85_ex_t]
      simp only [List.count_cons, ih]
      simp

theorem p85_wcnt (t : ℕ) : (word t).count false = 2 ^ t := by
  induction t with
  | zero => simp [word]
  | succ t ih =>
    show (expand (word t)).count false = _
    rw [p85_cnt, ih, pow_succ]
    ring

theorem p85_z : ∀ (w : List Bool) (j : ℕ), j < w.count false →
    zeroAt (expand w) (2 * j) = zeroAt w j + 3 * j ∧
    zeroAt (expand w) (2 * j + 1) = zeroAt w j + 3 * j + 2
  | [], j, h => by simp at h
  | true :: w, j, h => by
    have h' : j < w.count false := by simpa using h
    obtain ⟨h1, h2⟩ := p85_z w j h'
    rw [p85_ex_t]
    simp only [zeroAt]
    omega
  | false :: w, 0, _ => by
    rw [p85_ex_f]
    constructor <;> rfl
  | false :: w, j + 1, h => by
    have h' : j < w.count false := by simp at h; omega
    obtain ⟨h1, h2⟩ := p85_z w j h'
    rw [p85_ex_f, show 2 * (j + 1) = 2 * j + 1 + 1 by ring,
      show 2 * j + 1 + 1 + 1 = 2 * j + 1 + 1 + 1 from rfl]
    simp only [zeroAt]
    omega

theorem p85_s2_even (q : ℕ) : (Nat.digits 2 (2 * q)).sum = (Nat.digits 2 q).sum := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  rw [Nat.digits_def' (by norm_num) (by omega), show 2 * q % 2 = 0 by omega,
    show 2 * q / 2 = q by omega, List.sum_cons]
  omega

theorem p85_s2_odd (q : ℕ) : (Nat.digits 2 (2 * q + 1)).sum = (Nat.digits 2 q).sum + 1 := by
  rw [Nat.digits_def' (by norm_num) (by omega), show (2 * q + 1) % 2 = 1 by omega,
    show (2 * q + 1) / 2 = q by omega, List.sum_cons]
  omega

theorem p85_key : ∀ (t j : ℕ), j < 2 ^ t → zeroAt (word t) j + (Nat.digits 2 j).sum = 3 * j
  | 0, j, h => by
    have : j = 0 := by simp at h; omega
    subst this
    rfl
  | t + 1, j, h => by
    rw [pow_succ] at h
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' j
    · have hq : q < (word t).count false := by rw [p85_wcnt]; omega
      have ih := p85_key t q (by omega)
      obtain ⟨h1, _⟩ := p85_z (word t) q hq
      show zeroAt (expand (word t)) _ + _ = _
      rw [h1, p85_s2_even]
      omega
    · have hq : q < (word t).count false := by rw [p85_wcnt]; omega
      have ih := p85_key t q (by omega)
      obtain ⟨_, h2⟩ := p85_z (word t) q hq
      show zeroAt (expand (word t)) _ + _ = _
      rw [h2, p85_s2_odd]
      omega

theorem p85_pow (m : ℕ) : 2 ^ ((Nat.digits 2 m).sum) ≤ m + 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' m
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp
      rw [p85_s2_even]
      have := ih q (by omega)
      omega
    · rw [p85_s2_odd, pow_succ]
      have := ih q (by omega)
      omega

theorem p85_sq (w : ℕ) : w ^ 2 ≤ 2 * 2 ^ w := by
  induction w with
  | zero => norm_num
  | succ w ih =>
    rcases Nat.lt_or_ge w 3 with h | h
    · interval_cases w <;> norm_num
    · have h2 : (w + 1) ^ 2 ≤ 2 * w ^ 2 := by nlinarith
      calc (w + 1) ^ 2 ≤ 2 * w ^ 2 := h2
        _ ≤ 2 * (2 * 2 ^ w) := Nat.mul_le_mul_left _ ih
        _ = 2 * 2 ^ (w + 1) := by ring

theorem p85_ltpow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem p85_main_nat (n : ℕ) (hn : 1 ≤ n) :
    a n + 1 + (Nat.digits 2 (n - 1)).sum = 3 * n ∧ (Nat.digits 2 (n - 1)).sum ≤ n - 1 ∧
    (1 + (Nat.digits 2 (n - 1)).sum) ^ 2 ≤ 4 * n := by
  have hk := p85_key n (n - 1) (by have := p85_ltpow n; omega)
  have hle := Nat.digit_sum_le 2 (n - 1)
  have hp := p85_pow (n - 1)
  have hsq := p85_sq (1 + (Nat.digits 2 (n - 1)).sum)
  refine ⟨?_, hle, ?_⟩
  · unfold a
    omega
  · rw [pow_add, pow_one] at hsq
    have : 2 * (2 * 2 ^ (Nat.digits 2 (n - 1)).sum) ≤ 4 * n := by omega
    omega

theorem p85_bounds (n : ℕ) (hn : 1 ≤ n) :
    0 < 3 - (a n : ℝ) / n ∧ 3 - (a n : ℝ) / n ≤ 1 := by
  obtain ⟨h1, h2, _⟩ := p85_main_nat n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have e1 : a n + 1 ≤ 3 * n := by omega
  have e2 : 2 * n ≤ a n := by omega
  have r1 : (a n : ℝ) + 1 ≤ 3 * n := by exact_mod_cast e1
  have r2 : 2 * (n : ℝ) ≤ a n := by exact_mod_cast e2
  constructor
  · have : (a n : ℝ) / n < 3 := by
      rw [div_lt_iff₀ hnpos]; linarith
    linarith
  · have : 2 ≤ (a n : ℝ) / n := by
      rw [le_div_iff₀ hnpos]; linarith
    linarith

theorem p85_formula (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℤ) = 3 * (n : ℤ) - 1 - ((Nat.digits 2 (n - 1)).sum : ℤ) := by
  obtain ⟨h1, _, _⟩ := p85_main_nat n hn
  omega

theorem p85_lim : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds 3) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_ge (16 / (ε * ε))
  refine ⟨K + 1, fun n hn => ?_⟩
  obtain ⟨h1, _, h3⟩ := p85_main_nat n (by omega)
  set w := 1 + (Nat.digits 2 (n - 1)).sum with hw
  have h1' : a n + w = 3 * n := by omega
  have hn1 : (K : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have r1 : (a n : ℝ) + w = 3 * n := by exact_mod_cast h1'
  have r3 : (w : ℝ) ^ 2 ≤ 4 * n := by exact_mod_cast h3
  have r0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hA : 16 ≤ ε * ε * n := by
    have h4 : 16 / (ε * ε) ≤ n := by linarith
    rw [div_le_iff₀ (by positivity)] at h4
    linarith
  have r5 : (w : ℝ) < ε * n := by
    by_contra hcon
    push Not at hcon
    have h6 : 0 ≤ ε * n := by positivity
    have : (ε * n) ^ 2 ≤ (w : ℝ) ^ 2 := pow_le_pow_left₀ h6 hcon 2
    nlinarith
  rw [Real.dist_eq]
  have e : (a n : ℝ) / n - 3 = -(w : ℝ) / n := by
    field_simp
    linarith
  rw [e, abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos, abs_neg, abs_of_nonneg r0]
  exact r5

end A288933Corrected

open OMA.S_oeis_a288933 A288933Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a288933.main := by
  exact ⟨p85_lim, p85_bounds, p85_formula⟩
