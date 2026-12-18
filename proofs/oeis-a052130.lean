import OMAStatements.S_oeis_a052130

import Mathlib

/-!
# OEIS A052130: N(., n) is constant from m on exactly when m >= floor(n log 3 / log 1.5)

N(m+1, n) - N(m, n) counts the odd u <= 2^(m+1) with Omega(u) = m+1-n; such u exist iff 3^(m+1-n) <= 2^(m+1).
-/

namespace OeisA052130Corrected
open OMA.S_oeis_a052130

theorem a052130_odd_ge (u : ℕ) (hu : u ≠ 0) (hodd : u % 2 = 1) :
    3 ^ ArithmeticFunction.cardFactors u ≤ u := by
  rw [ArithmeticFunction.cardFactors_apply]
  conv_rhs => rw [← Nat.prod_primeFactorsList hu]
  apply List.pow_card_le_prod
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactorsList hp
  have hdvd := Nat.dvd_of_mem_primeFactorsList hp
  have h2 := hpp.two_le
  rcases Nat.lt_or_ge p 3 with h | h
  · have hp2 : p = 2 := by omega
    subst hp2
    omega
  · exact h

theorem a052130_two_mul (j : ℕ) (hj : j ≠ 0) :
    ArithmeticFunction.cardFactors (2 * j) = ArithmeticFunction.cardFactors j + 1 := by
  rw [ArithmeticFunction.cardFactors_mul two_ne_zero hj,
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_two]
  omega

theorem a052130_even (M b : ℕ) :
    (((Finset.Icc 1 (2 * M)).filter fun k => ArithmeticFunction.cardFactors k = b + 1).filter
      fun k => ¬ k % 2 = 1).card =
    ((Finset.Icc 1 M).filter fun k => ArithmeticFunction.cardFactors k = b).card := by
  have hinj : Function.Injective (fun j : ℕ => 2 * j) := by
    intro a c h
    simp only at h
    omega
  rw [← Finset.card_image_of_injective
    ((Finset.Icc 1 M).filter fun k => ArithmeticFunction.cardFactors k = b) hinj]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, hΩ⟩, hodd⟩
    refine ⟨k / 2, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
    have hk : k = 2 * (k / 2) := by omega
    rw [hk, a052130_two_mul (k / 2) (by omega)] at hΩ
    omega
  · rintro ⟨j, ⟨⟨h1, h2⟩, hΩ⟩, rfl⟩
    refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
    rw [a052130_two_mul j (by omega), hΩ]

theorem a052130_odd_zero (M c : ℕ) :
    (((Finset.Icc 1 M).filter fun k => ArithmeticFunction.cardFactors k = c).filter
      fun k => k % 2 = 1).card = 0 ↔ M < 3 ^ c := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    by_contra hlt
    rw [Nat.not_lt] at hlt
    apply h (3 ^ c)
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨⟨Nat.one_le_pow _ _ (by norm_num), hlt⟩,
      ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_three⟩, ?_⟩
    rw [Nat.pow_mod]
    norm_num
  · intro h u hu
    simp only [Finset.mem_filter, Finset.mem_Icc] at hu
    obtain ⟨⟨⟨h1, h2⟩, hΩ⟩, hodd⟩ := hu
    have hge := a052130_odd_ge u (by omega) hodd
    rw [hΩ] at hge
    omega

theorem a052130_step {m n : ℕ} (h : n ≤ m) :
    N (m + 1) n = N m n ↔ 2 ^ (m + 1) < 3 ^ (m + 1 - n) := by
  unfold N
  rw [show m + 1 - n = (m - n) + 1 by omega, pow_succ' 2 m]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.Icc 1 (2 * 2 ^ m)).filter
      fun k => ArithmeticFunction.cardFactors k = m - n + 1) (fun k => k % 2 = 1)
  have heven := a052130_even (2 ^ m) (m - n)
  have hodd := a052130_odd_zero (2 * 2 ^ m) (m - n + 1)
  constructor
  · intro hc
    apply hodd.mp
    omega
  · intro hc
    have := hodd.mpr hc
    omega

theorem a052130_mono {m n : ℕ} (h : n ≤ m) (hp : 2 ^ (m + 1) < 3 ^ (m + 1 - n)) :
    2 ^ (m + 1 + 1) < 3 ^ (m + 1 + 1 - n) := by
  rw [show m + 1 + 1 - n = (m + 1 - n) + 1 by omega, pow_succ 2 (m + 1), pow_succ 3 (m + 1 - n)]
  omega

theorem a052130_int {n m : ℕ} (hnm : n ≤ m) :
    (∀ m' : ℕ, m ≤ m' → N m' n = N m n) ↔ 2 ^ (m + 1) < 3 ^ (m + 1 - n) := by
  constructor
  · intro h
    exact (a052130_step hnm).mp (h (m + 1) (by omega))
  · intro hp
    have hmono : ∀ k : ℕ, 2 ^ (m + k + 1) < 3 ^ (m + k + 1 - n) := by
      intro k
      induction k with
      | zero => simpa using hp
      | succ k ih =>
        have := a052130_mono (m := m + k) (n := n) (by omega) ih
        rw [show m + (k + 1) = m + k + 1 by omega]
        exact this
    have hconst : ∀ k : ℕ, N (m + k) n = N m n := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [show m + (k + 1) = m + k + 1 by omega,
          (a052130_step (m := m + k) (n := n) (by omega)).mpr (hmono k)]
        exact ih
    intro m' hm'
    obtain ⟨k, rfl⟩ : ∃ k, m' = m + k := ⟨m' - m, by omega⟩
    exact hconst k

theorem a052130_real {n m : ℕ} (hnm : n ≤ m) :
    ⌊(n : ℝ) * Real.log 3 / Real.log (3 / 2)⌋₊ ≤ m ↔ 2 ^ (m + 1) < 3 ^ (m + 1 - n) := by
  have hl : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hx : 0 ≤ (n : ℝ) * Real.log 3 / Real.log (3 / 2) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) hl.le
  rw [← Nat.lt_add_one_iff, Nat.floor_lt hx, div_lt_iff₀ hl,
    Real.log_div (by norm_num) (by norm_num)]
  have hcast : ((2 ^ (m + 1) : ℕ) : ℝ) < ((3 ^ (m + 1 - n) : ℕ) : ℝ) ↔
      2 ^ (m + 1) < 3 ^ (m + 1 - n) := Nat.cast_lt
  have hlog : ((2 ^ (m + 1) : ℕ) : ℝ) < ((3 ^ (m + 1 - n) : ℕ) : ℝ) ↔
      ((m + 1 : ℕ) : ℝ) * Real.log 2 < ((m + 1 - n : ℕ) : ℝ) * Real.log 3 := by
    rw [← Real.log_pow, ← Real.log_pow, Real.log_lt_log_iff (by positivity) (by positivity)]
    push_cast
    exact Iff.rfl
  rw [← hcast, hlog]
  have hc : ((m + 1 - n : ℕ) : ℝ) = (m : ℝ) + 1 - n := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hc]
  push_cast
  constructor
  · intro h
    linarith
  · intro h
    linarith

end OeisA052130Corrected

open OMA.S_oeis_a052130 OeisA052130Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a052130.main := by
  intro n m _ hnm
  rw [a052130_int hnm, a052130_real hnm]
