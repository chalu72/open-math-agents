import OMAStatements.S_oeis_a236305

import Mathlib

/-!
# OEIS A236305: P-positions of 3-pile Nim, a(n-1) = 4^k + 3 r^2 for n = 2^k + r, 0 ≤ r < 2^k

`a (n - 1)` counts the pairs `x, y < n` with `x xor y < n` (the third pile is `x xor y`). Split
`x` and `y` at `2^k`: both below `2^k` gives `4^k` pairs; exactly one at or above `2^k` gives
`r^2` pairs, twice (for fixed `x' < r`, exactly `r` values `y < 2^k` have `x' xor y < r`); both at
or above `2^k` gives `r^2` pairs.
-/

namespace A236305Corrected
open OMA.S_oeis_a236305


lemma xor_cancel' (x y : ℕ) : x ^^^ (x ^^^ y) = y := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma xor_zero_iff (x y z : ℕ) : x ^^^ y ^^^ z = 0 ↔ z = x ^^^ y := by
  constructor
  · intro h
    have h1 := xor_cancel' (x ^^^ y) z
    rw [h, Nat.xor_zero] at h1
    exact h1.symm
  · rintro rfl
    exact Nat.xor_self _

/-- The triples with xor 0 are the pairs whose xor is in range. -/
lemma a_eq_cnt (N : ℕ) :
    ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter
      (fun t => t.1 ^^^ t.2.1 ^^^ t.2.2 = 0)).card =
    ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, if x ^^^ y < N then 1 else 0 := by
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro y _
  simp only [xor_zero_iff]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range]

/-- For `x < 2^k`, adding `2^k` is the same as xor with `2^k`. -/
lemma pow_xor (k x : ℕ) (hx : x < 2 ^ k) : 2 ^ k ^^^ x = 2 ^ k + x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases Nat.lt_trichotomy j k with h | rfl | h
  · rw [Nat.testBit_two_pow_add_gt h, decide_eq_false (by omega : ¬ k = j)]
    simp
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]
    simp
  · have h1 : x < 2 ^ j := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : 2 ^ k + x < 2 ^ j := by
      have h3 : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at h3
      omega
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2, decide_eq_false (by omega : ¬ k = j)]
    simp

lemma q_left (k x y : ℕ) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    (2 ^ k + x) ^^^ y = 2 ^ k + (x ^^^ y) := by
  rw [← pow_xor k x hx, Nat.xor_assoc, pow_xor k _ (Nat.xor_lt_two_pow hx hy)]

lemma q_right (k x y : ℕ) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    x ^^^ (2 ^ k + y) = 2 ^ k + (x ^^^ y) := by
  rw [Nat.xor_comm, q_left k y x hy hx, Nat.xor_comm]

lemma q_both (k x y : ℕ) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    (2 ^ k + x) ^^^ (2 ^ k + y) = x ^^^ y := by
  rw [← pow_xor k x hx, ← pow_xor k y hy]
  have e : (2 ^ k ^^^ x) ^^^ (2 ^ k ^^^ y) = 2 ^ k ^^^ (2 ^ k ^^^ (x ^^^ y)) := by ac_rfl
  rw [e, xor_cancel']

/-- For `x < 2^k` and `r ≤ 2^k`, exactly `r` values `y < 2^k` have `x xor y < r`. -/
lemma cnt_row (k r x : ℕ) (hr : r ≤ 2 ^ k) (hx : x < 2 ^ k) :
    ∑ y ∈ Finset.range (2 ^ k), (if x ^^^ y < r then 1 else 0) = r := by
  rw [← Finset.card_filter]
  refine (Finset.card_bij' (fun y _ => x ^^^ y) (fun t _ => x ^^^ t) ?_ ?_ ?_ ?_).trans
    (Finset.card_range r)
  · intro y hy
    rw [Finset.mem_filter] at hy
    exact Finset.mem_range.mpr hy.2
  · intro t ht
    rw [Finset.mem_range] at ht
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.xor_lt_two_pow hx (lt_of_lt_of_le ht hr), by rw [xor_cancel']; exact ht⟩
  · intro y _
    exact xor_cancel' x y
  · intro t _
    exact xor_cancel' x t

lemma cnt_formula (k r : ℕ) (hr : r < 2 ^ k) :
    ∑ x ∈ Finset.range (2 ^ k + r), ∑ y ∈ Finset.range (2 ^ k + r),
      (if x ^^^ y < 2 ^ k + r then 1 else 0) = 2 ^ k * 2 ^ k + 3 * r ^ 2 := by
  have S1 : ∑ x ∈ Finset.range (2 ^ k), ∑ y ∈ Finset.range (2 ^ k),
      (if x ^^^ y < 2 ^ k + r then 1 else 0) = 2 ^ k * 2 ^ k := by
    rw [Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy =>
      if_pos (lt_of_lt_of_le (Nat.xor_lt_two_pow (Finset.mem_range.mp hx) (Finset.mem_range.mp hy))
        (Nat.le_add_right _ _))))]
    simp
  have S2 : ∑ x ∈ Finset.range (2 ^ k), ∑ y ∈ Finset.range r,
      (if x ^^^ (2 ^ k + y) < 2 ^ k + r then 1 else 0) = r * r := by
    rw [Finset.sum_comm]
    have h : ∀ y ∈ Finset.range r, ∑ x ∈ Finset.range (2 ^ k),
        (if x ^^^ (2 ^ k + y) < 2 ^ k + r then 1 else 0) = r := by
      intro y hy
      have hy' : y < 2 ^ k := lt_trans (Finset.mem_range.mp hy) hr
      refine Eq.trans ?_ (cnt_row k r y hr.le hy')
      apply Finset.sum_congr rfl
      intro x hx
      rw [q_right k x y (Finset.mem_range.mp hx) hy', Nat.xor_comm y x]
      simp only [Nat.add_lt_add_iff_left]
    rw [Finset.sum_congr rfl h]
    simp
  have S3 : ∑ x ∈ Finset.range r, ∑ y ∈ Finset.range (2 ^ k),
      (if (2 ^ k + x) ^^^ y < 2 ^ k + r then 1 else 0) = r * r := by
    have h : ∀ x ∈ Finset.range r, ∑ y ∈ Finset.range (2 ^ k),
        (if (2 ^ k + x) ^^^ y < 2 ^ k + r then 1 else 0) = r := by
      intro x hx
      have hx' : x < 2 ^ k := lt_trans (Finset.mem_range.mp hx) hr
      refine Eq.trans ?_ (cnt_row k r x hr.le hx')
      apply Finset.sum_congr rfl
      intro y hy
      rw [q_left k x y hx' (Finset.mem_range.mp hy)]
      simp only [Nat.add_lt_add_iff_left]
    rw [Finset.sum_congr rfl h]
    simp
  have S4 : ∑ x ∈ Finset.range r, ∑ y ∈ Finset.range r,
      (if (2 ^ k + x) ^^^ (2 ^ k + y) < 2 ^ k + r then 1 else 0) = r * r := by
    have h : ∀ x ∈ Finset.range r, ∀ y ∈ Finset.range r,
        (if (2 ^ k + x) ^^^ (2 ^ k + y) < 2 ^ k + r then 1 else 0) = 1 := by
      intro x hx y hy
      have hx' : x < 2 ^ k := lt_trans (Finset.mem_range.mp hx) hr
      have hy' : y < 2 ^ k := lt_trans (Finset.mem_range.mp hy) hr
      rw [q_both k x y hx' hy']
      exact if_pos (lt_of_lt_of_le (Nat.xor_lt_two_pow hx' hy') (Nat.le_add_right _ _))
    rw [Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => h x hx y hy))]
    simp
  simp only [Finset.sum_range_add, Finset.sum_add_distrib]
  rw [S1, S2, S3, S4]
  ring

end A236305Corrected

open OMA.S_oeis_a236305 A236305Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a236305.main := by
  intro n hn
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.log 2 n := ⟨_, rfl⟩
  rw [← hk]
  have h1 : 2 ^ k ≤ n := by rw [hk]; exact Nat.pow_log_le_self 2 (by omega)
  have h2 : n < 2 ^ (k + 1) := by rw [hk]; exact Nat.lt_pow_succ_log_self (by norm_num) n
  obtain ⟨r, hr⟩ : ∃ r, n = 2 ^ k + r := ⟨n - 2 ^ k, by omega⟩
  have hrlt : r < 2 ^ k := by
    rw [pow_succ] at h2
    omega
  have hmod : n % 2 ^ k = r := by
    rw [hr, Nat.add_mod_left, Nat.mod_eq_of_lt hrlt]
  have e4 : (4 : ℕ) ^ k = 2 ^ k * 2 ^ k := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  have e1 : n - 1 + 1 = n := by omega
  rw [hmod, e4]
  unfold a
  rw [e1, a_eq_cnt, hr, cnt_formula k r hrlt]

