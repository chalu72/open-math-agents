import OMAStatements.S_oeis_a267588

import Mathlib

/-!
# OEIS A267588 (Rule 169, middle column in base 10): recurrence for n > 5 and g.f.

For Rule 169 a block of ON cells extending to the right never shrinks (the patterns 111 and 011
both give ON). From row 1 on all cells at positions ≥ 2 are ON, and from row 5 on all cells at
positions ≥ 0, so the middle column is 1, 0, 1, 0, 0, 1, 1, 1, ... Hence `a (n + 1) = 10 * a n + 1`
for n ≥ 4, which gives the recurrence for n > 5 and, with a(0..5), the g.f.
-/

namespace A267588Corrected
open OMA.S_oeis_a267588 PowerSeries


lemma row_succ (n : ℕ) (x : ℤ) :
    row (n + 1) x = rule (row n (x - 1)) (row n x) (row n (x + 1)) := rfl

/-- From row 1 on, all cells at positions `≥ 2` are ON. -/
lemma right_on : ∀ t : ℕ, ∀ x : ℤ, 2 ≤ x → row (t + 1) x = true := by
  intro t
  induction t with
  | zero =>
    intro x hx
    rw [row_succ]
    show rule (decide (x - 1 = 0)) (decide (x = 0)) (decide (x + 1 = 0)) = true
    rw [decide_eq_false (by omega : ¬ x - 1 = 0), decide_eq_false (by omega : ¬ x = 0),
      decide_eq_false (by omega : ¬ x + 1 = 0)]
    decide
  | succ t ih =>
    intro x hx
    rw [row_succ, ih x hx, ih (x + 1) (by omega)]
    cases row (t + 1) (x - 1) <;> decide

/-- From row 5 on, all cells at positions `≥ 0` are ON. -/
lemma mid_on : ∀ t : ℕ, ∀ x : ℤ, 0 ≤ x → row (t + 5) x = true := by
  intro t
  induction t with
  | zero =>
    intro x hx
    rcases (by omega : x = 0 ∨ x = 1 ∨ 2 ≤ x) with rfl | rfl | h
    · decide
    · decide
    · exact right_on 4 x h
  | succ t ih =>
    intro x hx
    have e : t + 1 + 5 = (t + 5) + 1 := by omega
    rw [e, row_succ, ih x hx, ih (x + 1) (by omega)]
    cases row (t + 5) (x - 1) <;> decide

lemma a_succ (n : ℕ) : a (n + 1) = 10 * a n + (if row (n + 1) 0 then 1 else 0) := by
  unfold a
  rw [Finset.sum_range_succ, Finset.mul_sum, Nat.sub_self, pow_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have h := Finset.mem_range.mp ht
  have e : n + 1 - t = (n - t) + 1 := by omega
  rw [e, pow_succ]
  split_ifs <;> ring

lemma a_big (n : ℕ) : a (n + 5) = 10 * a (n + 4) + 1 := by
  have e : n + 5 = (n + 4) + 1 := by omega
  rw [e, a_succ, ← e, mid_on n 0 le_rfl, if_pos rfl]

lemma a0 : a 0 = 1 := by decide
lemma a1 : a 1 = 10 := by decide
lemma a2 : a 2 = 101 := by decide
lemma a3 : a 3 = 1010 := by decide
lemma a4 : a 4 = 10100 := by decide
lemma a5 : a 5 = 101001 := by
  have h := a_big 0
  rw [a4] at h
  exact h

lemma rec_big (k : ℕ) : (a (k + 6) : ℤ) = 11 * a (k + 5) - 10 * a (k + 4) := by
  have h1 := a_big (k + 1)
  have h0 := a_big k
  have e1 : k + 1 + 5 = k + 6 := by omega
  have e2 : k + 1 + 4 = k + 5 := by omega
  rw [e1, e2] at h1
  zify at h0 h1
  linear_combination h1 - h0

end A267588Corrected

open OMA.S_oeis_a267588 A267588Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267588.main := by
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    have e1 : k + 6 - 1 = k + 5 := by omega
    have e2 : k + 6 - 2 = k + 4 := by omega
    rw [e1, e2]
    exact rec_big k
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) * (1 - 10 * X) : ℤ⟦X⟧) = 1 - C 11 * X ^ 1 + C 10 * X ^ 2 := by
      rw [← hC 11, ← hC 10]
      ring
    have h2 : (1 - X + X ^ 2 - X ^ 3 + X ^ 5 : ℤ⟦X⟧) = 1 - X ^ 1 + X ^ 2 - X ^ 3 + X ^ 5 := by
      ring
    rw [h1, h2, mul_add, mul_sub, mul_one,
      mul_left_comm (PowerSeries.mk fun n => (a n : ℤ)) (C 11) (X ^ 1),
      mul_left_comm (PowerSeries.mk fun n => (a n : ℤ)) (C 10) (X ^ 2)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_mk, coeff_one]
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
      have e1 : k + 6 - 1 = k + 5 := by omega
      have e2 : k + 6 - 2 = k + 4 := by omega
      simp only [e1, e2]
      rw [rec_big k]
      simp

