import OMAStatements.S_oeis_a267877

import Mathlib

/-!
# OEIS A267877 (Rule 233, decimal representation of the rows): recurrence for n > 5 and g.f.

Stage 1 of Rule 233 is ON except at the cells -1, 0, 1, stage 2 except at -1 and 1, stage 3 except
at 0, and from stage 4 on all cells are ON. So a(0..3) = 1, 0, 21, 119 and `a(n) = 2^(2n+1) - 1`
for n ≥ 4; the recurrence for n > 5 and the g.f. follow by comparing coefficients.
-/

namespace A267877Corrected
open OMA.S_oeis_a267877 PowerSeries


/-- Row 1: all cells ON except -1, 0, 1. -/
def s1 (x : ℤ) : Bool := decide (x ≠ -1 ∧ x ≠ 0 ∧ x ≠ 1)
/-- Row 2: all cells ON except -1 and 1. -/
def s2 (x : ℤ) : Bool := decide (x ≠ -1 ∧ x ≠ 1)
/-- Row 3: all cells ON except 0. -/
def s3 (x : ℤ) : Bool := decide (x ≠ 0)

lemma state_succ (n : ℕ) (x : ℤ) :
    state (n + 1) x = eca 233 (state n (x - 1)) (state n x) (state n (x + 1)) := rfl

lemma state1 : state 1 = s1 := by
  funext x
  rw [state_succ]
  show eca 233 (decide (x - 1 = 0)) (decide (x = 0)) (decide (x + 1 = 0)) = s1 x
  rcases (by omega : x = 1 ∨ x = 0 ∨ x = -1 ∨ (x ≠ 1 ∧ x ≠ 0 ∧ x ≠ -1)) with
    rfl | rfl | rfl | ⟨h1, h0, hm⟩
  · decide
  · decide
  · decide
  · rw [decide_eq_false (by omega : ¬ x - 1 = 0), decide_eq_false h0,
      decide_eq_false (by omega : ¬ x + 1 = 0), show s1 x = true from decide_eq_true ⟨hm, h0, h1⟩]
    decide

lemma state2 : state 2 = s2 := by
  funext x
  rw [state_succ, state1]
  rcases (by omega : x = 2 ∨ x = 1 ∨ x = 0 ∨ x = -1 ∨ x = -2 ∨
      (x ≠ 2 ∧ x ≠ 1 ∧ x ≠ 0 ∧ x ≠ -1 ∧ x ≠ -2)) with
    rfl | rfl | rfl | rfl | rfl | ⟨h2, h1, h0, hm, hm2⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · rw [show s1 (x - 1) = true from decide_eq_true ⟨by omega, by omega, by omega⟩,
      show s1 x = true from decide_eq_true ⟨hm, h0, h1⟩,
      show s1 (x + 1) = true from decide_eq_true ⟨by omega, by omega, by omega⟩,
      show s2 x = true from decide_eq_true ⟨hm, h1⟩]
    decide

lemma state3 : state 3 = s3 := by
  funext x
  rw [state_succ, state2]
  rcases (by omega : x = 2 ∨ x = 1 ∨ x = 0 ∨ x = -1 ∨ x = -2 ∨
      (x ≠ 2 ∧ x ≠ 1 ∧ x ≠ 0 ∧ x ≠ -1 ∧ x ≠ -2)) with
    rfl | rfl | rfl | rfl | rfl | ⟨h2, h1, h0, hm, hm2⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · rw [show s2 (x - 1) = true from decide_eq_true ⟨by omega, by omega⟩,
      show s2 x = true from decide_eq_true ⟨hm, h1⟩,
      show s2 (x + 1) = true from decide_eq_true ⟨by omega, by omega⟩,
      show s3 x = true from decide_eq_true h0]
    decide

lemma state4 : state 4 = fun _ => true := by
  funext x
  rw [state_succ, state3]
  rcases (by omega : x = 1 ∨ x = 0 ∨ x = -1 ∨ (x ≠ 1 ∧ x ≠ 0 ∧ x ≠ -1)) with
    rfl | rfl | rfl | ⟨h1, h0, hm⟩
  · decide
  · decide
  · decide
  · rw [show s3 (x - 1) = true from decide_eq_true (by omega),
      show s3 x = true from decide_eq_true h0,
      show s3 (x + 1) = true from decide_eq_true (by omega)]
    decide

/-- From state 4 on, all cells are ON. -/
lemma state_all (n : ℕ) : state (n + 4) = fun _ => true := by
  induction n with
  | zero => exact state4
  | succ n ih =>
    funext x
    rw [show n + 1 + 4 = (n + 4) + 1 by omega, state_succ, ih]
    show eca 233 true true true = true
    decide

lemma geo (N : ℕ) : ∑ k ∈ Finset.range N, 2 ^ k + 1 = 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma geo_rev (N : ℕ) : ∑ k ∈ Finset.range (N + 1), 2 ^ (N - k) + 1 = 2 ^ (N + 1) := by
  rw [← geo (N + 1), ← Finset.sum_range_reflect (fun k => 2 ^ k) (N + 1)]
  congr 1

/-- From stage 4 on all cells are ON, so the stage reads `2^(2n+1) - 1`. -/
lemma a_big (n : ℕ) : a (n + 4) + 1 = 2 ^ (2 * (n + 4) + 1) := by
  unfold a
  rw [state_all]
  simp only [if_true]
  exact geo_rev (2 * (n + 4))

lemma a0 : a 0 = 1 := by decide
lemma a1 : a 1 = 0 := by
  unfold a
  rw [state1]
  decide
lemma a2 : a 2 = 21 := by
  unfold a
  rw [state2]
  decide
lemma a3 : a 3 = 119 := by
  unfold a
  rw [state3]
  decide
lemma a4 : a 4 = 511 := by
  have := a_big 0
  norm_num at this
  omega
lemma a5 : a 5 = 2047 := by
  have := a_big 1
  norm_num at this
  omega

/-- The linear relation between three consecutive all-ON stages. -/
lemma rec_big (k : ℕ) : (a (k + 6) : ℤ) = 5 * a (k + 5) - 4 * a (k + 4) := by
  have h0 := a_big k
  have h1 := a_big (k + 1)
  have h2 := a_big (k + 2)
  have e1 : 2 * (k + 1 + 4) + 1 = (2 * (k + 4) + 1) + 2 := by ring
  have e2 : 2 * (k + 2 + 4) + 1 = (2 * (k + 4) + 1) + 4 := by ring
  rw [e1, pow_add] at h1
  rw [e2, pow_add] at h2
  have g1 : k + 1 + 4 = k + 5 := by omega
  have g2 : k + 2 + 4 = k + 6 := by omega
  rw [g1] at h1
  rw [g2] at h2
  zify at h0 h1 h2
  linear_combination h2 - 5 * h1 + 4 * h0

end A267877Corrected

open OMA.S_oeis_a267877 A267877Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267877.main := by
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    have e1 : k + 6 - 1 = k + 5 := by omega
    have e2 : k + 6 - 2 = k + 4 := by omega
    rw [e1, e2]
    exact rec_big k
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) * (1 - 4 * X) : ℤ⟦X⟧) = 1 - C 5 * X ^ 1 + C 4 * X ^ 2 := by
      rw [← hC 5, ← hC 4]
      ring
    have h2 : (1 - 5 * X + 25 * X ^ 2 + 14 * X ^ 3 - 32 * X ^ 5 : ℤ⟦X⟧) =
        1 - C 5 * X ^ 1 + C 25 * X ^ 2 + C 14 * X ^ 3 - C 32 * X ^ 5 := by
      rw [← hC 5, ← hC 25, ← hC 14, ← hC 32]
      ring
    rw [h1, h2, mul_add, mul_sub, mul_one,
      mul_left_comm (mk fun n => (a n : ℤ)) (C 5) (X ^ 1),
      mul_left_comm (mk fun n => (a n : ℤ)) (C 4) (X ^ 2)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk, coeff_one]
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
      have e1 : k + 6 - 1 = k + 5 := by omega
      have e2 : k + 6 - 2 = k + 4 := by omega
      simp only [e1, e2]
      rw [rec_big k]
      simp

