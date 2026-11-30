import OMAStatements.S_oeis_a267881

import Mathlib

/-!
# OEIS A267881 (Rule 233): Barker's recurrence for n > 5 and generating function

Row 1 of Rule 233 is ON except at the cells -1, 0, 1; row 2 except at -1, 1; row 3 except at 0;
from row 4 on all cells are ON. So `a(n) = 2n + 1` for `n ≥ 4`, with `a(0..3) = 1, 0, 3, 6`; the
recurrence for `n > 5` and the g.f. follow.
-/

namespace A267881Corrected
open OMA.S_oeis_a267881 PowerSeries


/-- Row 1: all cells ON except -1, 0, 1. -/
def s1 (x : ℤ) : Bool := decide (x ≠ -1 ∧ x ≠ 0 ∧ x ≠ 1)
/-- Row 2: all cells ON except -1 and 1. -/
def s2 (x : ℤ) : Bool := decide (x ≠ -1 ∧ x ≠ 1)
/-- Row 3: all cells ON except 0. -/
def s3 (x : ℤ) : Bool := decide (x ≠ 0)

lemma row_succ (n : ℕ) (x : ℤ) :
    row (n + 1) x = rule (row n (x - 1)) (row n x) (row n (x + 1)) := rfl

lemma row1 : row 1 = s1 := by
  funext x
  rw [row_succ]
  show rule (decide (x - 1 = 0)) (decide (x = 0)) (decide (x + 1 = 0)) = s1 x
  rcases (by omega : x = 1 ∨ x = 0 ∨ x = -1 ∨ (x ≠ 1 ∧ x ≠ 0 ∧ x ≠ -1)) with
    rfl | rfl | rfl | ⟨h1, h0, hm⟩
  · decide
  · decide
  · decide
  · rw [decide_eq_false (by omega : ¬ x - 1 = 0), decide_eq_false h0,
      decide_eq_false (by omega : ¬ x + 1 = 0), show s1 x = true from decide_eq_true ⟨hm, h0, h1⟩]
    decide

lemma row2 : row 2 = s2 := by
  funext x
  rw [row_succ, row1]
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

lemma row3 : row 3 = s3 := by
  funext x
  rw [row_succ, row2]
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

lemma row4 : row 4 = fun _ => true := by
  funext x
  rw [row_succ, row3]
  rcases (by omega : x = 1 ∨ x = 0 ∨ x = -1 ∨ (x ≠ 1 ∧ x ≠ 0 ∧ x ≠ -1)) with
    rfl | rfl | rfl | ⟨h1, h0, hm⟩
  · decide
  · decide
  · decide
  · rw [show s3 (x - 1) = true from decide_eq_true (by omega),
      show s3 x = true from decide_eq_true h0,
      show s3 (x + 1) = true from decide_eq_true (by omega)]
    decide

/-- From row 4 on, all cells are ON. -/
lemma row_all (n : ℕ) : row (n + 4) = fun _ => true := by
  induction n with
  | zero => exact row4
  | succ n ih =>
    funext x
    rw [show n + 1 + 4 = (n + 4) + 1 by omega, row_succ, ih]
    show rule true true true = true
    decide

lemma a_big (n : ℕ) : a (n + 4) = 2 * (n + 4) + 1 := by
  unfold a
  rw [row_all]
  simp

lemma a0 : a 0 = 1 := by decide
lemma a1 : a 1 = 0 := by
  unfold a
  rw [row1]
  decide
lemma a2 : a 2 = 3 := by
  unfold a
  rw [row2]
  decide
lemma a3 : a 3 = 6 := by
  unfold a
  rw [row3]
  decide

end A267881Corrected

open OMA.S_oeis_a267881 A267881Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267881.main := by
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    have e1 : k + 6 - 1 = (k + 1) + 4 := by omega
    have e2 : k + 6 - 2 = k + 4 := by omega
    have e0 : k + 6 = (k + 2) + 4 := by omega
    rw [e1, e2, e0, a_big, a_big, a_big]
    push_cast
    ring
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) ^ 2 : ℤ⟦X⟧) = 1 - C 2 * X ^ 1 + X ^ 2 := by
      rw [← hC 2]
      ring
    have h2 : (1 - 2 * X + 4 * X ^ 2 - X ^ 5 : ℤ⟦X⟧) = 1 - C 2 * X ^ 1 + C 4 * X ^ 2 - X ^ 5 := by
      rw [← hC 2, ← hC 4]
      ring
    rw [h1, h2, mul_add, mul_sub, mul_one, ← mul_assoc,
      mul_comm (PowerSeries.mk fun n => (a n : ℤ)) (C 2), mul_assoc]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_X_pow, coeff_mk,
      coeff_one]
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3, a_big 0, a_big 1]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
      have e1 : k + 6 - 1 = (k + 1) + 4 := by omega
      have e2 : k + 6 - 2 = k + 4 := by omega
      have e0 : k + 6 = (k + 2) + 4 := by omega
      simp only [e1, e2]
      rw [e0, a_big, a_big, a_big]
      have : ¬ (k + 2 + 4 = 0) := by omega
      simp
      ring

