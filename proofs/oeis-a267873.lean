import OMAStatements.S_oeis_a267873

import Mathlib

/-!
# OEIS A267873 (Rule 235): Barker's recurrence for n > 4 and generating function

Row 1 of Rule 235 is ON except at the cells 0 and 1, row 2 is ON except at 0, and from row 3 on
all cells are ON. So `a(n) = 2n + 1` for `n ≥ 3`, with `a(0..2) = 1, 1, 4`; the recurrence for
`n > 4` and the g.f. follow.
-/

namespace A267873Corrected
open OMA.S_oeis_a267873 PowerSeries


/-- Row 1: all cells ON except 0 and 1. -/
def r1 (x : ℤ) : Bool := decide (x ≠ 0 ∧ x ≠ 1)
/-- Row 2: all cells ON except 0. -/
def r2 (x : ℤ) : Bool := decide (x ≠ 0)

lemma row1 : state 235 1 = r1 := by
  funext x
  show step 235 (fun y => decide (y = 0)) x = r1 x
  rcases (by omega : x = 1 ∨ x = 0 ∨ x = -1 ∨ (x ≠ 1 ∧ x ≠ 0 ∧ x ≠ -1)) with
    rfl | rfl | rfl | ⟨h1, h0, hm⟩
  · decide
  · decide
  · decide
  · have e1 : decide (x - 1 = 0) = false := decide_eq_false (by omega)
    have e2 : decide (x = 0) = false := decide_eq_false h0
    have e3 : decide (x + 1 = 0) = false := decide_eq_false (by omega)
    have e4 : r1 x = true := decide_eq_true ⟨h0, h1⟩
    show Nat.testBit 235 (4 * (decide (x - 1 = 0)).toNat + 2 * (decide (x = 0)).toNat +
      (decide (x + 1 = 0)).toNat) = r1 x
    rw [e1, e2, e3, e4]
    decide

lemma row2 : state 235 2 = r2 := by
  funext x
  show step 235 (state 235 1) x = r2 x
  rw [row1]
  rcases (by omega : x = 2 ∨ x = 1 ∨ x = 0 ∨ x = -1 ∨ (x ≠ 2 ∧ x ≠ 1 ∧ x ≠ 0 ∧ x ≠ -1)) with
    rfl | rfl | rfl | rfl | ⟨h2, h1, h0, hm⟩
  · decide
  · decide
  · decide
  · decide
  · have e1 : r1 (x - 1) = true := decide_eq_true ⟨by omega, by omega⟩
    have e2 : r1 x = true := decide_eq_true ⟨h0, h1⟩
    have e3 : r1 (x + 1) = true := decide_eq_true ⟨by omega, by omega⟩
    have e4 : r2 x = true := decide_eq_true h0
    show Nat.testBit 235 (4 * (r1 (x - 1)).toNat + 2 * (r1 x).toNat + (r1 (x + 1)).toNat) = r2 x
    rw [e1, e2, e3, e4]
    decide

lemma row3 : state 235 3 = fun _ => true := by
  funext x
  show step 235 (state 235 2) x = true
  rw [row2]
  rcases (by omega : x = 1 ∨ x = 0 ∨ x = -1 ∨ (x ≠ 1 ∧ x ≠ 0 ∧ x ≠ -1)) with
    rfl | rfl | rfl | ⟨h1, h0, hm⟩
  · decide
  · decide
  · decide
  · have e1 : r2 (x - 1) = true := decide_eq_true (by omega)
    have e2 : r2 x = true := decide_eq_true h0
    have e3 : r2 (x + 1) = true := decide_eq_true (by omega)
    show Nat.testBit 235 (4 * (r2 (x - 1)).toNat + 2 * (r2 x).toNat + (r2 (x + 1)).toNat) = true
    rw [e1, e2, e3]
    decide

/-- From row 3 on, all cells are ON. -/
lemma row_all (n : ℕ) : state 235 (n + 3) = fun _ => true := by
  induction n with
  | zero => exact row3
  | succ n ih =>
    funext x
    show step 235 (state 235 (n + 3)) x = true
    rw [ih]
    show Nat.testBit 235 (4 * (true).toNat + 2 * (true).toNat + (true).toNat) = true
    decide

lemma a_big (n : ℕ) : a (n + 3) = 2 * (n + 3) + 1 := by
  unfold a onCount
  rw [row_all]
  simp

lemma a0 : a 0 = 1 := by decide
lemma a1 : a 1 = 1 := by
  unfold a
  rw [row1]
  decide
lemma a2 : a 2 = 4 := by
  unfold a
  rw [row2]
  decide

end A267873Corrected

open OMA.S_oeis_a267873 A267873Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267873.main := by
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    have e1 : k + 5 - 1 = (k + 1) + 3 := by omega
    have e2 : k + 5 - 2 = k + 3 := by omega
    have e0 : k + 5 = (k + 2) + 3 := by omega
    rw [e1, e2, e0, a_big, a_big, a_big]
    push_cast
    ring
  · have hD : PowerSeries.constantCoeff ((1 - X) ^ 2 : ℚ⟦X⟧) ≠ 0 := by simp
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hD]
    have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) ^ 2 : ℚ⟦X⟧) = 1 - C 2 * X ^ 1 + X ^ 2 := by
      rw [← hC 2]
      ring
    have h2 : (1 - X + 3 * X ^ 2 - X ^ 4 : ℚ⟦X⟧) = 1 - X ^ 1 + C 3 * X ^ 2 - X ^ 4 := by
      rw [← hC 3]
      ring
    rw [h1, h2, mul_add, mul_sub, mul_one, ← mul_assoc, mul_comm A (C 2), mul_assoc]
    ext n
    unfold A
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_X_pow, coeff_mk,
      coeff_one]
    rcases Nat.lt_or_ge n 5 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a_big 0, a_big 1] <;> norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
      have e1 : k + 5 - 1 = (k + 1) + 3 := by omega
      have e2 : k + 5 - 2 = k + 3 := by omega
      have e0 : k + 5 = (k + 2) + 3 := by omega
      simp only [e1, e2]
      rw [e0, a_big, a_big, a_big]
      have : ¬ (k + 2 + 3 = 0) := by omega
      simp
      ring

