import OMAStatements.S_oeis_a267882

import Mathlib

/-!
# OEIS A267882 (Rule 233, total number of ON cells): recurrence for n > 5, g.f. and e.g.f.

Row 1 of Rule 233 is ON except at the cells -1, 0, 1, row 2 except at -1 and 1, row 3 except at 0,
and from row 4 on all cells are ON. So row t has 1, 0, 3, 6 ON cells for t = 0..3 and 2t + 1 for
t ≥ 4, and `a(n) = n^2 + 2n - 5` for n ≥ 3, with a(0..2) = 1, 1, 4. The three conjuncts follow by
comparing coefficients.
-/

namespace A267882Corrected
open OMA.S_oeis_a267882 PowerSeries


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

lemma on_big (n : ℕ) : on (n + 4) = 2 * (n + 4) + 1 := by
  unfold on
  rw [row_all]
  simp

lemma on0 : on 0 = 1 := by decide
lemma on1 : on 1 = 0 := by
  unfold on
  rw [row1]
  decide
lemma on2 : on 2 = 3 := by
  unfold on
  rw [row2]
  decide
lemma on3 : on 3 = 6 := by
  unfold on
  rw [row3]
  decide

lemma a_succ (n : ℕ) : a (n + 1) = a n + on (n + 1) := by
  unfold a
  rw [Finset.sum_range_succ]

lemma a0 : a 0 = 1 := by
  unfold a
  rw [Finset.sum_range_one, on0]
lemma a1 : a 1 = 1 := by rw [a_succ, a0, on1]
lemma a2 : a 2 = 4 := by rw [a_succ, a1, on2]
lemma a3 : a 3 = 10 := by rw [a_succ, a2, on3]

/-- `a(m) = m^2 + 2m - 5` for `m ≥ 3`, written with `m = n + 3`. -/
lemma a_closed (n : ℕ) : a (n + 3) = n ^ 2 + 8 * n + 10 := by
  induction n with
  | zero => exact a3
  | succ n ih =>
    have e : n + 1 + 3 = (n + 3) + 1 := by omega
    have e' : n + 3 + 1 = n + 4 := by omega
    rw [e, a_succ, ih, e', on_big]
    ring

lemma a4 : a 4 = 19 := a_closed 1
lemma a5 : a 5 = 30 := a_closed 2

end A267882Corrected

open OMA.S_oeis_a267882 A267882Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267882.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    have e1 : k + 6 - 1 = (k + 2) + 3 := by omega
    have e2 : k + 6 - 2 = (k + 1) + 3 := by omega
    have e3 : k + 6 - 3 = k + 3 := by omega
    have e0 : k + 6 = (k + 3) + 3 := by omega
    rw [e1, e2, e3, e0, a_closed, a_closed, a_closed, a_closed]
    push_cast
    ring
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) ^ 3 : ℤ⟦X⟧) = 1 - C 3 * X ^ 1 + C 3 * X ^ 2 - X ^ 3 := by
      rw [← hC 3]
      ring
    have h2 : (1 - 2 * X + 4 * X ^ 2 - X ^ 5 : ℤ⟦X⟧) = 1 - C 2 * X ^ 1 + C 4 * X ^ 2 - X ^ 5 := by
      rw [← hC 2, ← hC 4]
      ring
    rw [h1, h2, mul_sub, mul_add, mul_sub, mul_one,
      mul_left_comm (PowerSeries.mk fun n => (a n : ℤ)) (C 3) (X ^ 1),
      mul_left_comm (PowerSeries.mk fun n => (a n : ℤ)) (C 3) (X ^ 2)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_X_pow, coeff_mk,
      coeff_one]
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
      have e1 : k + 6 - 1 = (k + 2) + 3 := by omega
      have e2 : k + 6 - 2 = (k + 1) + 3 := by omega
      have e3 : k + 6 - 3 = k + 3 := by omega
      have e0 : k + 6 = (k + 3) + 3 := by omega
      simp only [e1, e2, e3]
      rw [e0, a_closed, a_closed, a_closed, a_closed]
      simp
      ring
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h3 : (PowerSeries.exp ℚ * (X ^ 2 + 3 * X - 5) + C (1 / 2 : ℚ) * X ^ 2 + 3 * X + 6 : ℚ⟦X⟧) =
        PowerSeries.exp ℚ * X ^ 2 + C 3 * (PowerSeries.exp ℚ * X ^ 1) - C 5 * PowerSeries.exp ℚ +
          C (1 / 2 : ℚ) * X ^ 2 + C 3 * X ^ 1 + C 6 := by
      rw [← hC 3, ← hC 5, ← hC 6]
      ring
    rw [h3]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_exp, coeff_C, coeff_mk]
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n <;> simp [a0, a1, a2, Nat.factorial] <;> norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have e1 : k + 3 - 1 = k + 2 := by omega
      have e2 : k + 3 - 2 = k + 1 := by omega
      have f3 : ((k + 3).factorial : ℚ) = (k + 3) * ((k + 2) * (k + 1).factorial) := by
        rw [Nat.factorial_succ (k + 2), Nat.factorial_succ (k + 1)]
        push_cast
        ring
      have f2 : ((k + 2).factorial : ℚ) = (k + 2) * (k + 1).factorial := by
        rw [Nat.factorial_succ (k + 1)]
        push_cast
        ring
      have hne : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp only [e1, e2]
      rw [a_closed, f3, f2]
      simp
      field_simp
      ring

