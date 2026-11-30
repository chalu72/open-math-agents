import OMAStatements.S_oeis_a266612

import Mathlib

/-!
# OEIS A266612 (Rule 41, middle column in base 10): closed form, recurrence for n > 5 and g.f.

The pattern of Rule 41 has period 4 and moves four cells to the right in each period: row `4k` has
only the cell `4k` ON, row `4k + 1` is ON except at `4k - 1, 4k, 4k + 1`, row `4k + 2` is ON
exactly at `4k, 4k + 2`, and row `4k + 3` is ON except at `4k - 1, 4k, 4k + 2, 4k + 3` (`rows`).
So the middle cells of rows 0, 1, 2, 3 are 1, 0, 1, 0, and from row 4 on the middle cell is ON
exactly in the odd rows. With `a (n + 1) = 10 a n + (middle cell of row n + 1)` the three
conjuncts follow.
-/

namespace A266612Corrected
open OMA.S_oeis_a266612 PowerSeries

/-- Rows `4k`: only the cell `4k` is ON (relative position 0). -/
def sh0 (y : ℤ) : Bool := decide (y = 0)
/-- Rows `4k + 1`: all cells ON except the relative positions -1, 0, 1. -/
def sh1 (y : ℤ) : Bool := decide (y ≠ -1 ∧ y ≠ 0 ∧ y ≠ 1)
/-- Rows `4k + 2`: only the relative positions 0 and 2 are ON. -/
def sh2 (y : ℤ) : Bool := decide (y = 0 ∨ y = 2)
/-- Rows `4k + 3`: all cells ON except the relative positions -1, 0, 2, 3. -/
def sh3 (y : ℤ) : Bool := decide (y ≠ -1 ∧ y ≠ 0 ∧ y ≠ 2 ∧ y ≠ 3)

lemma step0 (y : ℤ) : rule (sh0 (y - 1)) (sh0 y) (sh0 (y + 1)) = sh1 y := by
  rcases (by omega : (y ≤ -4 ∨ 7 ≤ y) ∨ (-3 ≤ y ∧ y ≤ 6)) with h | ⟨h1, h2⟩
  · rw [show sh0 (y - 1) = false from decide_eq_false (by omega),
      show sh0 y = false from decide_eq_false (by omega),
      show sh0 (y + 1) = false from decide_eq_false (by omega),
      show sh1 y = true from decide_eq_true (by omega)]
    decide
  · interval_cases y <;> decide

lemma step1 (y : ℤ) : rule (sh1 (y - 1)) (sh1 y) (sh1 (y + 1)) = sh2 y := by
  rcases (by omega : (y ≤ -4 ∨ 7 ≤ y) ∨ (-3 ≤ y ∧ y ≤ 6)) with h | ⟨h1, h2⟩
  · rw [show sh1 (y - 1) = true from decide_eq_true (by omega),
      show sh1 y = true from decide_eq_true (by omega),
      show sh1 (y + 1) = true from decide_eq_true (by omega),
      show sh2 y = false from decide_eq_false (by omega)]
    decide
  · interval_cases y <;> decide

lemma step2 (y : ℤ) : rule (sh2 (y - 1)) (sh2 y) (sh2 (y + 1)) = sh3 y := by
  rcases (by omega : (y ≤ -4 ∨ 7 ≤ y) ∨ (-3 ≤ y ∧ y ≤ 6)) with h | ⟨h1, h2⟩
  · rw [show sh2 (y - 1) = false from decide_eq_false (by omega),
      show sh2 y = false from decide_eq_false (by omega),
      show sh2 (y + 1) = false from decide_eq_false (by omega),
      show sh3 y = true from decide_eq_true (by omega)]
    decide
  · interval_cases y <;> decide

lemma step3 (y : ℤ) : rule (sh3 (y - 1)) (sh3 y) (sh3 (y + 1)) = sh0 (y - 4) := by
  rcases (by omega : (y ≤ -4 ∨ 7 ≤ y) ∨ (-3 ≤ y ∧ y ≤ 6)) with h | ⟨h1, h2⟩
  · rw [show sh3 (y - 1) = true from decide_eq_true (by omega),
      show sh3 y = true from decide_eq_true (by omega),
      show sh3 (y + 1) = true from decide_eq_true (by omega),
      show sh0 (y - 4) = false from decide_eq_false (by omega)]
    decide
  · interval_cases y <;> decide

lemma row_succ (n : ℕ) (x : ℤ) :
    row (n + 1) x = rule (row n (x - 1)) (row n x) (row n (x + 1)) := rfl

/-- The pattern of Rule 41 repeats every four rows, moved four cells to the right. -/
lemma rows (k : ℕ) : (∀ x : ℤ, row (4 * k) x = sh0 (x - 4 * k)) ∧
    (∀ x : ℤ, row (4 * k + 1) x = sh1 (x - 4 * k)) ∧
    (∀ x : ℤ, row (4 * k + 2) x = sh2 (x - 4 * k)) ∧
    (∀ x : ℤ, row (4 * k + 3) x = sh3 (x - 4 * k)) := by
  induction k with
  | zero =>
    have h0 : ∀ x : ℤ, row (4 * 0) x = sh0 (x - 4 * (0 : ℕ)) := by
      intro x
      show decide (x = 0) = decide (x - 4 * ((0 : ℕ) : ℤ) = 0)
      simp
    have h1 : ∀ x : ℤ, row (4 * 0 + 1) x = sh1 (x - 4 * (0 : ℕ)) := by
      intro x
      rw [row_succ, h0, h0, h0]
      have e1 : x - 1 - 4 * ((0 : ℕ) : ℤ) = x - 4 * ((0 : ℕ) : ℤ) - 1 := by ring
      have e2 : x + 1 - 4 * ((0 : ℕ) : ℤ) = x - 4 * ((0 : ℕ) : ℤ) + 1 := by ring
      rw [e1, e2]
      exact step0 _
    have h2 : ∀ x : ℤ, row (4 * 0 + 2) x = sh2 (x - 4 * (0 : ℕ)) := by
      intro x
      rw [row_succ, h1, h1, h1]
      have e1 : x - 1 - 4 * ((0 : ℕ) : ℤ) = x - 4 * ((0 : ℕ) : ℤ) - 1 := by ring
      have e2 : x + 1 - 4 * ((0 : ℕ) : ℤ) = x - 4 * ((0 : ℕ) : ℤ) + 1 := by ring
      rw [e1, e2]
      exact step1 _
    have h3 : ∀ x : ℤ, row (4 * 0 + 3) x = sh3 (x - 4 * (0 : ℕ)) := by
      intro x
      rw [row_succ, h2, h2, h2]
      have e1 : x - 1 - 4 * ((0 : ℕ) : ℤ) = x - 4 * ((0 : ℕ) : ℤ) - 1 := by ring
      have e2 : x + 1 - 4 * ((0 : ℕ) : ℤ) = x - 4 * ((0 : ℕ) : ℤ) + 1 := by ring
      rw [e1, e2]
      exact step2 _
    exact ⟨h0, h1, h2, h3⟩
  | succ k ih =>
    obtain ⟨_, _, _, i3⟩ := ih
    have h0 : ∀ x : ℤ, row (4 * (k + 1)) x = sh0 (x - 4 * ((k + 1 : ℕ) : ℤ)) := by
      intro x
      rw [show 4 * (k + 1) = 4 * k + 3 + 1 by ring, row_succ, i3, i3, i3]
      have e1 : x - 1 - 4 * (k : ℤ) = x - 4 * (k : ℤ) - 1 := by ring
      have e2 : x + 1 - 4 * (k : ℤ) = x - 4 * (k : ℤ) + 1 := by ring
      have e3 : x - 4 * ((k + 1 : ℕ) : ℤ) = x - 4 * (k : ℤ) - 4 := by push_cast; ring
      rw [e1, e2, e3]
      exact step3 _
    have h1 : ∀ x : ℤ, row (4 * (k + 1) + 1) x = sh1 (x - 4 * ((k + 1 : ℕ) : ℤ)) := by
      intro x
      rw [row_succ, h0, h0, h0]
      have e1 : x - 1 - 4 * ((k + 1 : ℕ) : ℤ) = x - 4 * ((k + 1 : ℕ) : ℤ) - 1 := by ring
      have e2 : x + 1 - 4 * ((k + 1 : ℕ) : ℤ) = x - 4 * ((k + 1 : ℕ) : ℤ) + 1 := by ring
      rw [e1, e2]
      exact step0 _
    have h2 : ∀ x : ℤ, row (4 * (k + 1) + 2) x = sh2 (x - 4 * ((k + 1 : ℕ) : ℤ)) := by
      intro x
      rw [row_succ, h1, h1, h1]
      have e1 : x - 1 - 4 * ((k + 1 : ℕ) : ℤ) = x - 4 * ((k + 1 : ℕ) : ℤ) - 1 := by ring
      have e2 : x + 1 - 4 * ((k + 1 : ℕ) : ℤ) = x - 4 * ((k + 1 : ℕ) : ℤ) + 1 := by ring
      rw [e1, e2]
      exact step1 _
    have h3 : ∀ x : ℤ, row (4 * (k + 1) + 3) x = sh3 (x - 4 * ((k + 1 : ℕ) : ℤ)) := by
      intro x
      rw [row_succ, h2, h2, h2]
      have e1 : x - 1 - 4 * ((k + 1 : ℕ) : ℤ) = x - 4 * ((k + 1 : ℕ) : ℤ) - 1 := by ring
      have e2 : x + 1 - 4 * ((k + 1 : ℕ) : ℤ) = x - 4 * ((k + 1 : ℕ) : ℤ) + 1 := by ring
      rw [e1, e2]
      exact step2 _
    exact ⟨h0, h1, h2, h3⟩

lemma mid0 : row 0 0 = true := by decide
lemma mid1 : row 1 0 = false := by decide
lemma mid2 : row 2 0 = true := by decide
lemma mid3 : row 3 0 = false := by decide

/-- From row 4 on the middle cell is OFF in the even rows. -/
lemma mid_even (j : ℕ) (hj : 2 ≤ j) : row (2 * j) 0 = false := by
  obtain ⟨k, q, hq, rfl⟩ : ∃ k q, q < 2 ∧ j = 2 * (k + 1) + q :=
    ⟨j / 2 - 1, j % 2, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases q
  · have e : 2 * (2 * (k + 1) + 0) = 4 * (k + 1) := by ring
    rw [e, (rows (k + 1)).1 0]
    exact decide_eq_false (by omega)
  · have e : 2 * (2 * (k + 1) + 1) = 4 * (k + 1) + 2 := by ring
    rw [e, (rows (k + 1)).2.2.1 0]
    exact decide_eq_false (by omega)

/-- From row 4 on the middle cell is ON in the odd rows. -/
lemma mid_odd (j : ℕ) (hj : 2 ≤ j) : row (2 * j + 1) 0 = true := by
  obtain ⟨k, q, hq, rfl⟩ : ∃ k q, q < 2 ∧ j = 2 * (k + 1) + q :=
    ⟨j / 2 - 1, j % 2, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases q
  · have e : 2 * (2 * (k + 1) + 0) + 1 = 4 * (k + 1) + 1 := by ring
    rw [e, (rows (k + 1)).2.1 0]
    exact decide_eq_true (by omega)
  · have e : 2 * (2 * (k + 1) + 1) + 1 = 4 * (k + 1) + 3 := by ring
    rw [e, (rows (k + 1)).2.2.2 0]
    exact decide_eq_true (by omega)

lemma a_succ (n : ℕ) : a (n + 1) = 10 * a n + (if row (n + 1) 0 then 1 else 0) := by
  unfold a
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    have h := Finset.mem_range.mp ht
    have e : n + 1 - t = (n - t) + 1 := by omega
    rw [e, pow_succ]
    split_ifs <;> ring
  · simp

lemma a0 : a 0 = 1 := by decide
lemma a1 : a 1 = 10 := by rw [a_succ, a0, mid1]; rfl
lemma a2 : a 2 = 101 := by rw [a_succ, a1, mid2]; rfl
lemma a3 : a 3 = 1010 := by rw [a_succ, a2, mid3]; rfl
lemma a4 : a 4 = 10100 := by rw [a_succ, a3, mid_even 2 le_rfl]; rfl
lemma a5 : a 5 = 101001 := by rw [a_succ, a4, mid_odd 2 le_rfl]; rfl

lemma a_even (j : ℕ) (hj : 2 ≤ j) : a (2 * j) = 10 * a (2 * j - 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have e : 2 * (i + 1) = (2 * i + 1) + 1 := by ring
  have h := a_succ (2 * i + 1)
  rw [← e, mid_even (i + 1) hj] at h
  have e2 : 2 * (i + 1) - 1 = 2 * i + 1 := by omega
  rw [e2, h]
  simp

lemma a_odd (j : ℕ) (hj : 2 ≤ j) : a (2 * j + 1) = 10 * a (2 * j) + 1 := by
  have h := a_succ (2 * j)
  rw [mid_odd j hj] at h
  rw [h]
  simp

lemma rec_big (m : ℕ) :
    (a (m + 6) : ℤ) = 10 * a (m + 5) + a (m + 4) - 10 * a (m + 3) := by
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · have h1 : a (2 * (i + 3)) = 10 * a (2 * (i + 3) - 1) := a_even (i + 3) (by omega)
    have h2 : a (2 * (i + 2)) = 10 * a (2 * (i + 2) - 1) := a_even (i + 2) (by omega)
    have e1 : 2 * i + 6 = 2 * (i + 3) := by ring
    have e2 : 2 * i + 5 = 2 * (i + 3) - 1 := by omega
    have e3 : 2 * i + 4 = 2 * (i + 2) := by ring
    have e4 : 2 * i + 3 = 2 * (i + 2) - 1 := by omega
    rw [e1, e2, e3, e4, h1, h2]
    push_cast
    ring
  · have h1 : a (2 * (i + 3) + 1) = 10 * a (2 * (i + 3)) + 1 := a_odd (i + 3) (by omega)
    have h2 : a (2 * (i + 2) + 1) = 10 * a (2 * (i + 2)) + 1 := a_odd (i + 2) (by omega)
    have e1 : 2 * i + 1 + 6 = 2 * (i + 3) + 1 := by ring
    have e2 : 2 * i + 1 + 5 = 2 * (i + 3) := by ring
    have e3 : 2 * i + 1 + 4 = 2 * (i + 2) + 1 := by ring
    have e4 : 2 * i + 1 + 3 = 2 * (i + 2) := by ring
    rw [e1, e2, e3, e4, h1, h2]
    push_cast
    ring

/-- Barker's closed form, in the integers. -/
lemma closed (m : ℕ) :
    198 * (a (m + 3) : ℤ) = -9 * (-1) ^ (m + 3) + 99991 * 2 ^ (m + 1) * 5 ^ m - 11 := by
  induction m with
  | zero => rw [a3]; norm_num
  | succ m ih =>
    rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
    · have h : a (2 * (i + 2)) = 10 * a (2 * (i + 2) - 1) := a_even (i + 2) (by omega)
      have e1 : 2 * i + 1 + 3 = 2 * (i + 2) := by ring
      have e2 : 2 * (i + 2) - 1 = 2 * i + 3 := by omega
      have p1 : (-1 : ℤ) ^ (2 * i + 3) = -1 := Odd.neg_one_pow ⟨i + 1, by ring⟩
      have p2 : (-1 : ℤ) ^ (2 * (i + 2)) = 1 := Even.neg_one_pow ⟨i + 2, by ring⟩
      rw [p1] at ih
      rw [e1, h, e2, p2]
      push_cast
      have e3 : (2 : ℤ) ^ (2 * i + 1 + 1) = 2 * 2 ^ (2 * i + 1) := by ring
      have e4 : (5 : ℤ) ^ (2 * i + 1) = 5 * 5 ^ (2 * i) := by ring
      rw [e3, e4]
      linarith
    · have h : a (2 * (i + 2) + 1) = 10 * a (2 * (i + 2)) + 1 := a_odd (i + 2) (by omega)
      have e1 : 2 * i + 1 + 1 + 3 = 2 * (i + 2) + 1 := by ring
      have e0 : 2 * i + 1 + 3 = 2 * (i + 2) := by ring
      have p1 : (-1 : ℤ) ^ (2 * (i + 2)) = 1 := Even.neg_one_pow ⟨i + 2, by ring⟩
      have p2 : (-1 : ℤ) ^ (2 * (i + 2) + 1) = -1 := Odd.neg_one_pow ⟨i + 2, by ring⟩
      rw [e0, p1] at ih
      rw [e1, h, p2]
      push_cast
      have e3 : (2 : ℤ) ^ (2 * i + 1 + 1 + 1) = 2 * 2 ^ (2 * i + 1 + 1) := by ring
      have e4 : (5 : ℤ) ^ (2 * i + 1 + 1) = 5 * 5 ^ (2 * i + 1) := by ring
      rw [e3, e4]
      linarith

end A266612Corrected

open OMA.S_oeis_a266612 A266612Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266612.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have e1 : m + 3 - 2 = m + 1 := by omega
    have e2 : m + 3 - 3 = m := by omega
    rw [e1, e2, eq_div_iff (by norm_num)]
    have h := closed m
    have h' : ((198 * (a (m + 3) : ℤ) : ℤ) : ℚ) =
        ((-9 * (-1) ^ (m + 3) + 99991 * 2 ^ (m + 1) * 5 ^ m - 11 : ℤ) : ℚ) := by rw [h]
    push_cast at h'
    linarith
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have e1 : m + 6 - 1 = m + 5 := by omega
    have e2 : m + 6 - 2 = m + 4 := by omega
    have e3 : m + 6 - 3 = m + 3 := by omega
    rw [e1, e2, e3]
    exact rec_big m
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) * (1 + X) * (1 - 10 * X) : ℤ⟦X⟧) =
        1 - C 10 * X ^ 1 - X ^ 2 + C 10 * X ^ 3 := by
      rw [← hC 10]
      ring
    rw [h1, mul_add, mul_sub, mul_sub, mul_one,
      mul_left_comm (mk fun n => (a n : ℤ)) (C 10) (X ^ 1),
      mul_left_comm (mk fun n => (a n : ℤ)) (C 10) (X ^ 3)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_X_pow, coeff_mk]
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have e1 : m + 6 - 1 = m + 5 := by omega
      have e2 : m + 6 - 2 = m + 4 := by omega
      have e3 : m + 6 - 3 = m + 3 := by omega
      simp only [e1, e2, e3]
      have hr := rec_big m
      simp
      linarith

