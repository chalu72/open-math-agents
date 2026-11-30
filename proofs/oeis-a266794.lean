import OMAStatements.S_oeis_a266794

import Mathlib

/-!
# OEIS A266794 (Rule 61, number of OFF cells): closed form, recurrence for n > 8 and g.f.

Rows 1 to 4 of Rule 61 are computed directly (`row1`, ..., `row4`). From row 5 on the rows
alternate between two shapes that move one cell to the left every two rows (`rows`): row
`2j + 5` is ON except at the four cells `-j - 3, -j - 1, -j, -j + 1`, and row `2j + 6` is ON
exactly at the five cells `-j - 3, ..., -j` and `-j + 2`. Hence among the cells `-n..n` the
number of OFF cells is 4 for odd `n ≥ 5` and `2n - 4` for even `n ≥ 6`, with
`a 0, ..., a 4 = 0, 1, 3, 2, 5`.
-/

namespace A266794Corrected
open OMA.S_oeis_a266794 PowerSeries

/-- Row 0: only the cell 0 is ON. -/
def s0 (y : ℤ) : Bool := decide (y = 0)
/-- Row 1: all cells ON except -1. -/
def s1 (y : ℤ) : Bool := decide (y ≠ -1)
/-- Row 2: ON exactly at -1, 0. -/
def s2 (y : ℤ) : Bool := decide (y = -1 ∨ y = 0)
/-- Row 3: all cells ON except -2, 0. -/
def s3 (y : ℤ) : Bool := decide (y ≠ -2 ∧ y ≠ 0)
/-- Row 4: ON exactly at -2, ..., 1. -/
def s4 (y : ℤ) : Bool := decide (-2 ≤ y ∧ y ≤ 1)
/-- Odd rows `2k + 1`, `k ≥ 2`, in the coordinate `y = x + k`: all cells ON except -1, 1, 2, 3. -/
def sO (y : ℤ) : Bool := decide (y ≠ -1 ∧ y ≠ 1 ∧ y ≠ 2 ∧ y ≠ 3)
/-- Even rows `2k`, `k ≥ 3`, in the coordinate `y = x + k`: ON exactly at 0, 1, 2, 3, 5. -/
def sE (y : ℤ) : Bool := decide (y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 5)

lemma step01 (y : ℤ) : rule (s0 (y - 1)) (s0 y) (s0 (y + 1)) = s1 y := by
  rcases (by omega : (y ≤ -9 ∨ 9 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 8)) with h | ⟨h1, h2⟩
  · rw [show s0 (y - 1) = false from decide_eq_false (by omega),
      show s0 y = false from decide_eq_false (by omega),
      show s0 (y + 1) = false from decide_eq_false (by omega),
      show s1 y = true from decide_eq_true (by omega)]
    decide
  · interval_cases y <;> decide

lemma step12 (y : ℤ) : rule (s1 (y - 1)) (s1 y) (s1 (y + 1)) = s2 y := by
  rcases (by omega : (y ≤ -9 ∨ 9 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 8)) with h | ⟨h1, h2⟩
  · rw [show s1 (y - 1) = true from decide_eq_true (by omega),
      show s1 y = true from decide_eq_true (by omega),
      show s1 (y + 1) = true from decide_eq_true (by omega),
      show s2 y = false from decide_eq_false (by omega)]
    decide
  · interval_cases y <;> decide

lemma step23 (y : ℤ) : rule (s2 (y - 1)) (s2 y) (s2 (y + 1)) = s3 y := by
  rcases (by omega : (y ≤ -9 ∨ 9 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 8)) with h | ⟨h1, h2⟩
  · rw [show s2 (y - 1) = false from decide_eq_false (by omega),
      show s2 y = false from decide_eq_false (by omega),
      show s2 (y + 1) = false from decide_eq_false (by omega),
      show s3 y = true from decide_eq_true (by omega)]
    decide
  · interval_cases y <;> decide

lemma step34 (y : ℤ) : rule (s3 (y - 1)) (s3 y) (s3 (y + 1)) = s4 y := by
  rcases (by omega : (y ≤ -9 ∨ 9 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 8)) with h | ⟨h1, h2⟩
  · rw [show s3 (y - 1) = true from decide_eq_true (by omega),
      show s3 y = true from decide_eq_true (by omega),
      show s3 (y + 1) = true from decide_eq_true (by omega),
      show s4 y = false from decide_eq_false (by omega)]
    decide
  · interval_cases y <;> decide

lemma step4O (y : ℤ) : rule (s4 (y - 1)) (s4 y) (s4 (y + 1)) = sO (y + 2) := by
  rcases (by omega : (y ≤ -9 ∨ 9 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 8)) with h | ⟨h1, h2⟩
  · rw [show s4 (y - 1) = false from decide_eq_false (by omega),
      show s4 y = false from decide_eq_false (by omega),
      show s4 (y + 1) = false from decide_eq_false (by omega),
      show sO (y + 2) = true from decide_eq_true (by omega)]
    decide
  · interval_cases y <;> decide

lemma stepOE (y : ℤ) : rule (sO (y - 1)) (sO y) (sO (y + 1)) = sE (y + 1) := by
  rcases (by omega : (y ≤ -9 ∨ 9 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 8)) with h | ⟨h1, h2⟩
  · rw [show sO (y - 1) = true from decide_eq_true (by omega),
      show sO y = true from decide_eq_true (by omega),
      show sO (y + 1) = true from decide_eq_true (by omega),
      show sE (y + 1) = false from decide_eq_false (by omega)]
    decide
  · interval_cases y <;> decide

lemma stepEO (y : ℤ) : rule (sE (y - 1)) (sE y) (sE (y + 1)) = sO y := by
  rcases (by omega : (y ≤ -9 ∨ 9 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 8)) with h | ⟨h1, h2⟩
  · rw [show sE (y - 1) = false from decide_eq_false (by omega),
      show sE y = false from decide_eq_false (by omega),
      show sE (y + 1) = false from decide_eq_false (by omega),
      show sO y = true from decide_eq_true (by omega)]
    decide
  · interval_cases y <;> decide

lemma row_succ (n : ℕ) (x : ℤ) :
    row (n + 1) x = rule (row n (x - 1)) (row n x) (row n (x + 1)) := rfl

lemma row0 : row 0 = s0 := rfl

lemma row1 : row 1 = s1 := by
  funext x
  rw [row_succ, row0]
  exact step01 x

lemma row2 : row 2 = s2 := by
  funext x
  rw [row_succ, row1]
  exact step12 x

lemma row3 : row 3 = s3 := by
  funext x
  rw [row_succ, row2]
  exact step23 x

lemma row4 : row 4 = s4 := by
  funext x
  rw [row_succ, row3]
  exact step34 x

/-- From row 5 on the rows alternate between two shapes that move one cell to the left every two
rows. -/
lemma rows (j : ℕ) : (row (2 * j + 5) = fun x => sO (x + j + 2)) ∧
    (row (2 * j + 6) = fun x => sE (x + j + 3)) := by
  induction j with
  | zero =>
    have h5 : row (2 * 0 + 5) = fun x => sO (x + (0 : ℕ) + 2) := by
      funext x
      show row (4 + 1) x = _
      rw [row_succ, row4]
      have e : x + ((0 : ℕ) : ℤ) + 2 = x + 2 := by simp
      rw [e]
      exact step4O x
    refine ⟨h5, ?_⟩
    funext x
    show row (2 * 0 + 5 + 1) x = _
    rw [row_succ, h5]
    have e1 : x - 1 + ((0 : ℕ) : ℤ) + 2 = (x + 2) - 1 := by simp; ring
    have e2 : x + ((0 : ℕ) : ℤ) + 2 = x + 2 := by simp
    have e3 : x + 1 + ((0 : ℕ) : ℤ) + 2 = (x + 2) + 1 := by simp; ring
    have e4 : x + ((0 : ℕ) : ℤ) + 3 = (x + 2) + 1 := by simp; ring
    show rule (sO (x - 1 + ((0 : ℕ) : ℤ) + 2)) (sO (x + ((0 : ℕ) : ℤ) + 2))
      (sO (x + 1 + ((0 : ℕ) : ℤ) + 2)) = sE (x + ((0 : ℕ) : ℤ) + 3)
    rw [e1, e2, e3, e4]
    exact stepOE (x + 2)
  | succ j ih =>
    have hO : row (2 * (j + 1) + 5) = fun x => sO (x + ((j + 1 : ℕ) : ℤ) + 2) := by
      funext x
      have e : 2 * (j + 1) + 5 = (2 * j + 6) + 1 := by ring
      rw [e, row_succ, ih.2]
      have e1 : x - 1 + (j : ℤ) + 3 = (x + j + 3) - 1 := by ring
      have e3 : x + 1 + (j : ℤ) + 3 = (x + j + 3) + 1 := by ring
      have e4 : x + ((j + 1 : ℕ) : ℤ) + 2 = x + j + 3 := by push_cast; ring
      show rule (sE (x - 1 + (j : ℤ) + 3)) (sE (x + (j : ℤ) + 3)) (sE (x + 1 + (j : ℤ) + 3)) =
        sO (x + ((j + 1 : ℕ) : ℤ) + 2)
      rw [e1, e3, e4]
      exact stepEO (x + j + 3)
    refine ⟨hO, ?_⟩
    funext x
    have e : 2 * (j + 1) + 6 = (2 * (j + 1) + 5) + 1 := by ring
    rw [e, row_succ, hO]
    have e1 : x - 1 + ((j + 1 : ℕ) : ℤ) + 2 = (x + j + 3) - 1 := by push_cast; ring
    have e2 : x + ((j + 1 : ℕ) : ℤ) + 2 = x + j + 3 := by push_cast; ring
    have e3 : x + 1 + ((j + 1 : ℕ) : ℤ) + 2 = (x + j + 3) + 1 := by push_cast; ring
    have e4 : x + ((j + 1 : ℕ) : ℤ) + 3 = (x + j + 3) + 1 := by push_cast; ring
    show rule (sO (x - 1 + ((j + 1 : ℕ) : ℤ) + 2)) (sO (x + ((j + 1 : ℕ) : ℤ) + 2))
      (sO (x + 1 + ((j + 1 : ℕ) : ℤ) + 2)) = sE (x + ((j + 1 : ℕ) : ℤ) + 3)
    rw [e1, e2, e3, e4]
    exact stepOE (x + j + 3)

lemma a_card (n : ℕ) :
    a n = ((Finset.range (2 * n + 1)).filter (fun k : ℕ => row n ((n : ℤ) - k) = false)).card := by
  unfold a
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro k _
  cases row n ((n : ℤ) - k) <;> simp

lemma a_odd (j : ℕ) : a (2 * j + 5) = 4 := by
  rw [a_card, (rows j).1]
  have e : (Finset.range (2 * (2 * j + 5) + 1)).filter
      (fun k : ℕ => (fun x : ℤ => sO (x + j + 2)) (((2 * j + 5 : ℕ) : ℤ) - k) = false) =
      Finset.Icc (3 * j + 4) (3 * j + 6) ∪ {3 * j + 8} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_singleton]
    unfold sO
    rw [decide_eq_false_iff_not]
    omega
  have hd : Disjoint (Finset.Icc (3 * j + 4) (3 * j + 6)) ({3 * j + 8} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    rw [Finset.mem_Icc] at h1
    rw [Finset.mem_singleton] at h2
    omega
  rw [e, Finset.card_union_of_disjoint hd, Nat.card_Icc, Finset.card_singleton]
  omega

lemma a_even (j : ℕ) : a (2 * j + 6) = 4 * j + 8 := by
  rw [a_card, (rows j).2]
  have e : (Finset.range (2 * (2 * j + 6) + 1)).filter
      (fun k : ℕ => (fun x : ℤ => sE (x + j + 3)) (((2 * j + 6 : ℕ) : ℤ) - k) = false) =
      Finset.range (3 * j + 4) ∪ ({3 * j + 5} ∪ Finset.Ico (3 * j + 10) (4 * j + 13)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico,
      Finset.mem_singleton]
    unfold sE
    rw [decide_eq_false_iff_not]
    omega
  have hd1 : Disjoint ({3 * j + 5} : Finset ℕ) (Finset.Ico (3 * j + 10) (4 * j + 13)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    rw [Finset.mem_singleton] at h1
    rw [Finset.mem_Ico] at h2
    omega
  have hd2 : Disjoint (Finset.range (3 * j + 4))
      (({3 * j + 5} : Finset ℕ) ∪ Finset.Ico (3 * j + 10) (4 * j + 13)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    rw [Finset.mem_range] at h1
    rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at h2
    omega
  rw [e, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_range,
    Finset.card_singleton, Nat.card_Ico]
  omega

lemma a0 : a 0 = 0 := by decide
lemma a1 : a 1 = 1 := by
  unfold a
  rw [row1]
  decide
lemma a2 : a 2 = 3 := by
  unfold a
  rw [row2]
  decide
lemma a3 : a 3 = 2 := by
  unfold a
  rw [row3]
  decide
lemma a4 : a 4 = 5 := by
  unfold a
  rw [row4]
  decide
lemma a5 : a 5 = 4 := a_odd 0
lemma a6 : a 6 = 8 := a_even 0
lemma a7 : a 7 = 4 := a_odd 1
lemma a8 : a 8 = 12 := a_even 1

lemma rec_big (m : ℕ) : (a (m + 9) : ℤ) = 2 * a (m + 7) - a (m + 5) := by
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · have h1 : a (2 * i + 9) = 4 := a_odd (i + 2)
    have h2 : a (2 * i + 7) = 4 := a_odd (i + 1)
    have h3 : a (2 * i + 5) = 4 := a_odd i
    rw [h1, h2, h3]
    norm_num
  · have h1 : a (2 * i + 1 + 9) = 4 * (i + 2) + 8 := a_even (i + 2)
    have h2 : a (2 * i + 1 + 7) = 4 * (i + 1) + 8 := a_even (i + 1)
    have h3 : a (2 * i + 1 + 5) = 4 * i + 8 := a_even i
    rw [h1, h2, h3]
    push_cast
    ring

end A266794Corrected

open OMA.S_oeis_a266794 A266794Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266794.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · have hp : (-1 : ℤ) ^ (2 * j + 5) = -1 := Odd.neg_one_pow ⟨j + 2, by ring⟩
      rw [a_odd j, hp]
      push_cast
      ring
    · have hp : (-1 : ℤ) ^ (2 * j + 1 + 5) = 1 := Even.neg_one_pow ⟨j + 3, by ring⟩
      have h : a (2 * j + 1 + 5) = 4 * j + 8 := a_even j
      rw [h, hp]
      push_cast
      ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have e1 : m + 9 - 2 = m + 7 := by omega
    have e2 : m + 9 - 4 = m + 5 := by omega
    rw [e1, e2]
    exact rec_big m
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) ^ 2 * (1 + X) ^ 2 : ℤ⟦X⟧) = 1 - C 2 * X ^ 2 + X ^ 4 := by
      rw [← hC 2]
      ring
    have h2 : (X * (1 + 3 * X - X ^ 3 + X ^ 4 + X ^ 5 - 2 * X ^ 6 + X ^ 7) : ℤ⟦X⟧) =
        X ^ 1 + C 3 * X ^ 2 - X ^ 4 + X ^ 5 + X ^ 6 - C 2 * X ^ 7 + X ^ 8 := by
      rw [← hC 2, ← hC 3]
      ring
    rw [h1, h2, mul_add, mul_sub, mul_one,
      mul_left_comm (mk fun n => (a n : ℤ)) (C 2) (X ^ 2)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_X_pow, coeff_mk]
    rcases Nat.lt_or_ge n 9 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5, a6, a7, a8]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
      have e1 : m + 9 - 2 = m + 7 := by omega
      have e2 : m + 9 - 4 = m + 5 := by omega
      simp only [e1, e2]
      have hr := rec_big m
      simp
      linarith

