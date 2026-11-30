import OMAStatements.S_oeis_a266595

import Mathlib

/-!
# OEIS A266595 (Rule 37, number of OFF cells): closed form, recurrence for n > 5 and g.f.

Row 1 of Rule 37 is ON except at the cells -1 and 1. From row 2 on the rows alternate: the even
rows are ON exactly at -1, 0, 1 and the odd rows are OFF exactly at -2, ..., 2. So among the cells
-n..n the number of OFF cells is a(0) = 0, a(1) = 2, a(n) = 2n - 2 for even n ≥ 2 and a(n) = 5 for
odd n ≥ 3; the three conjuncts follow.
-/

namespace A266595Corrected
open OMA.S_oeis_a266595 PowerSeries


/-- Row 1: ON except at -1 and 1. -/
def s1 (x : ℤ) : Bool := decide (x ≠ -1 ∧ x ≠ 1)
/-- Even rows from row 2 on: ON exactly at -1, 0, 1. -/
def sE (x : ℤ) : Bool := decide (x = -1 ∨ x = 0 ∨ x = 1)
/-- Odd rows from row 3 on: OFF exactly at -2, ..., 2. -/
def sO (x : ℤ) : Bool := decide (x < -2 ∨ 2 < x)

lemma state_succ (n : ℕ) (x : ℤ) :
    state (n + 1) x = eca 37 (state n (x - 1)) (state n x) (state n (x + 1)) := rfl

lemma state1 : state 1 = s1 := by
  funext x
  rw [state_succ]
  show eca 37 (decide (x - 1 = 0)) (decide (x = 0)) (decide (x + 1 = 0)) = s1 x
  rcases (by omega : x = 1 ∨ x = 0 ∨ x = -1 ∨ (x ≠ 1 ∧ x ≠ 0 ∧ x ≠ -1)) with
    rfl | rfl | rfl | ⟨h1, h0, hm⟩
  · decide
  · decide
  · decide
  · rw [decide_eq_false (by omega : ¬ x - 1 = 0), decide_eq_false h0,
      decide_eq_false (by omega : ¬ x + 1 = 0), show s1 x = true from decide_eq_true ⟨hm, h1⟩]
    decide

lemma step_1E (x : ℤ) : eca 37 (s1 (x - 1)) (s1 x) (s1 (x + 1)) = sE x := by
  rcases (by omega : x = 2 ∨ x = 1 ∨ x = 0 ∨ x = -1 ∨ x = -2 ∨ x < -2 ∨ 2 < x) with
    rfl | rfl | rfl | rfl | rfl | h | h
  · decide
  · decide
  · decide
  · decide
  · decide
  · rw [show s1 (x - 1) = true from decide_eq_true ⟨by omega, by omega⟩,
      show s1 x = true from decide_eq_true ⟨by omega, by omega⟩,
      show s1 (x + 1) = true from decide_eq_true ⟨by omega, by omega⟩,
      show sE x = false from decide_eq_false (by omega)]
    decide
  · rw [show s1 (x - 1) = true from decide_eq_true ⟨by omega, by omega⟩,
      show s1 x = true from decide_eq_true ⟨by omega, by omega⟩,
      show s1 (x + 1) = true from decide_eq_true ⟨by omega, by omega⟩,
      show sE x = false from decide_eq_false (by omega)]
    decide

lemma step_EO (x : ℤ) : eca 37 (sE (x - 1)) (sE x) (sE (x + 1)) = sO x := by
  rcases (by omega : x = 2 ∨ x = 1 ∨ x = 0 ∨ x = -1 ∨ x = -2 ∨ x < -2 ∨ 2 < x) with
    rfl | rfl | rfl | rfl | rfl | h | h
  · decide
  · decide
  · decide
  · decide
  · decide
  · rw [show sE (x - 1) = false from decide_eq_false (by omega),
      show sE x = false from decide_eq_false (by omega),
      show sE (x + 1) = false from decide_eq_false (by omega),
      show sO x = true from decide_eq_true (Or.inl h)]
    decide
  · rw [show sE (x - 1) = false from decide_eq_false (by omega),
      show sE x = false from decide_eq_false (by omega),
      show sE (x + 1) = false from decide_eq_false (by omega),
      show sO x = true from decide_eq_true (Or.inr h)]
    decide

lemma step_OE (x : ℤ) : eca 37 (sO (x - 1)) (sO x) (sO (x + 1)) = sE x := by
  rcases (by omega : x = 3 ∨ x = 2 ∨ x = 1 ∨ x = 0 ∨ x = -1 ∨ x = -2 ∨ x = -3 ∨ x < -3 ∨ 3 < x)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h | h
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · rw [show sO (x - 1) = true from decide_eq_true (by omega),
      show sO x = true from decide_eq_true (by omega),
      show sO (x + 1) = true from decide_eq_true (by omega),
      show sE x = false from decide_eq_false (by omega)]
    decide
  · rw [show sO (x - 1) = true from decide_eq_true (by omega),
      show sO x = true from decide_eq_true (by omega),
      show sO (x + 1) = true from decide_eq_true (by omega),
      show sE x = false from decide_eq_false (by omega)]
    decide

lemma state_EO (j : ℕ) : state (2 * j + 2) = sE ∧ state (2 * j + 3) = sO := by
  induction j with
  | zero =>
    have h2 : state 2 = sE := by
      funext x
      rw [state_succ, state1]
      exact step_1E x
    refine ⟨h2, ?_⟩
    funext x
    show state (2 + 1) x = sO x
    rw [state_succ, h2]
    exact step_EO x
  | succ j ih =>
    have hE : state (2 * (j + 1) + 2) = sE := by
      funext x
      have e : 2 * (j + 1) + 2 = (2 * j + 3) + 1 := by ring
      rw [e, state_succ, ih.2]
      exact step_OE x
    refine ⟨hE, ?_⟩
    funext x
    have e : 2 * (j + 1) + 3 = (2 * (j + 1) + 2) + 1 := by ring
    rw [e, state_succ, hE]
    exact step_EO x

lemma white_E (t : ℕ) (ht : 1 ≤ t) (h : state t = sE) : white t = 2 * t - 2 := by
  unfold white
  rw [h]
  have e : (Finset.range (2 * t + 1)).filter (fun i : ℕ => sE ((i : ℤ) - (t : ℤ)) = false) =
      Finset.range (t - 1) ∪ Finset.Ico (t + 2) (2 * t + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    unfold sE
    rw [decide_eq_false_iff_not]
    omega
  have hd : Disjoint (Finset.range (t - 1)) (Finset.Ico (t + 2) (2 * t + 1)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    rw [Finset.mem_range] at h1
    rw [Finset.mem_Ico] at h2
    omega
  rw [e, Finset.card_union_of_disjoint hd, Finset.card_range, Nat.card_Ico]
  omega

lemma white_O (t : ℕ) (ht : 2 ≤ t) (h : state t = sO) : white t = 5 := by
  unfold white
  rw [h]
  have e : (Finset.range (2 * t + 1)).filter (fun i : ℕ => sO ((i : ℤ) - (t : ℤ)) = false) =
      Finset.Icc (t - 2) (t + 2) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    unfold sO
    rw [decide_eq_false_iff_not]
    omega
  rw [e, Nat.card_Icc]
  omega

lemma a_even (j : ℕ) : a (2 * j + 2) = 4 * j + 2 := by
  unfold a
  rw [white_E _ (by omega) (state_EO j).1]
  omega

lemma a_odd (j : ℕ) : a (2 * j + 3) = 5 := by
  unfold a
  exact white_O _ (by omega) (state_EO j).2

lemma a0 : a 0 = 0 := by decide
lemma a1 : a 1 = 2 := by
  unfold a white
  rw [state1]
  decide
lemma a2 : a 2 = 2 := a_even 0
lemma a3 : a 3 = 5 := a_odd 0
lemma a4 : a 4 = 6 := a_even 1
lemma a5 : a 5 = 5 := a_odd 1

lemma rec_big (m : ℕ) : (a (m + 6) : ℤ) = 2 * a (m + 4) - a (m + 2) := by
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · have h1 : a (2 * j + 6) = 4 * (j + 2) + 2 := a_even (j + 2)
    have h2 : a (2 * j + 4) = 4 * (j + 1) + 2 := a_even (j + 1)
    have h3 := a_even j
    rw [h1, h2, h3]
    push_cast
    ring
  · have h1 : a (2 * j + 1 + 6) = 5 := a_odd (j + 2)
    have h2 : a (2 * j + 1 + 4) = 5 := a_odd (j + 1)
    have h3 : a (2 * j + 1 + 2) = 5 := a_odd j
    rw [h1, h2, h3]
    norm_num

end A266595Corrected

open OMA.S_oeis_a266595 A266595Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266595.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · have hp : (-1 : ℤ) ^ (2 * j + 2) = 1 := Even.neg_one_pow ⟨j + 1, by ring⟩
      rw [a_even j, hp]
      push_cast
      ring
    · have hp : (-1 : ℤ) ^ (2 * j + 1 + 2) = -1 := Odd.neg_one_pow ⟨j + 1, by ring⟩
      have h : a (2 * j + 1 + 2) = 5 := a_odd j
      rw [h, hp]
      push_cast
      ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have e1 : m + 6 - 2 = m + 4 := by omega
    have e2 : m + 6 - 4 = m + 2 := by omega
    rw [e1, e2]
    exact rec_big m
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) ^ 2 * (1 + X) ^ 2 : ℤ⟦X⟧) = 1 - C 2 * X ^ 2 + X ^ 4 := by
      rw [← hC 2]
      ring
    have h2 : (X * (2 + 2 * X + X ^ 2 + 2 * X ^ 3 - 3 * X ^ 4) : ℤ⟦X⟧) =
        C 2 * X ^ 1 + C 2 * X ^ 2 + X ^ 3 + C 2 * X ^ 4 - C 3 * X ^ 5 := by
      rw [← hC 2, ← hC 3]
      ring
    rw [h1, h2, mul_add, mul_sub, mul_one,
      mul_left_comm (mk fun n => (a n : ℤ)) (C 2) (X ^ 2)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_X_pow, coeff_mk]
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have e1 : m + 6 - 2 = m + 4 := by omega
      have e2 : m + 6 - 4 = m + 2 := by omega
      simp only [e1, e2]
      rw [rec_big m]
      simp

