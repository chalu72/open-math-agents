import OMAStatements.S_oeis_a290527

import Mathlib

/-!
# OEIS A290527 (2D Rule 833, diagonal): g.f., closed forms and recurrence for n > 7

From `t = 3` on the whole plane has a closed form (a checkerboard diamond flipping every step inside an ON
background), proved by a one-step induction. The diagonal is read off this description; the digit sums are geometric.
-/

namespace A290527Corrected
open OMA.S_oeis_a290527 PowerSeries

/-- The local rule: bit `c + 2 s` of 833, where `s` is the number of ON neighbours. -/
def nx (c l r d u : Bool) : Bool :=
  Nat.testBit 833 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma q_succ (n : ℕ) (x y : ℤ) : state (n + 1) x y =
    nx (state n x y) (state n (x - 1) y) (state n (x + 1) y) (state n x (y - 1))
      (state n x (y + 1)) := rfl

lemma q_zero (x y : ℤ) : state 0 x y = decide (x = 0 ∧ y = 0) := rfl

/-- The pattern at the time `t ≥ 3`: everything outside the diamond `|x| + |y| ≤ t` is ON, and the diamond
is a checkerboard (ON iff `x + y + t` is odd). -/
def qP (t : ℕ) (x y : ℤ) : Prop :=
  ((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y) ∨ (x + y + (t : ℤ)) % 2 = 1

instance (t : ℕ) (x y : ℤ) : Decidable (qP t x y) :=
  inferInstanceAs (Decidable (((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y) ∨ (x + y + (t : ℤ)) % 2 = 1))

/-- One step of the checkerboard diamond. -/
lemma q_step (t : ℕ) (ht : 1 ≤ t) (H : ∀ x y : ℤ, state t x y = decide (qP t x y)) :
    ∀ x y : ℤ, state (t + 1) x y = decide (qP (t + 1) x y) := by
  intro x y
  rw [q_succ, H x y, H (x - 1) y, H (x + 1) y, H x (y - 1), H x (y + 1)]
  rcases (by omega : (x + y + (t : ℤ)) % 2 = 0 ∨ (x + y + (t : ℤ)) % 2 = 1) with hp | hp
  · rw [decide_eq_true (show qP t (x - 1) y by unfold qP; omega),
      decide_eq_true (show qP t (x + 1) y by unfold qP; omega),
      decide_eq_true (show qP t x (y - 1) by unfold qP; omega),
      decide_eq_true (show qP t x (y + 1) by unfold qP; omega),
      decide_eq_true (show qP (t + 1) x y by unfold qP; omega)]
    generalize decide (qP t x y) = c
    cases c <;> decide
  · rw [decide_eq_true (show qP t x y by unfold qP; omega)]
    by_cases hf : ((t : ℤ) + 1 < x + y ∨ (t : ℤ) + 1 < x - y ∨ (t : ℤ) + 1 < y - x ∨ (t : ℤ) + 1 < -x - y)
    · rw [decide_eq_true (show qP t (x - 1) y by unfold qP; omega),
        decide_eq_true (show qP t (x + 1) y by unfold qP; omega),
        decide_eq_true (show qP t x (y - 1) by unfold qP; omega),
        decide_eq_true (show qP t x (y + 1) by unfold qP; omega),
        decide_eq_true (show qP (t + 1) x y by unfold qP; omega)]
      decide
    · rw [decide_eq_false (show ¬ qP (t + 1) x y by unfold qP; omega)]
      rcases (by omega : 0 < x ∨ x ≤ 0 ∧ 0 < y ∨ x < 0 ∧ y ≤ 0 ∨ x = 0 ∧ y ≤ 0) with h | h | h | h
      · rw [decide_eq_false (show ¬ qP t (x - 1) y by unfold qP; omega)]
        generalize decide (qP t (x + 1) y) = r
        generalize decide (qP t x (y - 1)) = d
        generalize decide (qP t x (y + 1)) = u
        cases r <;> cases d <;> cases u <;> decide
      · rw [decide_eq_false (show ¬ qP t x (y - 1) by unfold qP; omega)]
        generalize decide (qP t (x - 1) y) = l
        generalize decide (qP t (x + 1) y) = r
        generalize decide (qP t x (y + 1)) = u
        cases l <;> cases r <;> cases u <;> decide
      · rw [decide_eq_false (show ¬ qP t (x + 1) y by unfold qP; omega)]
        generalize decide (qP t (x - 1) y) = l
        generalize decide (qP t x (y - 1)) = d
        generalize decide (qP t x (y + 1)) = u
        cases l <;> cases d <;> cases u <;> decide
      · rw [decide_eq_false (show ¬ qP t x (y + 1) by unfold qP; omega)]
        generalize decide (qP t (x - 1) y) = l
        generalize decide (qP t (x + 1) y) = r
        generalize decide (qP t x (y - 1)) = d
        cases l <;> cases r <;> cases d <;> decide

/-- Time 1: every cell other than the origin and its four neighbours is ON. -/
lemma q_far1 : ∀ x y : ℤ, ((1 : ℤ) < x + y ∨ (1 : ℤ) < x - y ∨ (1 : ℤ) < y - x ∨ (1 : ℤ) < -x - y) → state 1 x y = true := by
  intro x y h
  rw [q_succ, q_zero, q_zero, q_zero, q_zero, q_zero,
    decide_eq_false (show ¬ (x = 0 ∧ y = 0) by omega),
    decide_eq_false (show ¬ (x - 1 = 0 ∧ y = 0) by omega),
    decide_eq_false (show ¬ (x + 1 = 0 ∧ y = 0) by omega),
    decide_eq_false (show ¬ (x = 0 ∧ y - 1 = 0) by omega),
    decide_eq_false (show ¬ (x = 0 ∧ y + 1 = 0) by omega)]
  decide

/-- An ON cell with four ON neighbours stays ON: the region outside the diamond is ON. -/
lemma q_far (j : ℕ) : ∀ x y : ℤ, (((j : ℤ) + 1) < x + y ∨ ((j : ℤ) + 1) < x - y ∨ ((j : ℤ) + 1) < y - x ∨ ((j : ℤ) + 1) < -x - y) → state (j + 1) x y = true := by
  induction j with
  | zero =>
    intro x y h
    exact q_far1 x y (by omega)
  | succ j ih =>
    intro x y h
    rw [q_succ, ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
      ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    decide

/-- Time 3. -/
lemma q_base : ∀ x y : ℤ, state 3 x y = decide (qP 3 x y) := by
  intro x y
  by_cases hf : ((3 : ℤ) < x + y ∨ (3 : ℤ) < x - y ∨ (3 : ℤ) < y - x ∨ (3 : ℤ) < -x - y)
  · rw [q_far 2 x y (by omega), decide_eq_true (show qP 3 x y by unfold qP; omega)]
  · have h1 : -3 ≤ x := by omega
    have h2 : x ≤ 3 := by omega
    have h3 : -3 ≤ y := by omega
    have h4 : y ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;> first | omega | decide

/-- The whole plane at every time `t ≥ 3`. -/
lemma q_all (j : ℕ) : ∀ x y : ℤ, state (j + 3) x y = decide (qP (j + 3) x y) := by
  induction j with
  | zero => exact q_base
  | succ j ih => exact q_step (j + 3) (by omega) ih

lemma q_geo (N : ℕ) : ∑ k ∈ Finset.range N, 2 ^ k + 1 = 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma q_low (n M : ℕ) (h : M ≤ n + 1) :
    ∑ k ∈ Finset.range (n + 1), (if k < M then 2 ^ k else 0) = ∑ k ∈ Finset.range M, 2 ^ k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma q_high (n M : ℕ) (h : M ≤ n + 1) :
    ∑ k ∈ Finset.range (n + 1), (if k < M then 0 else 2 ^ k) + ∑ k ∈ Finset.range M, 2 ^ k =
      ∑ k ∈ Finset.range (n + 1), 2 ^ k := by
  rw [← q_low n M h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

/-- A digit string whose 1s are exactly at the places `n - i < M`. -/
lemma q_lowd (n M : ℕ) (h : M ≤ n + 1) :
    ∑ i ∈ Finset.range (n + 1), (if n - i < M then 2 ^ (n - i) else 0) + 1 = 2 ^ M := by
  have h1 : ∑ i ∈ Finset.range (n + 1), (if n - i < M then 2 ^ (n - i) else 0) =
      ∑ k ∈ Finset.range (n + 1), (if k < M then 2 ^ k else 0) := by
    rw [← Finset.sum_range_reflect (fun k => if k < M then 2 ^ k else 0) (n + 1)]
    rfl
  rw [h1, q_low n M h]
  exact q_geo M

/-- A digit string whose 0s are exactly at the places `n - i < M`. -/
lemma q_highd (n M : ℕ) (h : M ≤ n + 1) :
    ∑ i ∈ Finset.range (n + 1), (if n - i < M then 0 else 2 ^ (n - i)) + 2 ^ M = 2 ^ (n + 1) := by
  have h1 : ∑ i ∈ Finset.range (n + 1), (if n - i < M then 0 else 2 ^ (n - i)) =
      ∑ k ∈ Finset.range (n + 1), (if k < M then 0 else 2 ^ k) := by
    rw [← Finset.sum_range_reflect (fun k => if k < M then 0 else 2 ^ k) (n + 1)]
    rfl
  rw [h1]
  have h2 := q_high n M h
  have h3 := q_geo M
  have h4 := q_geo (n + 1)
  omega

/-- The digit sum in the natural numbers. -/
def dN (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n ((i : ℤ) - (n : ℤ)) ((i : ℤ) - (n : ℤ))).toNat * 2 ^ (n - i)

lemma a_eq (n : ℕ) : a n = dN n := rfl

/-- The digit sum at the time `n = 2 * m`, `m ≥ 2`. -/
lemma q_digE (n m : ℕ) (hn : n = 2 * m) (hm : 2 ≤ m) : dN n + 2 ^ (m + 1) = 2 ^ (n + 1) := by
  obtain ⟨j, hj⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  have H : ∀ x y : ℤ, state n x y = decide (qP n x y) := by
    rw [hj]
    exact q_all j
  have e : ∀ i ∈ Finset.range (n + 1),
      (state n ((i : ℤ) - (n : ℤ)) ((i : ℤ) - (n : ℤ))).toNat * 2 ^ (n - i) =
        (if n - i < m + 1 then 0 else 2 ^ (n - i)) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [H]
    by_cases hk : n - i < m + 1
    · rw [decide_eq_false (show ¬ qP n ((i : ℤ) - (n : ℤ)) ((i : ℤ) - (n : ℤ)) by unfold qP; omega), if_pos hk]
      simp
    · rw [decide_eq_true (show qP n ((i : ℤ) - (n : ℤ)) ((i : ℤ) - (n : ℤ)) by unfold qP; omega), if_neg hk]
      simp
  unfold dN
  rw [Finset.sum_congr rfl e]
  exact q_highd n (m + 1) (by omega)

/-- The digit sum at the time `n = 2 * m + 1`, `m ≥ 1`. -/
lemma q_digO (n m : ℕ) (hn : n = 2 * m + 1) (hm : 1 ≤ m) : dN n + 2 ^ (0) = 2 ^ (n + 1) := by
  obtain ⟨j, hj⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  have H : ∀ x y : ℤ, state n x y = decide (qP n x y) := by
    rw [hj]
    exact q_all j
  have e : ∀ i ∈ Finset.range (n + 1),
      (state n ((i : ℤ) - (n : ℤ)) ((i : ℤ) - (n : ℤ))).toNat * 2 ^ (n - i) =
        (if n - i < 0 then 0 else 2 ^ (n - i)) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [H]
    by_cases hk : n - i < 0
    · rw [decide_eq_false (show ¬ qP n ((i : ℤ) - (n : ℤ)) ((i : ℤ) - (n : ℤ)) by unfold qP; omega), if_pos hk]
      simp
    · rw [decide_eq_true (show qP n ((i : ℤ) - (n : ℤ)) ((i : ℤ) - (n : ℤ)) by unfold qP; omega), if_neg hk]
      simp
  unfold dN
  rw [Finset.sum_congr rfl e]
  exact q_highd n (0) (by omega)

lemma q_d_0 : dN 0 = 1 := by decide
lemma q_d_1 : dN 1 = 2 := by decide
lemma q_d_2 : dN 2 = 5 := by decide
lemma q_d_3 : dN 3 = 15 := by
  have h := q_digO 3 1 (by norm_num) (by norm_num)
  rw [show (2 : ℕ) ^ (0) = 1 by norm_num, show (2 : ℕ) ^ (3 + 1) = 16 by norm_num] at h
  generalize dN 3 = d at h ⊢
  omega
lemma q_d_4 : dN 4 = 24 := by
  have h := q_digE 4 2 (by norm_num) (by norm_num)
  rw [show (2 : ℕ) ^ (2 + 1) = 8 by norm_num, show (2 : ℕ) ^ (4 + 1) = 32 by norm_num] at h
  generalize dN 4 = d at h ⊢
  omega
lemma q_d_5 : dN 5 = 63 := by
  have h := q_digO 5 2 (by norm_num) (by norm_num)
  rw [show (2 : ℕ) ^ (0) = 1 by norm_num, show (2 : ℕ) ^ (5 + 1) = 64 by norm_num] at h
  generalize dN 5 = d at h ⊢
  omega
lemma q_d_6 : dN 6 = 112 := by
  have h := q_digE 6 3 (by norm_num) (by norm_num)
  rw [show (2 : ℕ) ^ (3 + 1) = 16 by norm_num, show (2 : ℕ) ^ (6 + 1) = 128 by norm_num] at h
  generalize dN 6 = d at h ⊢
  omega
lemma q_d_7 : dN 7 = 255 := by
  have h := q_digO 7 3 (by norm_num) (by norm_num)
  rw [show (2 : ℕ) ^ (0) = 1 by norm_num, show (2 : ℕ) ^ (7 + 1) = 256 by norm_num] at h
  generalize dN 7 = d at h ⊢
  omega
lemma a0 : a 0 = 1 := by
  rw [a_eq]
  exact q_d_0
lemma a1 : a 1 = 2 := by
  rw [a_eq]
  exact q_d_1
lemma a2 : a 2 = 5 := by
  rw [a_eq]
  exact q_d_2
lemma a3 : a 3 = 15 := by
  rw [a_eq]
  exact q_d_3
lemma a4 : a 4 = 24 := by
  rw [a_eq]
  exact q_d_4
lemma a5 : a 5 = 63 := by
  rw [a_eq]
  exact q_d_5
lemma a6 : a 6 = 112 := by
  rw [a_eq]
  exact q_d_6
lemma a7 : a 7 = 255 := by
  rw [a_eq]
  exact q_d_7

/-- The recurrence, from index 8 on. -/
lemma q_rec (k : ℕ) : (a (k + 8) : ℤ) = 2 * a (k + 7) + 3 * a (k + 6) - 6 * a (k + 5) - 2 * a (k + 4) + 4 * a (k + 3) := by
  rw [a_eq, a_eq, a_eq, a_eq, a_eq, a_eq]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have h8 : dN (2 * j + 8) + 32 * 2 ^ j = 512 * 2 ^ (2 * j) := by
      have h := q_digE (2 * j + 8) (j + 4) (by omega) (by omega)
      rw [show (2 : ℕ) ^ ((j + 4) + 1) = 32 * 2 ^ j by ring, show (2 : ℕ) ^ (2 * j + 8 + 1) = 512 * 2 ^ (2 * j) by ring] at h
      exact h
    have h7 : dN (2 * j + 7) + 1 = 256 * 2 ^ (2 * j) := by
      have h := q_digO (2 * j + 7) (j + 3) (by omega) (by omega)
      rw [show (2 : ℕ) ^ (0) = 1 by norm_num, show (2 : ℕ) ^ (2 * j + 7 + 1) = 256 * 2 ^ (2 * j) by ring] at h
      exact h
    have h6 : dN (2 * j + 6) + 16 * 2 ^ j = 128 * 2 ^ (2 * j) := by
      have h := q_digE (2 * j + 6) (j + 3) (by omega) (by omega)
      rw [show (2 : ℕ) ^ ((j + 3) + 1) = 16 * 2 ^ j by ring, show (2 : ℕ) ^ (2 * j + 6 + 1) = 128 * 2 ^ (2 * j) by ring] at h
      exact h
    have h5 : dN (2 * j + 5) + 1 = 64 * 2 ^ (2 * j) := by
      have h := q_digO (2 * j + 5) (j + 2) (by omega) (by omega)
      rw [show (2 : ℕ) ^ (0) = 1 by norm_num, show (2 : ℕ) ^ (2 * j + 5 + 1) = 64 * 2 ^ (2 * j) by ring] at h
      exact h
    have h4 : dN (2 * j + 4) + 8 * 2 ^ j = 32 * 2 ^ (2 * j) := by
      have h := q_digE (2 * j + 4) (j + 2) (by omega) (by omega)
      rw [show (2 : ℕ) ^ ((j + 2) + 1) = 8 * 2 ^ j by ring, show (2 : ℕ) ^ (2 * j + 4 + 1) = 32 * 2 ^ (2 * j) by ring] at h
      exact h
    have h3 : dN (2 * j + 3) + 1 = 16 * 2 ^ (2 * j) := by
      have h := q_digO (2 * j + 3) (j + 1) (by omega) (by omega)
      rw [show (2 : ℕ) ^ (0) = 1 by norm_num, show (2 : ℕ) ^ (2 * j + 3 + 1) = 16 * 2 ^ (2 * j) by ring] at h
      exact h
    generalize (2 : ℕ) ^ j = P at h8 h7 h6 h5 h4 h3
    generalize (2 : ℕ) ^ (2 * j) = Q at h8 h7 h6 h5 h4 h3
    generalize dN (2 * j + 8) = d8 at h8 ⊢
    generalize dN (2 * j + 7) = d7 at h7 ⊢
    generalize dN (2 * j + 6) = d6 at h6 ⊢
    generalize dN (2 * j + 5) = d5 at h5 ⊢
    generalize dN (2 * j + 4) = d4 at h4 ⊢
    generalize dN (2 * j + 3) = d3 at h3 ⊢
    linarith
  · have h8 : dN (2 * j + 1 + 8) + 1 = 1024 * 2 ^ (2 * j) := by
      have h := q_digO (2 * j + 1 + 8) (j + 4) (by omega) (by omega)
      rw [show (2 : ℕ) ^ (0) = 1 by norm_num, show (2 : ℕ) ^ (2 * j + 1 + 8 + 1) = 1024 * 2 ^ (2 * j) by ring] at h
      exact h
    have h7 : dN (2 * j + 1 + 7) + 32 * 2 ^ j = 512 * 2 ^ (2 * j) := by
      have h := q_digE (2 * j + 1 + 7) (j + 4) (by omega) (by omega)
      rw [show (2 : ℕ) ^ ((j + 4) + 1) = 32 * 2 ^ j by ring, show (2 : ℕ) ^ (2 * j + 1 + 7 + 1) = 512 * 2 ^ (2 * j) by ring] at h
      exact h
    have h6 : dN (2 * j + 1 + 6) + 1 = 256 * 2 ^ (2 * j) := by
      have h := q_digO (2 * j + 1 + 6) (j + 3) (by omega) (by omega)
      rw [show (2 : ℕ) ^ (0) = 1 by norm_num, show (2 : ℕ) ^ (2 * j + 1 + 6 + 1) = 256 * 2 ^ (2 * j) by ring] at h
      exact h
    have h5 : dN (2 * j + 1 + 5) + 16 * 2 ^ j = 128 * 2 ^ (2 * j) := by
      have h := q_digE (2 * j + 1 + 5) (j + 3) (by omega) (by omega)
      rw [show (2 : ℕ) ^ ((j + 3) + 1) = 16 * 2 ^ j by ring, show (2 : ℕ) ^ (2 * j + 1 + 5 + 1) = 128 * 2 ^ (2 * j) by ring] at h
      exact h
    have h4 : dN (2 * j + 1 + 4) + 1 = 64 * 2 ^ (2 * j) := by
      have h := q_digO (2 * j + 1 + 4) (j + 2) (by omega) (by omega)
      rw [show (2 : ℕ) ^ (0) = 1 by norm_num, show (2 : ℕ) ^ (2 * j + 1 + 4 + 1) = 64 * 2 ^ (2 * j) by ring] at h
      exact h
    have h3 : dN (2 * j + 1 + 3) + 8 * 2 ^ j = 32 * 2 ^ (2 * j) := by
      have h := q_digE (2 * j + 1 + 3) (j + 2) (by omega) (by omega)
      rw [show (2 : ℕ) ^ ((j + 2) + 1) = 8 * 2 ^ j by ring, show (2 : ℕ) ^ (2 * j + 1 + 3 + 1) = 32 * 2 ^ (2 * j) by ring] at h
      exact h
    generalize (2 : ℕ) ^ j = P at h8 h7 h6 h5 h4 h3
    generalize (2 : ℕ) ^ (2 * j) = Q at h8 h7 h6 h5 h4 h3
    generalize dN (2 * j + 1 + 8) = d8 at h8 ⊢
    generalize dN (2 * j + 1 + 7) = d7 at h7 ⊢
    generalize dN (2 * j + 1 + 6) = d6 at h6 ⊢
    generalize dN (2 * j + 1 + 5) = d5 at h5 ⊢
    generalize dN (2 * j + 1 + 4) = d4 at h4 ⊢
    generalize dN (2 * j + 1 + 3) = d3 at h3 ⊢
    linarith

/-- The closed form at even `n ≥ 4`. -/
lemma q_cloE (n : ℕ) (h2 : 2 < n) (hp : n % 2 = 0) : a n = 2 ^ (n / 2 + 1) * (2 ^ (n / 2) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have e : 2 * m / 2 = m := by omega
  have h := q_digE (2 * m) m rfl (by omega)
  rw [show (2 : ℕ) ^ (2 * m + 1) = 2 ^ (m + 1) * 2 ^ m by ring] at h
  obtain ⟨p, hp2⟩ : ∃ p, 2 ^ m = p + 1 := ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
  rw [a_eq, e, hp2, Nat.add_sub_cancel]
  rw [hp2] at h
  generalize dN (2 * m) = d at h ⊢
  generalize (2 : ℕ) ^ (m + 1) = Q at h ⊢
  have h3 : Q * (p + 1) = Q * p + Q := by ring
  omega

/-- The closed form at odd `n ≥ 3`. -/
lemma q_cloO (n : ℕ) (h2 : 2 < n) (hp : n % 2 = 1) : a n = 2 ^ (n + 1) - 1 := by
  have h := q_digO n (n / 2) (by omega) (by omega)
  rw [a_eq]
  rw [show (2 : ℕ) ^ (0) = 1 by norm_num] at h
  omega

end A290527Corrected

open OMA.S_oeis_a290527 A290527Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a290527.main := by
  refine ⟨?_, q_cloE, q_cloO, ?_⟩
  · have el : ∀ S : PowerSeries ℤ, S * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 - 2 * X ^ 2) : PowerSeries ℤ) =
        C (1 : ℤ) * (S * X ^ 0) + C (-2 : ℤ) * (S * X ^ 1) + C (-3 : ℤ) * (S * X ^ 2) + C (6 : ℤ) * (S * X ^ 3) + C (2 : ℤ) * (S * X ^ 4) + C (-4 : ℤ) * (S * X ^ 5) := by
      intro S
      simp only [map_neg, map_one, map_ofNat]
      ring
    have er : (1 - 2 * X ^ 2 + 5 * X ^ 3 - 7 * X ^ 4 + 6 * X ^ 6 - 4 * X ^ 7 : PowerSeries ℤ) =
        C (1 : ℤ) * X ^ 0 + C (-2 : ℤ) * X ^ 2 + C (5 : ℤ) * X ^ 3 + C (-7 : ℤ) * X ^ 4 + C (6 : ℤ) * X ^ 6 + C (-4 : ℤ) * X ^ 7 := by
      simp only [map_neg, map_one, map_ofNat]
      ring
    rw [el, er]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
    rcases Nat.lt_or_ge n 8 with h | h
    · interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      have e1 : m + 8 - 1 = m + 7 := by omega
      have e2 : m + 8 - 2 = m + 6 := by omega
      have e3 : m + 8 - 3 = m + 5 := by omega
      have e4 : m + 8 - 4 = m + 4 := by omega
      have e5 : m + 8 - 5 = m + 3 := by omega
      have e6 : m + 8 - 6 = m + 2 := by omega
      have e7 : m + 8 - 7 = m + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7]
      have hr := q_rec m
      norm_num [coeff_C]
      linarith
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    have e1 : k + 8 - 1 = k + 7 := by omega
    have e2 : k + 8 - 2 = k + 6 := by omega
    have e3 : k + 8 - 3 = k + 5 := by omega
    have e4 : k + 8 - 4 = k + 4 := by omega
    have e5 : k + 8 - 5 = k + 3 := by omega
    rw [e1, e2, e3, e4, e5]
    exact q_rec k

