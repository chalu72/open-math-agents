import OMAStatements.S_oeis_a282414

import Mathlib

/-!
# OEIS A282414 (2D Rule 467, the x-axis read in base 2)

The whole plane is not described. Two general facts are used: the light cone (outside the diamond
`|x| + |y| ≤ n` every cell has the background value) and the symmetry `y ↦ -y`, which makes the
two vertical neighbours of an axis cell equal. With them the axis is shown to be ON on `[-n, n]`
at even stages `n ≥ 2` and OFF at odd stages, which gives the closed forms, the recurrence for
`n > 5` and the generating function.
-/

namespace A282414Corrected
open OMA.S_oeis_a282414 PowerSeries

/-- The local rule: bit `c + 2 s` of 467, where `s` is the number of ON neighbours. -/
def q467_nx (c l r d u : Bool) : Bool :=
  Nat.testBit 467 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma q467_succ (n : ℕ) (x y : ℤ) : state (n + 1) x y =
    q467_nx (state n x y) (state n (x - 1) y) (state n (x + 1) y) (state n x (y - 1))
      (state n x (y + 1)) := rfl

lemma q467_zero (x y : ℤ) : state 0 x y = decide (x = 0 ∧ y = 0) := rfl

/-- Light cone: outside the diamond `|x| + |y| ≤ n` every cell has the background value,
which is OFF at even and ON at odd stages. -/
lemma q467_far (n : ℕ) : ∀ x y : ℤ,
    ((n : ℤ) < x + y ∨ (n : ℤ) < x - y ∨ (n : ℤ) < y - x ∨ (n : ℤ) < -x - y) →
    state n x y = decide (n % 2 = 1) := by
  induction n with
  | zero =>
    intro x y h
    have h1 : decide (x = 0 ∧ y = 0) = false := decide_eq_false (by omega)
    have h2 : decide (0 % 2 = 1) = false := by decide
    rw [q467_zero, h1, h2]
  | succ n ih =>
    intro x y h
    rw [q467_succ, ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
      ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
    · have e1 : decide (n % 2 = 1) = false := decide_eq_false (by omega)
      have e2 : decide ((n + 1) % 2 = 1) = true := decide_eq_true (by omega)
      rw [e1, e2]
      decide
    · have e1 : decide (n % 2 = 1) = true := decide_eq_true (by omega)
      have e2 : decide ((n + 1) % 2 = 1) = false := decide_eq_false (by omega)
      rw [e1, e2]
      decide

/-- The pattern is symmetric under the reflection `y ↦ -y`. -/
lemma q467_sym (n : ℕ) : ∀ x y : ℤ, state n x (-y) = state n x y := by
  induction n with
  | zero =>
    intro x y
    rw [q467_zero, q467_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    have h1 : state n x (-y - 1) = state n x (y + 1) := by
      rw [show -y - 1 = -(y + 1) by ring]
      exact ih x (y + 1)
    have h2 : state n x (-y + 1) = state n x (y - 1) := by
      rw [show -y + 1 = -(y - 1) by ring]
      exact ih x (y - 1)
    rw [q467_succ, q467_succ, ih x y, ih (x - 1) y, ih (x + 1) y, h1, h2]
    unfold q467_nx
    congr 1
    omega

/-- On the x-axis the two vertical neighbours are equal. -/
lemma q467_ax (n : ℕ) (x : ℤ) : state (n + 1) x 0 =
    q467_nx (state n x 0) (state n (x - 1) 0) (state n (x + 1) 0) (state n x 1) (state n x 1) := by
  have h : state n x (0 - 1) = state n x (0 + 1) := by
    rw [show (0 : ℤ) - 1 = -(0 + 1) by norm_num]
    exact q467_sym n x (0 + 1)
  rw [q467_succ, h, show (0 : ℤ) + 1 = 1 by norm_num]

lemma q467_row2 (x : ℤ) : state 2 x 0 = decide (-((2 * 0 + 2 : ℕ) : ℤ) ≤ x ∧ x ≤ ((2 * 0 + 2 : ℕ) : ℤ)) := by
  rcases (by omega : (x < -2 ∨ 2 < x) ∨ (-2 ≤ x ∧ x ≤ 2)) with h | ⟨h1, h2⟩
  · have ht : decide (-((2 * 0 + 2 : ℕ) : ℤ) ≤ x ∧ x ≤ ((2 * 0 + 2 : ℕ) : ℤ)) = false :=
      decide_eq_false (by omega)
    have h2 : decide (2 % 2 = 1) = false := by decide
    rw [q467_far 2 x 0 (by omega), ht, h2]
  · interval_cases x <;> decide

/-- A full even row (ON exactly on `[-n, n]`) is followed by an empty row (OFF exactly on `[-n-1, n+1]`). -/
lemma q467_EO (n : ℕ) (hn : n % 2 = 0) (h1n : 1 ≤ n)
    (h : ∀ x : ℤ, state n x 0 = decide (-(n : ℤ) ≤ x ∧ x ≤ (n : ℤ))) :
    ∀ x : ℤ, state (n + 1) x 0 = decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) := by
  intro x
  rcases (by omega : (x < -((n : ℤ) + 1) ∨ (n : ℤ) + 1 < x) ∨ x = -((n : ℤ) + 1) ∨ x = -(n : ℤ) ∨
      (-(n : ℤ) < x ∧ x < (n : ℤ)) ∨ x = (n : ℤ) ∨ x = (n : ℤ) + 1) with hx | hx | hx | hx | hx | hx
  · have ht : decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) = true :=
      decide_eq_true (by omega)
    have hb : decide ((n + 1) % 2 = 1) = true := decide_eq_true (by omega)
    rw [q467_far (n + 1) x 0 (by omega), ht, hb]
  · -- x = -((n : ℤ) + 1)
    have hc : state n (x) 0 = false := by
      rw [h (x)]
      exact decide_eq_false (by omega)
    have hl : state n (x - 1) 0 = false := by
      rw [h (x - 1)]
      exact decide_eq_false (by omega)
    have hr : state n (x + 1) 0 = true := by
      rw [h (x + 1)]
      exact decide_eq_true (by omega)
    have ht : decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) = false :=
      decide_eq_false (by omega)
    have hu : state n x 1 = false := by
      rw [q467_far n x 1 (by omega)]
      exact decide_eq_false (by omega)
    rw [q467_ax, hc, hl, hr, hu, ht]
    decide
  · -- x = -(n : ℤ)
    have hc : state n (x) 0 = true := by
      rw [h (x)]
      exact decide_eq_true (by omega)
    have hl : state n (x - 1) 0 = false := by
      rw [h (x - 1)]
      exact decide_eq_false (by omega)
    have hr : state n (x + 1) 0 = true := by
      rw [h (x + 1)]
      exact decide_eq_true (by omega)
    have ht : decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) = false :=
      decide_eq_false (by omega)
    have hu : state n x 1 = false := by
      rw [q467_far n x 1 (by omega)]
      exact decide_eq_false (by omega)
    rw [q467_ax, hc, hl, hr, hu, ht]
    decide
  · -- (-(n : ℤ) < x ∧ x < (n : ℤ))
    have hc : state n (x) 0 = true := by
      rw [h (x)]
      exact decide_eq_true (by omega)
    have hl : state n (x - 1) 0 = true := by
      rw [h (x - 1)]
      exact decide_eq_true (by omega)
    have hr : state n (x + 1) 0 = true := by
      rw [h (x + 1)]
      exact decide_eq_true (by omega)
    have ht : decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) = false :=
      decide_eq_false (by omega)
    rw [q467_ax, hc, hl, hr, ht]
    generalize state n x 1 = u
    cases u <;> decide
  · -- x = (n : ℤ)
    have hc : state n (x) 0 = true := by
      rw [h (x)]
      exact decide_eq_true (by omega)
    have hl : state n (x - 1) 0 = true := by
      rw [h (x - 1)]
      exact decide_eq_true (by omega)
    have hr : state n (x + 1) 0 = false := by
      rw [h (x + 1)]
      exact decide_eq_false (by omega)
    have ht : decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) = false :=
      decide_eq_false (by omega)
    have hu : state n x 1 = false := by
      rw [q467_far n x 1 (by omega)]
      exact decide_eq_false (by omega)
    rw [q467_ax, hc, hl, hr, hu, ht]
    decide
  · -- x = (n : ℤ) + 1
    have hc : state n (x) 0 = false := by
      rw [h (x)]
      exact decide_eq_false (by omega)
    have hl : state n (x - 1) 0 = true := by
      rw [h (x - 1)]
      exact decide_eq_true (by omega)
    have hr : state n (x + 1) 0 = false := by
      rw [h (x + 1)]
      exact decide_eq_false (by omega)
    have ht : decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) = false :=
      decide_eq_false (by omega)
    have hu : state n x 1 = false := by
      rw [q467_far n x 1 (by omega)]
      exact decide_eq_false (by omega)
    rw [q467_ax, hc, hl, hr, hu, ht]
    decide

/-- An empty odd row (OFF exactly on `[-n, n]`) is followed by a full row (ON exactly on `[-n-1, n+1]`). -/
lemma q467_OE (n : ℕ) (hn : n % 2 = 1) (_h1n : 1 ≤ n)
    (h : ∀ x : ℤ, state n x 0 = decide (x < -(n : ℤ) ∨ (n : ℤ) < x)) :
    ∀ x : ℤ, state (n + 1) x 0 = decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) := by
  intro x
  rcases (by omega : (x < -((n : ℤ) + 1) ∨ (n : ℤ) + 1 < x) ∨ x = -((n : ℤ) + 1) ∨ x = -(n : ℤ) ∨
      (-(n : ℤ) < x ∧ x < (n : ℤ)) ∨ x = (n : ℤ) ∨ x = (n : ℤ) + 1) with hx | hx | hx | hx | hx | hx
  · have ht : decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) = false :=
      decide_eq_false (by omega)
    have hb : decide ((n + 1) % 2 = 1) = false := decide_eq_false (by omega)
    rw [q467_far (n + 1) x 0 (by omega), ht, hb]
  · -- x = -((n : ℤ) + 1)
    have hc : state n (x) 0 = true := by
      rw [h (x)]
      exact decide_eq_true (by omega)
    have hl : state n (x - 1) 0 = true := by
      rw [h (x - 1)]
      exact decide_eq_true (by omega)
    have hr : state n (x + 1) 0 = false := by
      rw [h (x + 1)]
      exact decide_eq_false (by omega)
    have ht : decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) = true :=
      decide_eq_true (by omega)
    have hu : state n x 1 = true := by
      rw [q467_far n x 1 (by omega)]
      exact decide_eq_true (by omega)
    rw [q467_ax, hc, hl, hr, hu, ht]
    decide
  · -- x = -(n : ℤ)
    have hc : state n (x) 0 = false := by
      rw [h (x)]
      exact decide_eq_false (by omega)
    have hl : state n (x - 1) 0 = true := by
      rw [h (x - 1)]
      exact decide_eq_true (by omega)
    have hr : state n (x + 1) 0 = false := by
      rw [h (x + 1)]
      exact decide_eq_false (by omega)
    have ht : decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) = true :=
      decide_eq_true (by omega)
    have hu : state n x 1 = true := by
      rw [q467_far n x 1 (by omega)]
      exact decide_eq_true (by omega)
    rw [q467_ax, hc, hl, hr, hu, ht]
    decide
  · -- (-(n : ℤ) < x ∧ x < (n : ℤ))
    have hc : state n (x) 0 = false := by
      rw [h (x)]
      exact decide_eq_false (by omega)
    have hl : state n (x - 1) 0 = false := by
      rw [h (x - 1)]
      exact decide_eq_false (by omega)
    have hr : state n (x + 1) 0 = false := by
      rw [h (x + 1)]
      exact decide_eq_false (by omega)
    have ht : decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) = true :=
      decide_eq_true (by omega)
    rw [q467_ax, hc, hl, hr, ht]
    generalize state n x 1 = u
    cases u <;> decide
  · -- x = (n : ℤ)
    have hc : state n (x) 0 = false := by
      rw [h (x)]
      exact decide_eq_false (by omega)
    have hl : state n (x - 1) 0 = false := by
      rw [h (x - 1)]
      exact decide_eq_false (by omega)
    have hr : state n (x + 1) 0 = true := by
      rw [h (x + 1)]
      exact decide_eq_true (by omega)
    have ht : decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) = true :=
      decide_eq_true (by omega)
    have hu : state n x 1 = true := by
      rw [q467_far n x 1 (by omega)]
      exact decide_eq_true (by omega)
    rw [q467_ax, hc, hl, hr, hu, ht]
    decide
  · -- x = (n : ℤ) + 1
    have hc : state n (x) 0 = true := by
      rw [h (x)]
      exact decide_eq_true (by omega)
    have hl : state n (x - 1) 0 = false := by
      rw [h (x - 1)]
      exact decide_eq_false (by omega)
    have hr : state n (x + 1) 0 = true := by
      rw [h (x + 1)]
      exact decide_eq_true (by omega)
    have ht : decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) = true :=
      decide_eq_true (by omega)
    have hu : state n x 1 = true := by
      rw [q467_far n x 1 (by omega)]
      exact decide_eq_true (by omega)
    rw [q467_ax, hc, hl, hr, hu, ht]
    decide

/-- The x-axis from stage 2 on: full at even stages, empty at odd stages. -/
lemma q467_rows (j : ℕ) :
    (∀ x : ℤ, state (2 * j + 2) x 0 =
      decide (-((2 * j + 2 : ℕ) : ℤ) ≤ x ∧ x ≤ ((2 * j + 2 : ℕ) : ℤ))) ∧
    (∀ x : ℤ, state (2 * j + 2 + 1) x 0 =
      decide (x < -((2 * j + 2 + 1 : ℕ) : ℤ) ∨ ((2 * j + 2 + 1 : ℕ) : ℤ) < x)) := by
  induction j with
  | zero =>
    have hA : ∀ x : ℤ, state (2 * 0 + 2) x 0 =
        decide (-((2 * 0 + 2 : ℕ) : ℤ) ≤ x ∧ x ≤ ((2 * 0 + 2 : ℕ) : ℤ)) := q467_row2
    exact ⟨hA, q467_EO (2 * 0 + 2) (by norm_num) (by norm_num) hA⟩
  | succ j ih =>
    have hA : ∀ x : ℤ, state (2 * (j + 1) + 2) x 0 =
        decide (-((2 * (j + 1) + 2 : ℕ) : ℤ) ≤ x ∧ x ≤ ((2 * (j + 1) + 2 : ℕ) : ℤ)) := by
      have e : 2 * (j + 1) + 2 = 2 * j + 2 + 1 + 1 := by ring
      rw [e]
      exact q467_OE (2 * j + 2 + 1) (by omega) (by omega) ih.2
    exact ⟨hA, q467_EO (2 * (j + 1) + 2) (by omega) (by omega) hA⟩

lemma q_geo (N : ℕ) : ∑ k ∈ Finset.range N, 2 ^ k + 1 = 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma q_geo_rev (n : ℕ) : ∑ i ∈ Finset.range (n + 1), 2 ^ (n - i) + 1 = 2 ^ (n + 1) := by
  have h : ∑ i ∈ Finset.range (n + 1), 2 ^ (n - i) = ∑ k ∈ Finset.range (n + 1), 2 ^ k := by
    rw [← Finset.sum_range_reflect (fun k => 2 ^ k) (n + 1)]
    rfl
  rw [h]
  exact q_geo (n + 1)

/-- Even stages from 2 on: all `n + 1` digits are 1. -/
lemma q_aE (j : ℕ) : a (2 * j + 2) + 1 = 2 ^ (2 * j + 2 + 1) := by
  unfold a
  have e : ∀ i ∈ Finset.range (2 * j + 2 + 1),
      (state (2 * j + 2) ((i : ℤ)) 0).toNat * 2 ^ (2 * j + 2 - i) = 2 ^ (2 * j + 2 - i) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state (2 * j + 2) ((i : ℤ)) 0 = true := by
      rw [(q467_rows j).1]
      exact decide_eq_true (by omega)
    rw [hs]
    simp
  rw [Finset.sum_congr rfl e]
  exact q_geo_rev (2 * j + 2)

/-- Odd stages from 3 on: all digits are 0. -/
lemma q_aO (j : ℕ) : a (2 * j + 2 + 1) = 0 := by
  unfold a
  apply Finset.sum_eq_zero
  intro i hi
  have h := Finset.mem_range.mp hi
  have hs : state (2 * j + 2 + 1) ((i : ℤ)) 0 = false := by
    rw [(q467_rows j).2]
    exact decide_eq_false (by omega)
  rw [hs]
  simp

lemma q_a0 : a 0 = 1 := by decide
lemma q_a1 : a 1 = 2 := by decide
lemma q_a2 : a 2 = 7 := by
  have h := q_aE 0
  norm_num at h
  omega
lemma q_a3 : a 3 = 0 := q_aO 0
lemma q_a4 : a 4 = 31 := by
  have h : a 4 + 1 = 2 ^ (2 * 1 + 2 + 1) := q_aE 1
  norm_num at h
  omega
lemma q_a5 : a 5 = 0 := q_aO 1

/-- Even stages from 2 on: all `n + 1` digits are 1. -/
lemma q_bE (j : ℕ) : a282413 (2 * j + 2) + 1 = 2 ^ (2 * j + 2 + 1) := by
  unfold a282413
  have e : ∀ i ∈ Finset.range (2 * j + 2 + 1),
      (state (2 * j + 2) ((i : ℤ) - ((2 * j + 2 : ℕ) : ℤ)) 0).toNat * 2 ^ (2 * j + 2 - i) = 2 ^ (2 * j + 2 - i) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state (2 * j + 2) ((i : ℤ) - ((2 * j + 2 : ℕ) : ℤ)) 0 = true := by
      rw [(q467_rows j).1]
      exact decide_eq_true (by omega)
    rw [hs]
    simp
  rw [Finset.sum_congr rfl e]
  exact q_geo_rev (2 * j + 2)

/-- Odd stages from 3 on: all digits are 0. -/
lemma q_bO (j : ℕ) : a282413 (2 * j + 2 + 1) = 0 := by
  unfold a282413
  apply Finset.sum_eq_zero
  intro i hi
  have h := Finset.mem_range.mp hi
  have hs : state (2 * j + 2 + 1) ((i : ℤ) - ((2 * j + 2 + 1 : ℕ) : ℤ)) 0 = false := by
    rw [(q467_rows j).2]
    exact decide_eq_false (by omega)
  rw [hs]
  simp

lemma q_b0 : a282413 0 = 1 := by decide
lemma q_b1 : a282413 1 = 1 := by decide
lemma q_b2 : a282413 2 = 7 := by
  have h := q_bE 0
  norm_num at h
  omega
lemma q_b3 : a282413 3 = 0 := q_bO 0
lemma q_b4 : a282413 4 = 31 := by
  have h : a282413 4 + 1 = 2 ^ (2 * 1 + 2 + 1) := q_bE 1
  norm_num at h
  omega
lemma q_b5 : a282413 5 = 0 := q_bO 1

lemma q_rec (m : ℕ) : (a (m + 6) : ℤ) = 5 * a (m + 4) - 4 * a (m + 2) := by
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · have h1 : a (2 * i + 6) + 1 = 2 ^ (2 * (i + 2) + 2 + 1) := q_aE (i + 2)
    have h2 : a (2 * i + 4) + 1 = 2 ^ (2 * (i + 1) + 2 + 1) := q_aE (i + 1)
    have h3 : a (2 * i + 2) + 1 = 2 ^ (2 * i + 2 + 1) := q_aE i
    have e1 : (2 : ℕ) ^ (2 * (i + 2) + 2 + 1) = 16 * 2 ^ (2 * i + 2 + 1) := by ring
    have e2 : (2 : ℕ) ^ (2 * (i + 1) + 2 + 1) = 4 * 2 ^ (2 * i + 2 + 1) := by ring
    rw [e1] at h1
    rw [e2] at h2
    omega
  · have h1 : a (2 * i + 1 + 6) = 0 := q_aO (i + 2)
    have h2 : a (2 * i + 1 + 4) = 0 := q_aO (i + 1)
    have h3 : a (2 * i + 1 + 2) = 0 := q_aO i
    rw [h1, h2, h3]
    norm_num

end A282414Corrected

open OMA.S_oeis_a282414 A282414Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a282414.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn he
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 2 := ⟨(n - 2) / 2, by omega⟩
    have h := q_aE j
    have hz : ((a (2 * j + 2) : ℕ) : ℤ) + 1 = 2 ^ (2 * j + 2 + 1) := by exact_mod_cast h
    linarith
  · intro n hn ho
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 2 + 1 := ⟨(n - 3) / 2, by omega⟩
    exact q_aO j
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have e1 : m + 6 - 2 = m + 4 := by omega
    have e2 : m + 6 - 4 = m + 2 := by omega
    rw [e1, e2]
    exact q_rec m
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) : ℤ⟦X⟧) =
        1 - C 5 * X ^ 2 + C 4 * X ^ 4 := by
      rw [← hC 5, ← hC 4]
      ring
    have h2 : (1 + 2 * X + 2 * X ^ 2 - 10 * X ^ 3 + 8 * X ^ 5 : ℤ⟦X⟧) =
        1 + C 2 * X ^ 1 + C 2 * X ^ 2 - C 10 * X ^ 3 + C 8 * X ^ 5 := by
      rw [← hC 2, ← hC 10, ← hC 8]
      ring
    rw [h1, h2, mul_add, mul_sub, mul_one,
      mul_left_comm (mk fun n => (a n : ℤ)) (C 5) (X ^ 2),
      mul_left_comm (mk fun n => (a n : ℤ)) (C 4) (X ^ 4)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C,
      coeff_mk]
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> simp [q_a0, q_a1, q_a2, q_a3, q_a4, q_a5]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have e1 : m + 6 - 2 = m + 4 := by omega
      have e2 : m + 6 - 4 = m + 2 := by omega
      simp only [e1, e2]
      have hr := q_rec m
      simp
      linarith
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · have h1 := q_aE j
      have h2 := q_bE j
      omega
    · have h1 : a (2 * j + 1 + 2) = 0 := q_aO j
      rw [h1]
      exact (q_bO j).symm

