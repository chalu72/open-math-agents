import OMAStatements.S_oeis_a282915

import Mathlib

/-!
# OEIS A282915 (2D Rule 529, x-axis): g.f. and recurrence for n > 10

The whole plane is not described. A strip invariant (tables of cells at fixed offsets from the tip in the rows
`y = 0..3`, one per residue of `t` mod 4, and a part of period 4 in `x` on the axis behind the tip) is shown to
reproduce itself from `t = 4` on.
-/

namespace A282915Corrected
open OMA.S_oeis_a282915 PowerSeries

/-- The local rule: bit `c + 2 s` of 529, where `s` is the number of ON neighbours. -/
def nx (c l r d u : Bool) : Bool :=
  Nat.testBit 529 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma q_succ (n : ℕ) (x y : ℤ) : state (n + 1) x y =
    nx (state n x y) (state n (x - 1) y) (state n (x + 1) y) (state n x (y - 1))
      (state n x (y + 1)) := rfl

lemma q_zero (x y : ℤ) : state 0 x y = decide (x = 0 ∧ y = 0) := rfl

lemma q_far1 (n : ℕ) : ∀ x y : ℤ,
    ((n : ℤ) + 1 < x + y ∨ (n : ℤ) + 1 < x - y ∨ (n : ℤ) + 1 < y - x ∨ (n : ℤ) + 1 < -x - y) →
    state (n + 1) x y = true := by
  induction n with
  | zero =>
    intro x y h
    have h1 : state 0 x y = false := by
      rw [q_zero]
      exact decide_eq_false (by omega)
    have h2 : state 0 (x - 1) y = false := by
      rw [q_zero]
      exact decide_eq_false (by omega)
    have h3 : state 0 (x + 1) y = false := by
      rw [q_zero]
      exact decide_eq_false (by omega)
    have h4 : state 0 x (y - 1) = false := by
      rw [q_zero]
      exact decide_eq_false (by omega)
    have h5 : state 0 x (y + 1) = false := by
      rw [q_zero]
      exact decide_eq_false (by omega)
    rw [q_succ, h1, h2, h3, h4, h5]
    decide
  | succ n ih =>
    intro x y h
    rw [q_succ, ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
      ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    decide

/-- Light cone: from stage 1 on, every cell outside the diamond `|x| + |y| ≤ n` is ON (the background). -/
lemma q_far (n : ℕ) (hn : 1 ≤ n) (x y : ℤ)
    (h : (n : ℤ) < x + y ∨ (n : ℤ) < x - y ∨ (n : ℤ) < y - x ∨ (n : ℤ) < -x - y) :
    state n x y = true := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact q_far1 m x y (by omega)

/-- The pattern is symmetric under the reflection `y ↦ -y`. -/
lemma q_symY (n : ℕ) : ∀ x y : ℤ, state n x (-y) = state n x y := by
  induction n with
  | zero =>
    intro x y
    rw [q_zero, q_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    have h1 : state n x (-y - 1) = state n x (y + 1) := by
      rw [show -y - 1 = -(y + 1) by ring]
      exact ih x (y + 1)
    have h2 : state n x (-y + 1) = state n x (y - 1) := by
      rw [show -y + 1 = -(y - 1) by ring]
      exact ih x (y - 1)
    rw [q_succ, q_succ, ih x y, ih (x - 1) y, ih (x + 1) y, h1, h2]
    unfold nx
    congr 1
    omega

/-- The pattern is symmetric under the reflection `x ↦ -x`. -/
lemma q_symX (n : ℕ) : ∀ x y : ℤ, state n (-x) y = state n x y := by
  induction n with
  | zero =>
    intro x y
    rw [q_zero, q_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    have h1 : state n (-x - 1) y = state n (x + 1) y := by
      rw [show -x - 1 = -(x + 1) by ring]
      exact ih (x + 1) y
    have h2 : state n (-x + 1) y = state n (x - 1) y := by
      rw [show -x + 1 = -(x - 1) by ring]
      exact ih (x - 1) y
    rw [q_succ, q_succ, ih x y, ih x (y - 1), ih x (y + 1), h1, h2]
    unfold nx
    congr 1
    omega

/-- One step at an axis cell: the two vertical neighbours are equal. -/
lemma q_loc0 (t : ℕ) (x : ℤ) (c l r u : Bool) (hc : state t x 0 = c)
    (hl : state t (x - 1) 0 = l) (hr : state t (x + 1) 0 = r) (hu : state t x 1 = u) :
    state (t + 1) x 0 = nx c l r u u := by
  have h : state t x (0 - 1) = state t x (0 + 1) := by
    rw [show (0 : ℤ) - 1 = -(0 + 1) by norm_num]
    exact q_symY t x (0 + 1)
  rw [q_succ, h, show (0 : ℤ) + 1 = 1 by norm_num, hc, hl, hr, hu]

/-- One step at a cell of the row `y = 1`. -/
lemma q_loc1 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 1 = c)
    (hl : state t (x - 1) 1 = l) (hr : state t (x + 1) 1 = r) (hd : state t x 0 = d)
    (hu : state t x 2 = u) : state (t + 1) x 1 = nx c l r d u := by
  rw [q_succ, show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num, hc, hl, hr,
    hd, hu]

/-- One step at a cell of the row `y = 2`. -/
lemma q_loc2 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 2 = c)
    (hl : state t (x - 1) 2 = l) (hr : state t (x + 1) 2 = r) (hd : state t x 1 = d)
    (hu : state t x 3 = u) : state (t + 1) x 2 = nx c l r d u := by
  rw [q_succ, show (2 : ℤ) - 1 = 1 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num, hc, hl, hr,
    hd, hu]

/-- One step at a cell of the row `y = 3`. -/
lemma q_loc3 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 3 = c)
    (hl : state t (x - 1) 3 = l) (hr : state t (x + 1) 3 = r) (hd : state t x 2 = d)
    (hu : state t x 4 = u) : state (t + 1) x 3 = nx c l r d u := by
  rw [q_succ, show (3 : ℤ) - 1 = 2 by norm_num, show (3 : ℤ) + 1 = 4 by norm_num, hc, hl, hr,
    hd, hu]

/-- The tip at times `t ≡ 0 (mod 4)`; `k:v` stands for the cell `(t - k, y)`. row 0: 7:OFF, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:OFF, 0:OFF; row 1: 5:OFF, 4:ON, 3:OFF, 2:OFF, 1:OFF; row 2: 3:OFF, 2:OFF. -/
def Tip0 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false)

/-- The tip at times `t ≡ 1 (mod 4)`; `k:v` stands for the cell `(t - k, y)`. row 0: 7:OFF, 6:OFF, 5:ON, 4:OFF, 3:OFF, 2:OFF, 1:OFF, 0:OFF; row 1: 4:ON, 2:ON, 1:OFF; row 2: 3:ON, 2:OFF. -/
def Tip1 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false)

/-- The tip at times `t ≡ 2 (mod 4)`; `k:v` stands for the cell `(t - k, y)`. row 0: 7:OFF, 6:OFF, 5:OFF, 4:ON, 3:ON, 2:ON, 1:OFF, 0:OFF; row 1: 5:OFF, 4:OFF, 3:OFF, 2:OFF, 1:OFF; row 2: 4:OFF, 3:OFF, 2:OFF; row 3: 3:OFF. -/
def Tip2 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false)

/-- The tip at times `t ≡ 3 (mod 4)`; `k:v` stands for the cell `(t - k, y)`. row 0: 7:ON, 6:OFF, 5:OFF, 4:OFF, 3:OFF, 2:OFF, 1:OFF, 0:OFF; row 1: 5:OFF, 4:OFF, 3:OFF, 2:ON, 1:OFF; row 2: 4:ON, 3:ON, 2:OFF. -/
def Tip3 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false)

/-- Even times: the axis behind the tip is ON exactly at `x ≡ 2 (mod 4)`. -/
def InnerE (t : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x + 8 ≤ (t : ℤ) → state t x 0 = decide (x % 4 = 2)

/-- Odd times: the axis behind the tip is ON exactly at `x ≡ 0 (mod 4)`. -/
def InnerO (t : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x + 8 ≤ (t : ℤ) → state t x 0 = decide (x % 4 = 0)

/-- The tip at `t ≡ 0` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip0 (t : ℕ) (hp : 1 ≤ t) (H : Tip0 t) : Tip1 (t + 1) := by
  unfold Tip0 at H
  unfold Tip1
  obtain ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_5, h1_4, h1_3, h1_2, h1_1, h2_3, h2_2⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_6 _ (by omega)) (h0_7 _ (by omega)) (h0_5 _ (by omega)) rfl]
    generalize state t x 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_5 _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_4 _ (by omega)) (h0_5 _ (by omega)) (h0_3 _ (by omega)) (h1_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_3 _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_2 _ (by omega)) (h0_3 _ (by omega)) (h0_1 _ (by omega)) (h1_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_1 _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t hp _ _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t hp _ _ (by omega)) (h0_0 _ (by omega)) (q_far t hp _ _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_3 _ (by omega)) (h1_4 _ (by omega)) (h1_2 _ (by omega)) (h0_3 _ (by omega)) (h2_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_0 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide

/-- The tip at `t ≡ 1` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip1 (t : ℕ) (hp : 1 ≤ t) (H : Tip1 t) : Tip2 (t + 1) := by
  unfold Tip1 at H
  unfold Tip2
  obtain ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_4, h1_2, h1_1, h2_3, h2_2⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_6 _ (by omega)) (h0_7 _ (by omega)) (h0_5 _ (by omega)) rfl]
    generalize state t x 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_5 _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) rfl]
    generalize state t x 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_4 _ (by omega)) (h0_5 _ (by omega)) (h0_3 _ (by omega)) (h1_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_3 _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) rfl]
    generalize state t x 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_2 _ (by omega)) (h0_3 _ (by omega)) (h0_1 _ (by omega)) (h1_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_1 _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t hp _ _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t hp _ _ (by omega)) (h0_0 _ (by omega)) (q_far t hp _ _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_4 _ (by omega)) rfl rfl (h0_4 _ (by omega)) rfl]
    generalize state t (x + 1) 1 = u0
    generalize state t (x - 1) 1 = u1
    generalize state t x 2 = u2
    cases u0 <;> cases u1 <;> cases u2 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ rfl (h1_4 _ (by omega)) (h1_2 _ (by omega)) (h0_3 _ (by omega)) (h2_3 _ (by omega))]
    generalize state t x 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) rfl (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    generalize state t (x - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_0 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_3 _ (by omega)) rfl (h2_2 _ (by omega)) rfl rfl]
    generalize state t (x - 1) 2 = u0
    generalize state t x 1 = u1
    generalize state t x 3 = u2
    cases u0 <;> cases u1 <;> cases u2 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) rfl (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    generalize state t (x - 1) 3 = u0
    cases u0 <;> decide

/-- The tip at `t ≡ 2` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip2 (t : ℕ) (hp : 1 ≤ t) (H : Tip2 t) : Tip3 (t + 1) := by
  unfold Tip2 at H
  unfold Tip3
  obtain ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_5, h1_4, h1_3, h1_2, h1_1, h2_4, h2_3, h2_2, h3_3⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_6 _ (by omega)) (h0_7 _ (by omega)) (h0_5 _ (by omega)) rfl]
    generalize state t x 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_5 _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_4 _ (by omega)) (h0_5 _ (by omega)) (h0_3 _ (by omega)) (h1_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_3 _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_2 _ (by omega)) (h0_3 _ (by omega)) (h0_1 _ (by omega)) (h1_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_1 _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t hp _ _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t hp _ _ (by omega)) (h0_0 _ (by omega)) (q_far t hp _ _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_4 _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_3 _ (by omega)) (h1_4 _ (by omega)) (h1_2 _ (by omega)) (h0_3 _ (by omega)) (h2_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_0 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_3 _ (by omega)) (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide

/-- The tip at `t ≡ 3` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip3 (t : ℕ) (hp : 1 ≤ t) (H : Tip3 t) : Tip0 (t + 1) := by
  unfold Tip3 at H
  unfold Tip0
  obtain ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_5, h1_4, h1_3, h1_2, h1_1, h2_4, h2_3, h2_2⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_6 _ (by omega)) (h0_7 _ (by omega)) (h0_5 _ (by omega)) rfl]
    generalize state t x 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_5 _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_4 _ (by omega)) (h0_5 _ (by omega)) (h0_3 _ (by omega)) (h1_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_3 _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_2 _ (by omega)) (h0_3 _ (by omega)) (h0_1 _ (by omega)) (h1_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_1 _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t hp _ _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t hp _ _ (by omega)) (h0_0 _ (by omega)) (q_far t hp _ _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_4 _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_3 _ (by omega)) (h1_4 _ (by omega)) (h1_2 _ (by omega)) (h0_3 _ (by omega)) (h2_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_0 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide

/-- The periodic part forces itself (even time `t`): the two vertical neighbours of an axis cell are equal. -/
lemma q_innerE (t : ℕ)
    (A : ∀ z : ℤ, 0 ≤ z → z + 6 ≤ (t : ℤ) → state t z 0 = decide (z % 4 = 2)) :
    ∀ x : ℤ, 0 ≤ x → x + 7 ≤ (t : ℤ) → state (t + 1) x 0 = decide (x % 4 = 0) := by
  intro x hx0 hx
  have A' : ∀ z : ℤ, -1 ≤ z → z + 6 ≤ (t : ℤ) → state t z 0 = decide (z % 4 = 2) := by
    intro z hz0 hz
    rcases (by omega : z = -1 ∨ 0 ≤ z) with h | h
    · subst h
      have e : state t (-1) 0 = state t 1 0 := q_symX t 1 0
      rw [e, A 1 (by omega) (by omega)]
      decide
    · exact A z h hz
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h
  · have hc : state t x 0 = false := by
      rw [A' x (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have hl : state t (x - 1) 0 = false := by
      rw [A' (x - 1) (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have hr : state t (x + 1) 0 = false := by
      rw [A' (x + 1) (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have ht : decide (x % 4 = 0) = true := decide_eq_true (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl, ht]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = false := by
      rw [A' x (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have hl : state t (x - 1) 0 = false := by
      rw [A' (x - 1) (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have hr : state t (x + 1) 0 = true := by
      rw [A' (x + 1) (by omega) (by omega)]
      exact decide_eq_true (by omega)
    have ht : decide (x % 4 = 0) = false := decide_eq_false (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl, ht]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = true := by
      rw [A' x (by omega) (by omega)]
      exact decide_eq_true (by omega)
    have hl : state t (x - 1) 0 = false := by
      rw [A' (x - 1) (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have hr : state t (x + 1) 0 = false := by
      rw [A' (x + 1) (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have ht : decide (x % 4 = 0) = false := decide_eq_false (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl, ht]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = false := by
      rw [A' x (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have hl : state t (x - 1) 0 = true := by
      rw [A' (x - 1) (by omega) (by omega)]
      exact decide_eq_true (by omega)
    have hr : state t (x + 1) 0 = false := by
      rw [A' (x + 1) (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have ht : decide (x % 4 = 0) = false := decide_eq_false (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl, ht]
    generalize state t x 1 = u
    cases u <;> decide

/-- The periodic part forces itself (odd time `t`): the two vertical neighbours of an axis cell are equal. -/
lemma q_innerO (t : ℕ)
    (A : ∀ z : ℤ, 0 ≤ z → z + 6 ≤ (t : ℤ) → state t z 0 = decide (z % 4 = 0)) :
    ∀ x : ℤ, 0 ≤ x → x + 7 ≤ (t : ℤ) → state (t + 1) x 0 = decide (x % 4 = 2) := by
  intro x hx0 hx
  have A' : ∀ z : ℤ, -1 ≤ z → z + 6 ≤ (t : ℤ) → state t z 0 = decide (z % 4 = 0) := by
    intro z hz0 hz
    rcases (by omega : z = -1 ∨ 0 ≤ z) with h | h
    · subst h
      have e : state t (-1) 0 = state t 1 0 := q_symX t 1 0
      rw [e, A 1 (by omega) (by omega)]
      decide
    · exact A z h hz
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h
  · have hc : state t x 0 = true := by
      rw [A' x (by omega) (by omega)]
      exact decide_eq_true (by omega)
    have hl : state t (x - 1) 0 = false := by
      rw [A' (x - 1) (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have hr : state t (x + 1) 0 = false := by
      rw [A' (x + 1) (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have ht : decide (x % 4 = 2) = false := decide_eq_false (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl, ht]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = false := by
      rw [A' x (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have hl : state t (x - 1) 0 = true := by
      rw [A' (x - 1) (by omega) (by omega)]
      exact decide_eq_true (by omega)
    have hr : state t (x + 1) 0 = false := by
      rw [A' (x + 1) (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have ht : decide (x % 4 = 2) = false := decide_eq_false (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl, ht]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = false := by
      rw [A' x (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have hl : state t (x - 1) 0 = false := by
      rw [A' (x - 1) (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have hr : state t (x + 1) 0 = false := by
      rw [A' (x + 1) (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have ht : decide (x % 4 = 2) = true := decide_eq_true (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl, ht]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = false := by
      rw [A' x (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have hl : state t (x - 1) 0 = false := by
      rw [A' (x - 1) (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have hr : state t (x + 1) 0 = true := by
      rw [A' (x + 1) (by omega) (by omega)]
      exact decide_eq_true (by omega)
    have ht : decide (x % 4 = 2) = false := decide_eq_false (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl, ht]
    generalize state t x 1 = u
    cases u <;> decide

/-- Times `t ≡ 0 (mod 4)`: the axis is periodic on `[0, t - 6]`. -/
lemma q_A0 (t : ℕ) (ht : t % 4 = 0) (H : Tip0 t) (hI : InnerE t) :
    ∀ z : ℤ, 0 ≤ z → z + 6 ≤ (t : ℤ) → state t z 0 = decide (z % 4 = 2) := by
  unfold Tip0 at H
  obtain ⟨h0_7, h0_6, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  intro z hz0 hz
  rcases (by omega : z + 8 ≤ (t : ℤ) ∨ z = (t : ℤ) - 7 ∨ z = (t : ℤ) - 6) with h | h | h
  · exact hI z hz0 h
  · rw [h0_7 z h]
    exact (decide_eq_false (by omega)).symm
  · rw [h0_6 z h]
    exact (decide_eq_true (by omega)).symm

/-- Times `t ≡ 1 (mod 4)`: the axis is periodic on `[0, t - 6]`. -/
lemma q_A1 (t : ℕ) (ht : t % 4 = 1) (H : Tip1 t) (hI : InnerO t) :
    ∀ z : ℤ, 0 ≤ z → z + 6 ≤ (t : ℤ) → state t z 0 = decide (z % 4 = 0) := by
  unfold Tip1 at H
  obtain ⟨h0_7, h0_6, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  intro z hz0 hz
  rcases (by omega : z + 8 ≤ (t : ℤ) ∨ z = (t : ℤ) - 7 ∨ z = (t : ℤ) - 6) with h | h | h
  · exact hI z hz0 h
  · rw [h0_7 z h]
    exact (decide_eq_false (by omega)).symm
  · rw [h0_6 z h]
    exact (decide_eq_false (by omega)).symm

/-- Times `t ≡ 2 (mod 4)`: the axis is periodic on `[0, t - 6]`. -/
lemma q_A2 (t : ℕ) (ht : t % 4 = 2) (H : Tip2 t) (hI : InnerE t) :
    ∀ z : ℤ, 0 ≤ z → z + 6 ≤ (t : ℤ) → state t z 0 = decide (z % 4 = 2) := by
  unfold Tip2 at H
  obtain ⟨h0_7, h0_6, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  intro z hz0 hz
  rcases (by omega : z + 8 ≤ (t : ℤ) ∨ z = (t : ℤ) - 7 ∨ z = (t : ℤ) - 6) with h | h | h
  · exact hI z hz0 h
  · rw [h0_7 z h]
    exact (decide_eq_false (by omega)).symm
  · rw [h0_6 z h]
    exact (decide_eq_false (by omega)).symm

/-- Times `t ≡ 3 (mod 4)`: the axis is periodic on `[0, t - 6]`. -/
lemma q_A3 (t : ℕ) (ht : t % 4 = 3) (H : Tip3 t) (hI : InnerO t) :
    ∀ z : ℤ, 0 ≤ z → z + 6 ≤ (t : ℤ) → state t z 0 = decide (z % 4 = 0) := by
  unfold Tip3 at H
  obtain ⟨h0_7, h0_6, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  intro z hz0 hz
  rcases (by omega : z + 8 ≤ (t : ℤ) ∨ z = (t : ℤ) - 7 ∨ z = (t : ℤ) - 6) with h | h | h
  · exact hI z hz0 h
  · rw [h0_7 z h]
    exact (decide_eq_true (by omega)).symm
  · rw [h0_6 z h]
    exact (decide_eq_false (by omega)).symm

lemma q_full0 (t : ℕ) (hp : 1 ≤ t) (ht : t % 4 = 0) (H : Tip0 t ∧ InnerE t) :
    Tip1 (t + 1) ∧ InnerO (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip0 t hp H, ?_⟩
  have A := q_A0 t ht H hI
  intro x hx0 hx
  exact q_innerE t A x hx0 (by omega)

lemma q_full1 (t : ℕ) (hp : 1 ≤ t) (ht : t % 4 = 1) (H : Tip1 t ∧ InnerO t) :
    Tip2 (t + 1) ∧ InnerE (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip1 t hp H, ?_⟩
  have A := q_A1 t ht H hI
  intro x hx0 hx
  exact q_innerO t A x hx0 (by omega)

lemma q_full2 (t : ℕ) (hp : 1 ≤ t) (ht : t % 4 = 2) (H : Tip2 t ∧ InnerE t) :
    Tip3 (t + 1) ∧ InnerO (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip2 t hp H, ?_⟩
  have A := q_A2 t ht H hI
  intro x hx0 hx
  exact q_innerE t A x hx0 (by omega)

lemma q_full3 (t : ℕ) (hp : 1 ≤ t) (ht : t % 4 = 3) (H : Tip3 t ∧ InnerO t) :
    Tip0 (t + 1) ∧ InnerE (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip3 t hp H, ?_⟩
  have A := q_A3 t ht H hI
  intro x hx0 hx
  exact q_innerO t A x hx0 (by omega)

/-- The pattern at time 4 (computed from the definition). -/
lemma q_base : Tip0 4 ∧ InnerE 4 := by
  unfold Tip0 InnerE
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    subst hx
    decide
  · intro x hx
    subst hx
    decide
  · intro x hx
    subst hx
    decide
  · intro x hx
    subst hx
    decide
  · intro x hx
    subst hx
    decide
  · intro x hx
    subst hx
    decide
  · intro x hx
    subst hx
    decide
  · intro x hx
    subst hx
    decide
  · intro x hx
    subst hx
    decide
  · intro x hx
    subst hx
    decide
  · intro x hx
    subst hx
    decide
  · intro x hx
    subst hx
    decide
  · intro x hx
    subst hx
    decide
  · intro x hx
    subst hx
    decide
  · intro x hx
    subst hx
    decide
  · intro x h0 h6
    exfalso
    omega

/-- The invariant holds from time 4 on. -/
lemma q_inv (j : ℕ) : (Tip0 (4 * j + 4) ∧ InnerE (4 * j + 4)) ∧ (Tip1 (4 * j + 5) ∧ InnerO (4 * j + 5)) ∧
    (Tip2 (4 * j + 6) ∧ InnerE (4 * j + 6)) ∧ (Tip3 (4 * j + 7) ∧ InnerO (4 * j + 7)) := by
  induction j with
  | zero =>
    have A0 : Tip0 4 ∧ InnerE 4 := q_base
    have A1 : Tip1 5 ∧ InnerO 5 := q_full0 4 (by norm_num) (by norm_num) A0
    have A2 : Tip2 6 ∧ InnerE 6 := q_full1 5 (by norm_num) (by norm_num) A1
    have A3 : Tip3 7 ∧ InnerO 7 := q_full2 6 (by norm_num) (by norm_num) A2
    exact ⟨A0, A1, A2, A3⟩
  | succ j ih =>
    have A0 := q_full3 _ (by omega) (by omega) ih.2.2.2
    have A1 := q_full0 _ (by omega) (by omega) A0
    have A2 := q_full1 _ (by omega) (by omega) A1
    have A3 := q_full2 _ (by omega) (by omega) A2
    have e0 : 4 * (j + 1) + 4 = 4 * j + 7 + 1 := by ring
    have e1 : 4 * (j + 1) + 5 = 4 * j + 7 + 1 + 1 := by ring
    have e2 : 4 * (j + 1) + 6 = 4 * j + 7 + 1 + 1 + 1 := by ring
    have e3 : 4 * (j + 1) + 7 = 4 * j + 7 + 1 + 1 + 1 + 1 := by ring
    rw [e0, e1, e2, e3]
    exact ⟨A0, A1, A2, A3⟩

lemma q_at0 (t : ℕ) (h4 : 4 ≤ t) (ht : t % 4 = 0) : Tip0 t ∧ InnerE t := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 4 * j + 4 := ⟨(t - 4) / 4, by omega⟩
  exact (q_inv j).1

lemma q_at1 (t : ℕ) (h4 : 4 ≤ t) (ht : t % 4 = 1) : Tip1 t ∧ InnerO t := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 4 * j + 5 := ⟨(t - 4) / 4, by omega⟩
  exact (q_inv j).2.1

lemma q_at2 (t : ℕ) (h4 : 4 ≤ t) (ht : t % 4 = 2) : Tip2 t ∧ InnerE t := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 4 * j + 6 := ⟨(t - 4) / 4, by omega⟩
  exact (q_inv j).2.2.1

lemma q_at3 (t : ℕ) (h4 : 4 ≤ t) (ht : t % 4 = 3) : Tip3 t ∧ InnerO t := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 4 * j + 7 := ⟨(t - 4) / 4, by omega⟩
  exact (q_inv j).2.2.2

/-- The digits: the axis cell `(i, 0)` at time `n`. -/
def gsq (n i : ℕ) : ℕ := (state n (i : ℤ) 0).toNat

/-- The periodic digit string: 1 at `i ≡ c (mod 4)`, otherwise 0. -/
def pcq (c i : ℕ) : ℕ := if i % 4 = c then 1 else 0

/-- The value of the digit string `g 0, ..., g (n - 1)` (least significant first). -/
def Dq (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Dq g n + g n * 10 ^ n

lemma q_sum (g : ℕ → ℕ) (n : ℕ) : ∑ k ∈ Finset.range n, g k * 10 ^ k = Dq g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih, Dq]

lemma q_link (g : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), g (n - i) * 10 ^ (n - i) = Dq g (n + 1) := by
  rw [← q_sum]
  exact Finset.sum_range_reflect (fun k => g k * 10 ^ k) (n + 1)

lemma q_a_eq (n : ℕ) : a n = Dq (gsq n) (n + 1) := by
  unfold a
  have e : ∀ k ∈ Finset.range (n + 1),
      (state n ((k : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - k) = gsq n (n - k) * 10 ^ (n - k) := by
    intro k hk
    have h := Finset.mem_range.mp hk
    have hs : state n ((k : ℤ) - (n : ℤ)) 0 = state n ((n - k : ℕ) : ℤ) 0 := by
      rw [show (k : ℤ) - (n : ℤ) = -((n - k : ℕ) : ℤ) by omega]
      exact q_symX n _ 0
    rw [hs]
    rfl
  rw [Finset.sum_congr rfl e]
  exact q_link (gsq n) n

lemma q_congr (g h : ℕ → ℕ) (m : ℕ) (H : ∀ i, i < m → g i = h i) : Dq g m = Dq h m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 := ih (fun i hi => H i (by omega))
    have h2 := H m (by omega)
    show Dq g m + g m * 10 ^ m = Dq h m + h m * 10 ^ m
    rw [h1, h2]

lemma q_six (g : ℕ → ℕ) (m : ℕ) : Dq g (m + 5 + 1) =
    Dq g m + g m * 10 ^ m + g (m + 1) * 10 ^ (m + 1) + g (m + 2) * 10 ^ (m + 2) + g (m + 3) * 10 ^ (m + 3) + g (m + 4) * 10 ^ (m + 4) + g (m + 5) * 10 ^ (m + 5) := rfl

lemma q_two (g : ℕ → ℕ) (m : ℕ) : Dq g (m + 1 + 1) = Dq g m + g m * 10 ^ m + g (m + 1) * 10 ^ (m + 1) := rfl

/-- Times `m + 5 ≡ 0 (mod 4)`: the periodic string of length `m`, then the six digits of the tip. -/
lemma q_R0 (m : ℕ) (hm : (m + 5) % 4 = 0) : a (m + 5) = Dq (pcq 2) m + 1111 * 10 ^ m := by
  have H := q_at0 (m + 5) (by omega) hm
  have A := q_A0 (m + 5) hm H.1 H.2
  obtain ⟨H, -⟩ := H
  unfold Tip0 at H
  obtain ⟨-, -, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -⟩ := H
  have s0 : state (m + 5) ((m : ℕ) : ℤ) 0 = true := h0_5 _ (by omega)
  have e0 : gsq (m + 5) m = 1 := congrArg Bool.toNat s0
  have s1 : state (m + 5) ((m + 1 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e1 : gsq (m + 5) (m + 1) = 1 := congrArg Bool.toNat s1
  have s2 : state (m + 5) ((m + 2 : ℕ) : ℤ) 0 = true := h0_3 _ (by omega)
  have e2 : gsq (m + 5) (m + 2) = 1 := congrArg Bool.toNat s2
  have s3 : state (m + 5) ((m + 3 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e3 : gsq (m + 5) (m + 3) = 1 := congrArg Bool.toNat s3
  have s4 : state (m + 5) ((m + 4 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e4 : gsq (m + 5) (m + 4) = 0 := congrArg Bool.toNat s4
  have s5 : state (m + 5) ((m + 5 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e5 : gsq (m + 5) (m + 5) = 0 := congrArg Bool.toNat s5
  have hD : Dq (gsq (m + 5)) m = Dq (pcq 2) m := by
    apply q_congr
    intro i hi
    by_cases h : i % 4 = 2
    · have hs : state (m + 5) ((i : ℕ) : ℤ) 0 = true := by
        rw [A ((i : ℕ) : ℤ) (by omega) (by omega)]
        exact decide_eq_true (by omega)
      have hp : pcq 2 i = 1 := by
        unfold pcq
        exact if_pos h
      rw [hp]
      exact congrArg Bool.toNat hs
    · have hs : state (m + 5) ((i : ℕ) : ℤ) 0 = false := by
        rw [A ((i : ℕ) : ℤ) (by omega) (by omega)]
        exact decide_eq_false (by omega)
      have hp : pcq 2 i = 0 := by
        unfold pcq
        exact if_neg h
      rw [hp]
      exact congrArg Bool.toNat hs
  rw [q_a_eq (m + 5), q_six, e0, e1, e2, e3, e4, e5, hD]
  rw [show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring, show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring, show (10 : ℕ) ^ (m + 3) = 1000 * 10 ^ m by ring, show (10 : ℕ) ^ (m + 4) = 10000 * 10 ^ m by ring, show (10 : ℕ) ^ (m + 5) = 100000 * 10 ^ m by ring]
  generalize (10 : ℕ) ^ m = P
  generalize Dq (pcq 2) m = d
  omega

/-- Times `m + 5 ≡ 1 (mod 4)`: the periodic string of length `m`, then the six digits of the tip. -/
lemma q_R1 (m : ℕ) (hm : (m + 5) % 4 = 1) : a (m + 5) = Dq (pcq 0) m + 1 * 10 ^ m := by
  have H := q_at1 (m + 5) (by omega) hm
  have A := q_A1 (m + 5) hm H.1 H.2
  obtain ⟨H, -⟩ := H
  unfold Tip1 at H
  obtain ⟨-, -, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -⟩ := H
  have s0 : state (m + 5) ((m : ℕ) : ℤ) 0 = true := h0_5 _ (by omega)
  have e0 : gsq (m + 5) m = 1 := congrArg Bool.toNat s0
  have s1 : state (m + 5) ((m + 1 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e1 : gsq (m + 5) (m + 1) = 0 := congrArg Bool.toNat s1
  have s2 : state (m + 5) ((m + 2 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e2 : gsq (m + 5) (m + 2) = 0 := congrArg Bool.toNat s2
  have s3 : state (m + 5) ((m + 3 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e3 : gsq (m + 5) (m + 3) = 0 := congrArg Bool.toNat s3
  have s4 : state (m + 5) ((m + 4 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e4 : gsq (m + 5) (m + 4) = 0 := congrArg Bool.toNat s4
  have s5 : state (m + 5) ((m + 5 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e5 : gsq (m + 5) (m + 5) = 0 := congrArg Bool.toNat s5
  have hD : Dq (gsq (m + 5)) m = Dq (pcq 0) m := by
    apply q_congr
    intro i hi
    by_cases h : i % 4 = 0
    · have hs : state (m + 5) ((i : ℕ) : ℤ) 0 = true := by
        rw [A ((i : ℕ) : ℤ) (by omega) (by omega)]
        exact decide_eq_true (by omega)
      have hp : pcq 0 i = 1 := by
        unfold pcq
        exact if_pos h
      rw [hp]
      exact congrArg Bool.toNat hs
    · have hs : state (m + 5) ((i : ℕ) : ℤ) 0 = false := by
        rw [A ((i : ℕ) : ℤ) (by omega) (by omega)]
        exact decide_eq_false (by omega)
      have hp : pcq 0 i = 0 := by
        unfold pcq
        exact if_neg h
      rw [hp]
      exact congrArg Bool.toNat hs
  rw [q_a_eq (m + 5), q_six, e0, e1, e2, e3, e4, e5, hD]
  rw [show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring, show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring, show (10 : ℕ) ^ (m + 3) = 1000 * 10 ^ m by ring, show (10 : ℕ) ^ (m + 4) = 10000 * 10 ^ m by ring, show (10 : ℕ) ^ (m + 5) = 100000 * 10 ^ m by ring]
  generalize (10 : ℕ) ^ m = P
  generalize Dq (pcq 0) m = d
  omega

/-- Times `m + 5 ≡ 2 (mod 4)`: the periodic string of length `m`, then the six digits of the tip. -/
lemma q_R2 (m : ℕ) (hm : (m + 5) % 4 = 2) : a (m + 5) = Dq (pcq 2) m + 1110 * 10 ^ m := by
  have H := q_at2 (m + 5) (by omega) hm
  have A := q_A2 (m + 5) hm H.1 H.2
  obtain ⟨H, -⟩ := H
  unfold Tip2 at H
  obtain ⟨-, -, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -⟩ := H
  have s0 : state (m + 5) ((m : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e0 : gsq (m + 5) m = 0 := congrArg Bool.toNat s0
  have s1 : state (m + 5) ((m + 1 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e1 : gsq (m + 5) (m + 1) = 1 := congrArg Bool.toNat s1
  have s2 : state (m + 5) ((m + 2 : ℕ) : ℤ) 0 = true := h0_3 _ (by omega)
  have e2 : gsq (m + 5) (m + 2) = 1 := congrArg Bool.toNat s2
  have s3 : state (m + 5) ((m + 3 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e3 : gsq (m + 5) (m + 3) = 1 := congrArg Bool.toNat s3
  have s4 : state (m + 5) ((m + 4 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e4 : gsq (m + 5) (m + 4) = 0 := congrArg Bool.toNat s4
  have s5 : state (m + 5) ((m + 5 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e5 : gsq (m + 5) (m + 5) = 0 := congrArg Bool.toNat s5
  have hD : Dq (gsq (m + 5)) m = Dq (pcq 2) m := by
    apply q_congr
    intro i hi
    by_cases h : i % 4 = 2
    · have hs : state (m + 5) ((i : ℕ) : ℤ) 0 = true := by
        rw [A ((i : ℕ) : ℤ) (by omega) (by omega)]
        exact decide_eq_true (by omega)
      have hp : pcq 2 i = 1 := by
        unfold pcq
        exact if_pos h
      rw [hp]
      exact congrArg Bool.toNat hs
    · have hs : state (m + 5) ((i : ℕ) : ℤ) 0 = false := by
        rw [A ((i : ℕ) : ℤ) (by omega) (by omega)]
        exact decide_eq_false (by omega)
      have hp : pcq 2 i = 0 := by
        unfold pcq
        exact if_neg h
      rw [hp]
      exact congrArg Bool.toNat hs
  rw [q_a_eq (m + 5), q_six, e0, e1, e2, e3, e4, e5, hD]
  rw [show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring, show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring, show (10 : ℕ) ^ (m + 3) = 1000 * 10 ^ m by ring, show (10 : ℕ) ^ (m + 4) = 10000 * 10 ^ m by ring, show (10 : ℕ) ^ (m + 5) = 100000 * 10 ^ m by ring]
  generalize (10 : ℕ) ^ m = P
  generalize Dq (pcq 2) m = d
  omega

/-- Times `m + 5 ≡ 3 (mod 4)`: the periodic string of length `m`, then the six digits of the tip. -/
lemma q_R3 (m : ℕ) (hm : (m + 5) % 4 = 3) : a (m + 5) = Dq (pcq 0) m + 0 * 10 ^ m := by
  have H := q_at3 (m + 5) (by omega) hm
  have A := q_A3 (m + 5) hm H.1 H.2
  obtain ⟨H, -⟩ := H
  unfold Tip3 at H
  obtain ⟨-, -, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -⟩ := H
  have s0 : state (m + 5) ((m : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e0 : gsq (m + 5) m = 0 := congrArg Bool.toNat s0
  have s1 : state (m + 5) ((m + 1 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e1 : gsq (m + 5) (m + 1) = 0 := congrArg Bool.toNat s1
  have s2 : state (m + 5) ((m + 2 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e2 : gsq (m + 5) (m + 2) = 0 := congrArg Bool.toNat s2
  have s3 : state (m + 5) ((m + 3 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e3 : gsq (m + 5) (m + 3) = 0 := congrArg Bool.toNat s3
  have s4 : state (m + 5) ((m + 4 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e4 : gsq (m + 5) (m + 4) = 0 := congrArg Bool.toNat s4
  have s5 : state (m + 5) ((m + 5 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e5 : gsq (m + 5) (m + 5) = 0 := congrArg Bool.toNat s5
  have hD : Dq (gsq (m + 5)) m = Dq (pcq 0) m := by
    apply q_congr
    intro i hi
    by_cases h : i % 4 = 0
    · have hs : state (m + 5) ((i : ℕ) : ℤ) 0 = true := by
        rw [A ((i : ℕ) : ℤ) (by omega) (by omega)]
        exact decide_eq_true (by omega)
      have hp : pcq 0 i = 1 := by
        unfold pcq
        exact if_pos h
      rw [hp]
      exact congrArg Bool.toNat hs
    · have hs : state (m + 5) ((i : ℕ) : ℤ) 0 = false := by
        rw [A ((i : ℕ) : ℤ) (by omega) (by omega)]
        exact decide_eq_false (by omega)
      have hp : pcq 0 i = 0 := by
        unfold pcq
        exact if_neg h
      rw [hp]
      exact congrArg Bool.toNat hs
  rw [q_a_eq (m + 5), q_six, e0, e1, e2, e3, e4, e5, hD]
  rw [show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring, show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring, show (10 : ℕ) ^ (m + 3) = 1000 * 10 ^ m by ring, show (10 : ℕ) ^ (m + 4) = 10000 * 10 ^ m by ring, show (10 : ℕ) ^ (m + 5) = 100000 * 10 ^ m by ring]
  generalize (10 : ℕ) ^ m = P
  generalize Dq (pcq 0) m = d
  omega

/-- Two steps later, times `m + 5 ≡ 0 (mod 4)`. -/
lemma q_T0 (m : ℕ) (hm : (m + 5) % 4 = 0) : a (m + 7) + 1111 * 10 ^ m = a (m + 5) + 111000 * 10 ^ m := by
  have h1 := q_R0 m hm
  have h2 : a (m + 7) = Dq (pcq 2) (m + 1 + 1) + 1110 * 10 ^ (m + 2) := q_R2 (m + 2) (by omega)
  have v0 : pcq 2 m = 0 := by
    unfold pcq
    exact if_neg (by omega)
  have v1 : pcq 2 (m + 1) = 0 := by
    unfold pcq
    exact if_neg (by omega)
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = P at h1 h2 ⊢
  generalize Dq (pcq 2) m = d at h1 h2
  omega

/-- Two steps later, times `m + 5 ≡ 1 (mod 4)`. -/
lemma q_T1 (m : ℕ) (hm : (m + 5) % 4 = 1) : a (m + 7) + 1 * 10 ^ m = a (m + 5) + 1 * 10 ^ m := by
  have h1 := q_R1 m hm
  have h2 : a (m + 7) = Dq (pcq 0) (m + 1 + 1) + 0 * 10 ^ (m + 2) := q_R3 (m + 2) (by omega)
  have v0 : pcq 0 m = 1 := by
    unfold pcq
    exact if_pos (by omega)
  have v1 : pcq 0 (m + 1) = 0 := by
    unfold pcq
    exact if_neg (by omega)
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = P at h1 h2 ⊢
  generalize Dq (pcq 0) m = d at h1 h2
  omega

/-- Two steps later, times `m + 5 ≡ 2 (mod 4)`. -/
lemma q_T2 (m : ℕ) (hm : (m + 5) % 4 = 2) : a (m + 7) + 1110 * 10 ^ m = a (m + 5) + 111110 * 10 ^ m := by
  have h1 := q_R2 m hm
  have h2 : a (m + 7) = Dq (pcq 2) (m + 1 + 1) + 1111 * 10 ^ (m + 2) := q_R0 (m + 2) (by omega)
  have v0 : pcq 2 m = 0 := by
    unfold pcq
    exact if_neg (by omega)
  have v1 : pcq 2 (m + 1) = 1 := by
    unfold pcq
    exact if_pos (by omega)
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = P at h1 h2 ⊢
  generalize Dq (pcq 2) m = d at h1 h2
  omega

/-- Two steps later, times `m + 5 ≡ 3 (mod 4)`. -/
lemma q_T3 (m : ℕ) (hm : (m + 5) % 4 = 3) : a (m + 7) + 0 * 10 ^ m = a (m + 5) + 100 * 10 ^ m := by
  have h1 := q_R3 m hm
  have h2 : a (m + 7) = Dq (pcq 0) (m + 1 + 1) + 1 * 10 ^ (m + 2) := q_R1 (m + 2) (by omega)
  have v0 : pcq 0 m = 0 := by
    unfold pcq
    exact if_neg (by omega)
  have v1 : pcq 0 (m + 1) = 0 := by
    unfold pcq
    exact if_neg (by omega)
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = P at h1 h2 ⊢
  generalize Dq (pcq 0) m = d at h1 h2
  omega

lemma q_a0 : a 0 = 1 := by decide
lemma q_a1 : a 1 = 0 := by decide
lemma q_a2 : a 2 = 1 := by decide
lemma q_a3 : a 3 = 0 := by decide
lemma q_a4 : a 4 = 111 := by decide
lemma q_a5 : a 5 = 1 := by
  have h : a 5 = Dq (pcq 0) 0 + 1 * 10 ^ 0 := q_R1 0 (by norm_num)
  have hd : Dq (pcq 0) 0 = 0 := by decide
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_a6 : a 6 = 11100 := by
  have h : a 6 = Dq (pcq 2) 1 + 1110 * 10 ^ 1 := q_R2 1 (by norm_num)
  have hd : Dq (pcq 2) 1 = 0 := by decide
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_a7 : a 7 = 1 := by
  have h : a 7 = Dq (pcq 0) 2 + 0 * 10 ^ 2 := q_R3 2 (by norm_num)
  have hd : Dq (pcq 0) 2 = 1 := by decide
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_a8 : a 8 = 1111100 := by
  have h : a 8 = Dq (pcq 2) 3 + 1111 * 10 ^ 3 := q_R0 3 (by norm_num)
  have hd : Dq (pcq 2) 3 = 100 := by decide
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_a9 : a 9 = 10001 := by
  have h : a 9 = Dq (pcq 0) 4 + 1 * 10 ^ 4 := q_R1 4 (by norm_num)
  have hd : Dq (pcq 0) 4 = 1 := by decide
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_a10 : a 10 = 111000100 := by
  have h : a 10 = Dq (pcq 2) 5 + 1110 * 10 ^ 5 := q_R2 5 (by norm_num)
  have hd : Dq (pcq 2) 5 = 100 := by decide
  rw [hd] at h
  exact h.trans (by norm_num)

/-- The recurrence, from index 11 on. -/
lemma q_rec (m : ℕ) : (a (m + 11) : ℤ) = a (m + 9) + 10000 * a (m + 7) - 10000 * a (m + 5) := by
  rcases (by omega : (m + 5) % 4 = 0 ∨ (m + 5) % 4 = 1 ∨ (m + 5) % 4 = 2 ∨ (m + 5) % 4 = 3) with
    h | h | h | h
  · have h1 := q_T0 m h
    have h2 : a (m + 11) + 1111 * 10 ^ (m + 4) = a (m + 9) + 111000 * 10 ^ (m + 4) :=
      q_T0 (m + 4) (by omega)
    rw [show (10 : ℕ) ^ (m + 4) = 10000 * 10 ^ m by ring] at h2
    generalize (10 : ℕ) ^ m = P at h1 h2
    omega
  · have h1 := q_T1 m h
    have h2 : a (m + 11) + 1 * 10 ^ (m + 4) = a (m + 9) + 1 * 10 ^ (m + 4) :=
      q_T1 (m + 4) (by omega)
    rw [show (10 : ℕ) ^ (m + 4) = 10000 * 10 ^ m by ring] at h2
    generalize (10 : ℕ) ^ m = P at h1 h2
    omega
  · have h1 := q_T2 m h
    have h2 : a (m + 11) + 1110 * 10 ^ (m + 4) = a (m + 9) + 111110 * 10 ^ (m + 4) :=
      q_T2 (m + 4) (by omega)
    rw [show (10 : ℕ) ^ (m + 4) = 10000 * 10 ^ m by ring] at h2
    generalize (10 : ℕ) ^ m = P at h1 h2
    omega
  · have h1 := q_T3 m h
    have h2 : a (m + 11) + 0 * 10 ^ (m + 4) = a (m + 9) + 100 * 10 ^ (m + 4) :=
      q_T3 (m + 4) (by omega)
    rw [show (10 : ℕ) ^ (m + 4) = 10000 * 10 ^ m by ring] at h2
    generalize (10 : ℕ) ^ m = P at h1 h2
    omega

end A282915Corrected

open OMA.S_oeis_a282915 A282915Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a282915.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    have e2 : m + 11 - 2 = m + 9 := by omega
    have e4 : m + 11 - 4 = m + 7 := by omega
    have e6 : m + 11 - 6 = m + 5 := by omega
    rw [e2, e4, e6]
    exact q_rec m
  · have el : ∀ S : PowerSeries ℤ, S * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2) : PowerSeries ℤ) =
        C (1 : ℤ) * (S * X ^ 0) + C (-1 : ℤ) * (S * X ^ 2) + C (-10000 : ℤ) * (S * X ^ 4) + C (10000 : ℤ) * (S * X ^ 6) := by
      intro S
      simp only [map_neg, map_one, map_ofNat]
      ring
    have er : (1 - 9890 * X ^ 4 + X ^ 5 + 10989 * X ^ 6 - 1000 * X ^ 10 : PowerSeries ℤ) =
        C (1 : ℤ) * X ^ 0 + C (-9890 : ℤ) * X ^ 4 + C (1 : ℤ) * X ^ 5 + C (10989 : ℤ) * X ^ 6 + C (-1000 : ℤ) * X ^ 10 := by
      simp only [map_neg, map_one, map_ofNat]
      ring
    rw [el, er]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
    rcases Nat.lt_or_ge n 11 with h | h
    · interval_cases n <;> norm_num [q_a0, q_a1, q_a2, q_a3, q_a4, q_a5, q_a6, q_a7, q_a8, q_a9, q_a10]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
      have e2 : m + 11 - 2 = m + 9 := by omega
      have e4 : m + 11 - 4 = m + 7 := by omega
      have e5 : m + 11 - 5 = m + 6 := by omega
      have e6 : m + 11 - 6 = m + 5 := by omega
      have e10 : m + 11 - 10 = m + 1 := by omega
      simp only [e2, e4, e5, e6, e10]
      have hr := q_rec m
      norm_num [coeff_C]
      linarith

