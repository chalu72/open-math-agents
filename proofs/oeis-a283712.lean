import OMAStatements.S_oeis_a283712

import Mathlib

/-!
# OEIS A283712 (2D Rule 758, x-axis): g.f. and recurrence for n > 8

The whole plane is not described. A strip invariant (tip tables of period 4 in `t`, five cells at the origin and the
inner axis) is shown to reproduce itself; it starts at `t = 7` after an explicit chain of cells from stage 4.
-/

namespace A283712Corrected
open OMA.S_oeis_a283712 PowerSeries

/-- The local rule: bit `c + 2 s` of 758, where `s` is the number of ON neighbours. -/
def nx (c l r d u : Bool) : Bool :=
  Nat.testBit 758 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma q_succ (n : ℕ) (x y : ℤ) : state (n + 1) x y =
    nx (state n x y) (state n (x - 1) y) (state n (x + 1) y) (state n x (y - 1))
      (state n x (y + 1)) := rfl

lemma q_zero (x y : ℤ) : state 0 x y = decide (x = 0 ∧ y = 0) := rfl

/-- Light cone: outside the diamond `|x| + |y| ≤ n` every cell is OFF. -/
lemma q_far (n : ℕ) : ∀ x y : ℤ,
    ((n : ℤ) < x + y ∨ (n : ℤ) < x - y ∨ (n : ℤ) < y - x ∨ (n : ℤ) < -x - y) →
    state n x y = false := by
  induction n with
  | zero =>
    intro x y h
    rw [q_zero]
    exact decide_eq_false (by omega)
  | succ n ih =>
    intro x y h
    rw [q_succ, ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
      ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    decide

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

/-- The pattern is symmetric under the transposition `x ↔ y`. -/
lemma q_symT (n : ℕ) : ∀ x y : ℤ, state n y x = state n x y := by
  induction n with
  | zero =>
    intro x y
    rw [q_zero, q_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    rw [q_succ, q_succ, ih x y, ih x (y - 1), ih x (y + 1), ih (x - 1) y, ih (x + 1) y]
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

/-- The tip at times `t ≡ 0 (mod 4)`, `t ≥ 7`; `k:v` stands for the cell `(t - k, y)`. row 0: 5:ON, 4:ON, 3:ON, 2:ON, 1:OFF, 0:ON; row 1: 2:ON, 1:ON; row 2: 3:ON. -/
def Tip0 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true)

/-- The tip at times `t ≡ 1 (mod 4)`, `t ≥ 7`; `k:v` stands for the cell `(t - k, y)`. row 0: 5:ON, 4:ON, 3:ON, 2:OFF, 1:ON, 0:ON; row 1: 3:ON, 2:OFF, 1:ON; row 2: 3:ON, 2:ON. -/
def Tip1 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true)

/-- The tip at times `t ≡ 2 (mod 4)`, `t ≥ 7`; `k:v` stands for the cell `(t - k, y)`. row 0: 5:ON, 4:ON, 3:ON, 2:ON, 1:OFF, 0:ON; row 1: 4:ON, 2:OFF, 1:ON; row 2: 3:OFF, 2:ON. -/
def Tip2 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true)

/-- The tip at times `t ≡ 3 (mod 4)`, `t ≥ 7`; `k:v` stands for the cell `(t - k, y)`. row 0: 5:ON, 4:ON, 3:OFF, 2:OFF, 1:ON, 0:ON; row 1: 4:ON, 2:ON, 1:ON; row 2: 3:ON. -/
def Tip3 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true)

/-- The five cells at the origin. -/
def Org (t : ℕ) : Prop :=
  state t 0 0 = true ∧ state t 1 0 = false ∧ state t 2 0 = true ∧ state t 1 1 = true ∧ state t 2 1 = true

/-- The axis between the origin and the tip is ON. -/
def AxIn (t : ℕ) : Prop := ∀ x : ℤ, 3 ≤ x → x + 6 ≤ (t : ℤ) → state t x 0 = true

/-- The tip at `t ≡ 0` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip0 (t : ℕ) (H : Tip0 t) : Tip1 (t + 1) := by
  unfold Tip0 at H
  unfold Tip1
  obtain ⟨h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_2, h1_1, h2_3⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_4 _ (by omega)) (h0_5 _ (by omega)) (h0_3 _ (by omega)) rfl]
    generalize state t x 1 = u0
    cases u0 <;> decide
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) rfl (h1_1 _ (by omega)) (h0_2 _ (by omega)) rfl]
    generalize state t (x - 1) 1 = u0
    generalize state t x 2 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t _ _ (by omega)) (h1_1 _ (by omega)) (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ rfl (h2_3 _ (by omega)) (q_far t _ _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega))]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t _ _ (by omega)) rfl (q_far t _ _ (by omega)) (h1_1 _ (by omega)) (q_far t _ _ (by omega))]
    generalize state t (x - 1) 2 = u0
    cases u0 <;> decide

/-- The tip at `t ≡ 1` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip1 (t : ℕ) (H : Tip1 t) : Tip2 (t + 1) := by
  unfold Tip1 at H
  unfold Tip2
  obtain ⟨h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_3, h1_2, h1_1, h2_3, h2_2⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_4 _ (by omega)) (h0_5 _ (by omega)) (h0_3 _ (by omega)) rfl]
    generalize state t x 1 = u0
    cases u0 <;> decide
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_3 _ (by omega)) rfl (h1_2 _ (by omega)) (h0_3 _ (by omega)) (h2_3 _ (by omega))]
    generalize state t (x - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t _ _ (by omega)) (h1_1 _ (by omega)) (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t _ _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t _ _ (by omega)) (h2_2 _ (by omega)) (q_far t _ _ (by omega)) (h1_1 _ (by omega)) (q_far t _ _ (by omega))]
    decide

/-- The tip at `t ≡ 2` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip2 (t : ℕ) (H : Tip2 t) : Tip3 (t + 1) := by
  unfold Tip2 at H
  unfold Tip3
  obtain ⟨h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_4, h1_2, h1_1, h2_3, h2_2⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ rfl (h1_4 _ (by omega)) (h1_2 _ (by omega)) (h0_3 _ (by omega)) (h2_3 _ (by omega))]
    generalize state t x 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t _ _ (by omega)) (h1_1 _ (by omega)) (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t _ _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega))]
    decide

/-- The tip at `t ≡ 3` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip3 (t : ℕ) (H : Tip3 t) : Tip0 (t + 1) := by
  unfold Tip3 at H
  unfold Tip0
  obtain ⟨h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_4, h1_2, h1_1, h2_3⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t _ _ (by omega)) (h1_1 _ (by omega)) (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ rfl (h2_3 _ (by omega)) (q_far t _ _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega))]
    generalize state t x 2 = u0
    cases u0 <;> decide

/-- The five cells at the origin force themselves. -/
lemma q_org (t : ℕ) (H : Org t) : Org (t + 1) := by
  unfold Org at H
  unfold Org
  obtain ⟨h00, h10, h20, h11, h21⟩ := H
  have h01 : state t 0 1 = false := by
    rw [q_symT t 1 0]
    exact h10
  have h12 : state t 1 2 = true := by
    rw [q_symT t 2 1]
    exact h21
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have a1 : state t (0 - 1) 0 = false := by
      rw [show (0 : ℤ) - 1 = -1 by norm_num, q_symX t 1 0]
      exact h10
    have a2 : state t (0 + 1) 0 = false := by
      rw [show (0 : ℤ) + 1 = 1 by norm_num]
      exact h10
    rw [q_loc0 t 0 _ _ _ _ h00 a1 a2 h01]
    decide
  · have a1 : state t (1 - 1) 0 = true := by
      rw [show (1 : ℤ) - 1 = 0 by norm_num]
      exact h00
    have a2 : state t (1 + 1) 0 = true := by
      rw [show (1 : ℤ) + 1 = 2 by norm_num]
      exact h20
    rw [q_loc0 t 1 _ _ _ _ h10 a1 a2 h11]
    decide
  · have a1 : state t (2 - 1) 0 = false := by
      rw [show (2 : ℤ) - 1 = 1 by norm_num]
      exact h10
    rw [q_loc0 t 2 _ _ _ _ h20 a1 rfl h21]
    generalize state t (2 + 1) 0 = u
    cases u <;> decide
  · have a1 : state t (1 - 1) 1 = false := by
      rw [show (1 : ℤ) - 1 = 0 by norm_num]
      exact h01
    have a2 : state t (1 + 1) 1 = true := by
      rw [show (1 : ℤ) + 1 = 2 by norm_num]
      exact h21
    rw [q_loc1 t 1 _ _ _ _ _ h11 a1 a2 h10 h12]
    decide
  · have a1 : state t (2 - 1) 1 = true := by
      rw [show (2 : ℤ) - 1 = 1 by norm_num]
      exact h11
    rw [q_loc1 t 2 _ _ _ _ _ h21 a1 rfl h20 rfl]
    generalize state t (2 + 1) 1 = u
    generalize state t 2 2 = v
    cases u <;> cases v <;> decide

lemma q_A (t : ℕ) (hA : ∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true)
    (hB : ∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) (hI : AxIn t) :
    ∀ z : ℤ, 3 ≤ z → z + 4 ≤ (t : ℤ) → state t z 0 = true := by
  intro z hz0 hz
  rcases (by omega : z + 6 ≤ (t : ℤ) ∨ z = (t : ℤ) - 5 ∨ z = (t : ℤ) - 4) with h | h | h
  · exact hI z hz0 h
  · exact hA z h
  · exact hB z h

/-- The inner axis stays ON: an ON cell with two ON horizontal neighbours stays ON, because its two
vertical neighbours are equal. -/
lemma q_inner (t : ℕ) (hA : ∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true)
    (hB : ∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) (h2 : state t 2 0 = true)
    (hI : AxIn t) : AxIn (t + 1) := by
  intro x hx0 hx
  have A := q_A t hA hB hI
  have hc := A x hx0 (by omega)
  have hr := A (x + 1) (by omega) (by omega)
  have hl : state t (x - 1) 0 = true := by
    rcases (by omega : x = 3 ∨ 4 ≤ x) with h | h
    · subst h
      rw [show (3 : ℤ) - 1 = 2 by norm_num]
      exact h2
    · exact A (x - 1) (by omega) (by omega)
  rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
  generalize state t x 1 = u
  cases u <;> decide

lemma q_full0 (t : ℕ) (H : Tip0 t ∧ Org t ∧ AxIn t) :
    Tip1 (t + 1) ∧ Org (t + 1) ∧ AxIn (t + 1) := by
  obtain ⟨H, hO, hI⟩ := H
  have hT := q_tip0 t H
  unfold Tip0 at H
  obtain ⟨h0_5, h0_4, -, -, -, -, -, -, -⟩ := H
  have hO' := q_org t hO
  unfold Org at hO
  exact ⟨hT, hO', q_inner t h0_5 h0_4 hO.2.2.1 hI⟩

lemma q_full1 (t : ℕ) (H : Tip1 t ∧ Org t ∧ AxIn t) :
    Tip2 (t + 1) ∧ Org (t + 1) ∧ AxIn (t + 1) := by
  obtain ⟨H, hO, hI⟩ := H
  have hT := q_tip1 t H
  unfold Tip1 at H
  obtain ⟨h0_5, h0_4, -, -, -, -, -, -, -, -, -⟩ := H
  have hO' := q_org t hO
  unfold Org at hO
  exact ⟨hT, hO', q_inner t h0_5 h0_4 hO.2.2.1 hI⟩

lemma q_full2 (t : ℕ) (H : Tip2 t ∧ Org t ∧ AxIn t) :
    Tip3 (t + 1) ∧ Org (t + 1) ∧ AxIn (t + 1) := by
  obtain ⟨H, hO, hI⟩ := H
  have hT := q_tip2 t H
  unfold Tip2 at H
  obtain ⟨h0_5, h0_4, -, -, -, -, -, -, -, -, -⟩ := H
  have hO' := q_org t hO
  unfold Org at hO
  exact ⟨hT, hO', q_inner t h0_5 h0_4 hO.2.2.1 hI⟩

lemma q_full3 (t : ℕ) (H : Tip3 t ∧ Org t ∧ AxIn t) :
    Tip0 (t + 1) ∧ Org (t + 1) ∧ AxIn (t + 1) := by
  obtain ⟨H, hO, hI⟩ := H
  have hT := q_tip3 t H
  unfold Tip3 at H
  obtain ⟨h0_5, h0_4, -, -, -, -, -, -, -, -⟩ := H
  have hO' := q_org t hO
  unfold Org at hO
  exact ⟨hT, hO', q_inner t h0_5 h0_4 hO.2.2.1 hI⟩

/-- Cells known at time 4; `k:v` stands for the cell `(t - k, y)`. row 0: 7:OFF, 6:ON, 5:OFF, 4:ON, 3:OFF, 2:ON, 1:OFF, 0:ON; row 1: 6:ON, 5:ON, 3:ON, 2:ON, 1:ON; row 2: 5:ON, 3:ON; row 3: 4:OFF, 3:ON. -/
def E4 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true)

/-- Cells known at time 5; `k:v` stands for the cell `(t - k, y)`. row 0: 7:ON, 6:OFF, 5:ON, 4:OFF, 3:ON, 2:OFF, 1:ON, 0:ON; row 1: 6:ON, 4:ON, 3:ON, 2:OFF, 1:ON; row 2: 5:ON, 4:ON, 3:ON, 2:ON. -/
def E5 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true)

/-- Cells known at time 6; `k:v` stands for the cell `(t - k, y)`. row 0: 7:OFF, 6:ON, 5:OFF, 4:ON, 3:ON, 2:ON, 1:OFF, 0:ON; row 1: 5:ON, 4:ON, 2:OFF, 1:ON; row 2: 5:ON, 3:OFF, 2:ON. -/
def E6 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true)

/-- Cells known at time 7; `k:v` stands for the cell `(t - k, y)`. row 0: 7:ON, 6:OFF, 5:ON, 4:ON, 3:OFF, 2:OFF, 1:ON, 0:ON; row 1: 6:ON, 5:ON, 4:ON, 2:ON, 1:ON; row 2: 3:ON. -/
def E7 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true)

/-- The cells at time 4, computed from the definition. -/
lemma q_b4_h0_7 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 7 → state 4 x 0 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_6 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 6 → state 4 x 0 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_5 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 5 → state 4 x 0 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_4 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 4 → state 4 x 0 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_3 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 3 → state 4 x 0 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_2 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 2 → state 4 x 0 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_1 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 1 → state 4 x 0 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_0 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 0 → state 4 x 0 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h1_6 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 6 → state 4 x 1 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h1_5 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 5 → state 4 x 1 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h1_3 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 3 → state 4 x 1 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h1_2 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 2 → state 4 x 1 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h1_1 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 1 → state 4 x 1 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h2_5 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 5 → state 4 x 2 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h2_3 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 3 → state 4 x 2 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h3_4 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 4 → state 4 x 3 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h3_3 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 3 → state 4 x 3 = true := by
  intro x hx
  subst hx
  decide

lemma q_E4 : E4 4 := by
  unfold E4
  exact ⟨q_b4_h0_7, q_b4_h0_6, q_b4_h0_5, q_b4_h0_4, q_b4_h0_3, q_b4_h0_2, q_b4_h0_1, q_b4_h0_0, q_b4_h1_6, q_b4_h1_5, q_b4_h1_3, q_b4_h1_2, q_b4_h1_1, q_b4_h2_5, q_b4_h2_3, q_b4_h3_4, q_b4_h3_3⟩

lemma q_e4 (t : ℕ) (ht : t = 4) (H : E4 t) : E5 (t + 1) := by
  unfold E4 at H
  unfold E5
  obtain ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_6, h1_5, h1_3, h1_2, h1_1, h2_5, h2_3, h3_4, h3_3⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_6 _ (by omega)) (h0_7 _ (by omega)) (h0_5 _ (by omega)) (h1_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_5 _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_4 _ (by omega)) (h0_5 _ (by omega)) (h0_3 _ (by omega)) rfl]
    generalize state t x 1 = u0
    cases u0 <;> decide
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_5 _ (by omega)) (h1_6 _ (by omega)) rfl (h0_5 _ (by omega)) (h2_5 _ (by omega))]
    generalize state t (x + 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_3 _ (by omega)) rfl (h1_2 _ (by omega)) (h0_3 _ (by omega)) (h2_3 _ (by omega))]
    generalize state t (x - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t _ _ (by omega)) (h1_1 _ (by omega)) (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ rfl (h2_5 _ (by omega)) (h2_3 _ (by omega)) rfl (h3_4 _ (by omega))]
    generalize state t x 1 = u0
    generalize state t x 2 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_3 _ (by omega)) rfl rfl (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    generalize state t (x + 1) 2 = u0
    generalize state t (x - 1) 2 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ rfl (h2_3 _ (by omega)) (q_far t _ _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega))]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t _ _ (by omega)) rfl (q_far t _ _ (by omega)) (h1_1 _ (by omega)) (q_far t _ _ (by omega))]
    generalize state t (x - 1) 2 = u0
    cases u0 <;> decide

lemma q_E5 : E5 5 := q_e4 4 rfl q_E4

lemma q_e5 (t : ℕ) (ht : t = 5) (H : E5 t) : E6 (t + 1) := by
  unfold E5 at H
  unfold E6
  obtain ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_6, h1_4, h1_3, h1_2, h1_1, h2_5, h2_4, h2_3, h2_2⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_6 _ (by omega)) (h0_7 _ (by omega)) (h0_5 _ (by omega)) (h1_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_5 _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) rfl]
    generalize state t x 1 = u0
    cases u0 <;> decide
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_4 _ (by omega)) rfl (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    generalize state t (x - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_3 _ (by omega)) (h1_4 _ (by omega)) (h1_2 _ (by omega)) (h0_3 _ (by omega)) (h2_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t _ _ (by omega)) (h1_1 _ (by omega)) (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_4 _ (by omega)) (h2_5 _ (by omega)) (h2_3 _ (by omega)) (h1_4 _ (by omega)) rfl]
    generalize state t x 3 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t _ _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t _ _ (by omega)) (h2_2 _ (by omega)) (q_far t _ _ (by omega)) (h1_1 _ (by omega)) (q_far t _ _ (by omega))]
    decide

lemma q_E6 : E6 6 := q_e5 5 rfl q_E5

lemma q_e6 (t : ℕ) (ht : t = 6) (H : E6 t) : E7 (t + 1) := by
  unfold E6 at H
  unfold E7
  obtain ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_5, h1_4, h1_2, h1_1, h2_5, h2_3, h2_2⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_5 _ (by omega)) rfl (h1_4 _ (by omega)) (h0_5 _ (by omega)) (h2_5 _ (by omega))]
    generalize state t (x - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_4 _ (by omega)) (h1_5 _ (by omega)) rfl (h0_4 _ (by omega)) rfl]
    generalize state t (x + 1) 1 = u0
    generalize state t x 2 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ rfl (h1_4 _ (by omega)) (h1_2 _ (by omega)) (h0_3 _ (by omega)) (h2_3 _ (by omega))]
    generalize state t x 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t _ _ (by omega)) (h1_1 _ (by omega)) (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t _ _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega))]
    decide

lemma q_E7 : E7 7 := q_e6 6 rfl q_E6

/-- The invariant at time 7. -/
lemma q_base7 : Tip3 7 ∧ Org 7 ∧ AxIn 7 := by
  have H := q_E7
  unfold E7 at H
  obtain ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_6, h1_5, h1_4, h1_2, h1_1, h2_3⟩ := H
  refine ⟨?_, ?_, ?_⟩
  · unfold Tip3
    exact ⟨h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_4, h1_2, h1_1, h2_3⟩
  · unfold Org
    exact ⟨h0_7 0 (by omega), h0_6 1 (by omega), h0_5 2 (by omega), h1_6 1 (by omega), h1_5 2 (by omega)⟩
  · intro x h3 h6
    exfalso
    omega

/-- The invariant holds from time 7 on. -/
lemma q_inv (j : ℕ) : (Tip3 (4 * j + 7) ∧ Org (4 * j + 7) ∧ AxIn (4 * j + 7)) ∧
    (Tip0 (4 * j + 8) ∧ Org (4 * j + 8) ∧ AxIn (4 * j + 8)) ∧
    (Tip1 (4 * j + 9) ∧ Org (4 * j + 9) ∧ AxIn (4 * j + 9)) ∧
    (Tip2 (4 * j + 10) ∧ Org (4 * j + 10) ∧ AxIn (4 * j + 10)) := by
  induction j with
  | zero =>
    have A0 : (Tip3 (7) ∧ Org (7) ∧ AxIn (7)) := q_base7
    have A1 : (Tip0 (8) ∧ Org (8) ∧ AxIn (8)) := q_full3 7 A0
    have A2 : (Tip1 (9) ∧ Org (9) ∧ AxIn (9)) := q_full0 8 A1
    have A3 : (Tip2 (10) ∧ Org (10) ∧ AxIn (10)) := q_full1 9 A2
    exact ⟨A0, A1, A2, A3⟩
  | succ j ih =>
    have A0 := q_full2 _ ih.2.2.2
    have A1 := q_full3 _ A0
    have A2 := q_full0 _ A1
    have A3 := q_full1 _ A2
    have e0 : 4 * (j + 1) + 7 = 4 * j + 10 + 1 := by ring
    have e1 : 4 * (j + 1) + 8 = 4 * j + 10 + 1 + 1 := by ring
    have e2 : 4 * (j + 1) + 9 = 4 * j + 10 + 1 + 1 + 1 := by ring
    have e3 : 4 * (j + 1) + 10 = 4 * j + 10 + 1 + 1 + 1 + 1 := by ring
    rw [e0, e1, e2, e3]
    exact ⟨A0, A1, A2, A3⟩

/-- The axis `[0, t]` at times `t ≡ 0 (mod 4)`, `t ≥ 7`: the cell `1` and the cells `t - k` for `k` in [1] are OFF, all the others are ON. -/
def Ax0 (t : ℕ) : Prop :=
  (∀ x : ℤ, 0 ≤ x → x ≤ (t : ℤ) → x ≠ 1 → x ≠ (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false)

/-- The axis `[0, t]` at times `t ≡ 1 (mod 4)`, `t ≥ 7`: the cell `1` and the cells `t - k` for `k` in [2] are OFF, all the others are ON. -/
def Ax1 (t : ℕ) : Prop :=
  (∀ x : ℤ, 0 ≤ x → x ≤ (t : ℤ) → x ≠ 1 → x ≠ (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false)

/-- The axis `[0, t]` at times `t ≡ 2 (mod 4)`, `t ≥ 7`: the cell `1` and the cells `t - k` for `k` in [1] are OFF, all the others are ON. -/
def Ax2 (t : ℕ) : Prop :=
  (∀ x : ℤ, 0 ≤ x → x ≤ (t : ℤ) → x ≠ 1 → x ≠ (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false)

/-- The axis `[0, t]` at times `t ≡ 3 (mod 4)`, `t ≥ 7`: the cell `1` and the cells `t - k` for `k` in [2, 3] are OFF, all the others are ON. -/
def Ax3 (t : ℕ) : Prop :=
  (∀ x : ℤ, 0 ≤ x → x ≤ (t : ℤ) → x ≠ 1 → x ≠ (t : ℤ) - 2 → x ≠ (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false)

lemma q_ax0 (t : ℕ) (H : Tip0 t ∧ Org t ∧ AxIn t) : Ax0 t := by
  obtain ⟨H, hO, hI⟩ := H
  unfold Tip0 at H
  unfold Org at hO
  obtain ⟨h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -⟩ := H
  obtain ⟨h00, h10, h20, -, -⟩ := hO
  unfold Ax0
  refine ⟨?_, ?_, h0_1⟩
  · intro x h0 h1 hnex1 hnek1
    rcases (by omega : x = 0 ∨ x = 2 ∨ (3 ≤ x ∧ x + 6 ≤ (t : ℤ)) ∨ x = (t : ℤ) - 5 ∨ x = (t : ℤ) - 4 ∨ x = (t : ℤ) - 3 ∨ x = (t : ℤ) - 2 ∨ x = (t : ℤ) - 0) with h | h | h | h | h | h | h | h
    · subst h
      exact h00
    · subst h
      exact h20
    · exact hI x h.1 h.2
    · exact h0_5 x h
    · exact h0_4 x h
    · exact h0_3 x h
    · exact h0_2 x h
    · exact h0_0 x h
  · intro x h
    subst h
    exact h10

lemma q_ax1 (t : ℕ) (H : Tip1 t ∧ Org t ∧ AxIn t) : Ax1 t := by
  obtain ⟨H, hO, hI⟩ := H
  unfold Tip1 at H
  unfold Org at hO
  obtain ⟨h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -⟩ := H
  obtain ⟨h00, h10, h20, -, -⟩ := hO
  unfold Ax1
  refine ⟨?_, ?_, h0_2⟩
  · intro x h0 h1 hnex1 hnek2
    rcases (by omega : x = 0 ∨ x = 2 ∨ (3 ≤ x ∧ x + 6 ≤ (t : ℤ)) ∨ x = (t : ℤ) - 5 ∨ x = (t : ℤ) - 4 ∨ x = (t : ℤ) - 3 ∨ x = (t : ℤ) - 1 ∨ x = (t : ℤ) - 0) with h | h | h | h | h | h | h | h
    · subst h
      exact h00
    · subst h
      exact h20
    · exact hI x h.1 h.2
    · exact h0_5 x h
    · exact h0_4 x h
    · exact h0_3 x h
    · exact h0_1 x h
    · exact h0_0 x h
  · intro x h
    subst h
    exact h10

lemma q_ax2 (t : ℕ) (H : Tip2 t ∧ Org t ∧ AxIn t) : Ax2 t := by
  obtain ⟨H, hO, hI⟩ := H
  unfold Tip2 at H
  unfold Org at hO
  obtain ⟨h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -⟩ := H
  obtain ⟨h00, h10, h20, -, -⟩ := hO
  unfold Ax2
  refine ⟨?_, ?_, h0_1⟩
  · intro x h0 h1 hnex1 hnek1
    rcases (by omega : x = 0 ∨ x = 2 ∨ (3 ≤ x ∧ x + 6 ≤ (t : ℤ)) ∨ x = (t : ℤ) - 5 ∨ x = (t : ℤ) - 4 ∨ x = (t : ℤ) - 3 ∨ x = (t : ℤ) - 2 ∨ x = (t : ℤ) - 0) with h | h | h | h | h | h | h | h
    · subst h
      exact h00
    · subst h
      exact h20
    · exact hI x h.1 h.2
    · exact h0_5 x h
    · exact h0_4 x h
    · exact h0_3 x h
    · exact h0_2 x h
    · exact h0_0 x h
  · intro x h
    subst h
    exact h10

lemma q_ax3 (t : ℕ) (H : Tip3 t ∧ Org t ∧ AxIn t) : Ax3 t := by
  obtain ⟨H, hO, hI⟩ := H
  unfold Tip3 at H
  unfold Org at hO
  obtain ⟨h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -⟩ := H
  obtain ⟨h00, h10, h20, -, -⟩ := hO
  unfold Ax3
  refine ⟨?_, ?_, h0_2, h0_3⟩
  · intro x h0 h1 hnex1 hnek2 hnek3
    rcases (by omega : x = 0 ∨ x = 2 ∨ (3 ≤ x ∧ x + 6 ≤ (t : ℤ)) ∨ x = (t : ℤ) - 5 ∨ x = (t : ℤ) - 4 ∨ x = (t : ℤ) - 1 ∨ x = (t : ℤ) - 0) with h | h | h | h | h | h | h
    · subst h
      exact h00
    · subst h
      exact h20
    · exact hI x h.1 h.2
    · exact h0_5 x h
    · exact h0_4 x h
    · exact h0_1 x h
    · exact h0_0 x h
  · intro x h
    subst h
    exact h10

lemma q_axis7 (j : ℕ) : Ax3 (4 * j + 7) := q_ax3 _ (q_inv j).1
lemma q_axis8 (j : ℕ) : Ax0 (4 * j + 8) := q_ax0 _ (q_inv j).2.1
lemma q_axis9 (j : ℕ) : Ax1 (4 * j + 9) := q_ax1 _ (q_inv j).2.2.1
lemma q_axis10 (j : ℕ) : Ax2 (4 * j + 10) := q_ax2 _ (q_inv j).2.2.2

lemma q_geo (N : ℕ) : 9 * ∑ k ∈ Finset.range N, 10 ^ k + 1 = 10 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma q_geo_rev (n : ℕ) : 9 * ∑ i ∈ Finset.range (n + 1), 10 ^ (n - i) + 1 = 10 ^ (n + 1) := by
  have h : ∑ i ∈ Finset.range (n + 1), 10 ^ (n - i) = ∑ k ∈ Finset.range (n + 1), 10 ^ k := by
    rw [← Finset.sum_range_reflect (fun k => 10 ^ k) (n + 1)]
    rfl
  rw [h]
  exact q_geo (n + 1)

/-- A digit string with a single 1, at place `c`. -/
lemma q_only_on (n c : ℕ) (hc : c ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (if i = c then 10 ^ (n - i) else 0) = 10 ^ (n - c) := by
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]

/-- The digit sum. -/
def dN (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i)

lemma a_eq (n : ℕ) : (a n : ℤ) = (dN n : ℤ) := by
  have h : a n = dN n := by
    rfl
  rw [h]

/-- The digit sum at times `n ≡ 0 (mod 4)`, `n ≥ 7` (the exponents are left unsimplified). -/
lemma q_dig0 (n : ℕ) (hn : 7 ≤ n) (H : Ax0 n) : 9 * dN n + 9 * 10 ^ (n - (n - 1)) + 9 * 10 ^ (n - 1) + 1 = 10 ^ (n + 1) := by
  unfold Ax0 at H
  obtain ⟨hB, hkx1, hkk1⟩ := H
  have e : ∀ i ∈ Finset.range (n + 1),
      (state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i) + (if i = n - 1 then 10 ^ (n - i) else 0) + (if i = 1 then 10 ^ (n - i) else 0) =
        10 ^ (n - i) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state n ((i : ℤ) - (n : ℤ)) 0 = state n ((n : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - (n : ℤ) = -((n : ℤ) - (i : ℤ)) by ring]
      exact q_symX n _ 0
    rw [hs]
    by_cases htx1 : i = n - 1
    · rw [hkx1 ((n : ℤ) - (i : ℤ)) (by omega), if_pos htx1, if_neg (show ¬ i = 1 by omega)]
      simp
    · by_cases htk1 : i = 1
      · rw [hkk1 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ i = n - 1 by omega), if_pos htk1]
        simp
      · rw [hB ((n : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega) (by omega), if_neg htx1, if_neg htk1]
        simp
  have hs := Finset.sum_congr rfl e
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, q_only_on n (n - 1) (by omega), q_only_on n 1 (by omega)] at hs
  have h2 := q_geo_rev n
  unfold dN
  omega

/-- The digit sum at times `n ≡ 1 (mod 4)`, `n ≥ 7` (the exponents are left unsimplified). -/
lemma q_dig1 (n : ℕ) (hn : 7 ≤ n) (H : Ax1 n) : 9 * dN n + 9 * 10 ^ (n - (n - 1)) + 9 * 10 ^ (n - 2) + 1 = 10 ^ (n + 1) := by
  unfold Ax1 at H
  obtain ⟨hB, hkx1, hkk2⟩ := H
  have e : ∀ i ∈ Finset.range (n + 1),
      (state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i) + (if i = n - 1 then 10 ^ (n - i) else 0) + (if i = 2 then 10 ^ (n - i) else 0) =
        10 ^ (n - i) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state n ((i : ℤ) - (n : ℤ)) 0 = state n ((n : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - (n : ℤ) = -((n : ℤ) - (i : ℤ)) by ring]
      exact q_symX n _ 0
    rw [hs]
    by_cases htx1 : i = n - 1
    · rw [hkx1 ((n : ℤ) - (i : ℤ)) (by omega), if_pos htx1, if_neg (show ¬ i = 2 by omega)]
      simp
    · by_cases htk2 : i = 2
      · rw [hkk2 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ i = n - 1 by omega), if_pos htk2]
        simp
      · rw [hB ((n : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega) (by omega), if_neg htx1, if_neg htk2]
        simp
  have hs := Finset.sum_congr rfl e
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, q_only_on n (n - 1) (by omega), q_only_on n 2 (by omega)] at hs
  have h2 := q_geo_rev n
  unfold dN
  omega

/-- The digit sum at times `n ≡ 2 (mod 4)`, `n ≥ 7` (the exponents are left unsimplified). -/
lemma q_dig2 (n : ℕ) (hn : 7 ≤ n) (H : Ax2 n) : 9 * dN n + 9 * 10 ^ (n - (n - 1)) + 9 * 10 ^ (n - 1) + 1 = 10 ^ (n + 1) := by
  unfold Ax2 at H
  obtain ⟨hB, hkx1, hkk1⟩ := H
  have e : ∀ i ∈ Finset.range (n + 1),
      (state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i) + (if i = n - 1 then 10 ^ (n - i) else 0) + (if i = 1 then 10 ^ (n - i) else 0) =
        10 ^ (n - i) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state n ((i : ℤ) - (n : ℤ)) 0 = state n ((n : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - (n : ℤ) = -((n : ℤ) - (i : ℤ)) by ring]
      exact q_symX n _ 0
    rw [hs]
    by_cases htx1 : i = n - 1
    · rw [hkx1 ((n : ℤ) - (i : ℤ)) (by omega), if_pos htx1, if_neg (show ¬ i = 1 by omega)]
      simp
    · by_cases htk1 : i = 1
      · rw [hkk1 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ i = n - 1 by omega), if_pos htk1]
        simp
      · rw [hB ((n : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega) (by omega), if_neg htx1, if_neg htk1]
        simp
  have hs := Finset.sum_congr rfl e
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, q_only_on n (n - 1) (by omega), q_only_on n 1 (by omega)] at hs
  have h2 := q_geo_rev n
  unfold dN
  omega

/-- The digit sum at times `n ≡ 3 (mod 4)`, `n ≥ 7` (the exponents are left unsimplified). -/
lemma q_dig3 (n : ℕ) (hn : 7 ≤ n) (H : Ax3 n) : 9 * dN n + 9 * 10 ^ (n - (n - 1)) + 9 * 10 ^ (n - 2) + 9 * 10 ^ (n - 3) + 1 = 10 ^ (n + 1) := by
  unfold Ax3 at H
  obtain ⟨hB, hkx1, hkk2, hkk3⟩ := H
  have e : ∀ i ∈ Finset.range (n + 1),
      (state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i) + (if i = n - 1 then 10 ^ (n - i) else 0) + (if i = 2 then 10 ^ (n - i) else 0) + (if i = 3 then 10 ^ (n - i) else 0) =
        10 ^ (n - i) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state n ((i : ℤ) - (n : ℤ)) 0 = state n ((n : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - (n : ℤ) = -((n : ℤ) - (i : ℤ)) by ring]
      exact q_symX n _ 0
    rw [hs]
    by_cases htx1 : i = n - 1
    · rw [hkx1 ((n : ℤ) - (i : ℤ)) (by omega), if_pos htx1, if_neg (show ¬ i = 2 by omega), if_neg (show ¬ i = 3 by omega)]
      simp
    · by_cases htk2 : i = 2
      · rw [hkk2 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ i = n - 1 by omega), if_pos htk2, if_neg (show ¬ i = 3 by omega)]
        simp
      · by_cases htk3 : i = 3
        · rw [hkk3 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ i = n - 1 by omega), if_neg (show ¬ i = 2 by omega), if_pos htk3]
          simp
        · rw [hB ((n : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega) (by omega) (by omega), if_neg htx1, if_neg htk2, if_neg htk3]
          simp
  have hs := Finset.sum_congr rfl e
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, q_only_on n (n - 1) (by omega), q_only_on n 2 (by omega), q_only_on n 3 (by omega)] at hs
  have h2 := q_geo_rev n
  unfold dN
  omega

/-- The digit sums from time 7 on. -/
lemma q_v (j : ℕ) : (9 * dN (4 * j + 7) + 9 * 10 ^ 1 + 9 * 10 ^ (4 * j + 5) + 9 * 10 ^ (4 * j + 4) + 1 = 10 ^ (4 * j + 7 + 1)) ∧
    (9 * dN (4 * j + 8) + 9 * 10 ^ 1 + 9 * 10 ^ (4 * j + 7) + 1 = 10 ^ (4 * j + 8 + 1)) ∧
    (9 * dN (4 * j + 9) + 9 * 10 ^ 1 + 9 * 10 ^ (4 * j + 7) + 1 = 10 ^ (4 * j + 9 + 1)) ∧
    (9 * dN (4 * j + 10) + 9 * 10 ^ 1 + 9 * 10 ^ (4 * j + 9) + 1 = 10 ^ (4 * j + 10 + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := q_dig3 (4 * j + 7) (by omega) (q_axis7 j)
    rw [show 4 * j + 7 - (4 * j + 7 - 1) = 1 by omega, show 4 * j + 7 - 2 = 4 * j + 5 by omega, show 4 * j + 7 - 3 = 4 * j + 4 by omega] at h
    exact h
  · have h := q_dig0 (4 * j + 8) (by omega) (q_axis8 j)
    rw [show 4 * j + 8 - (4 * j + 8 - 1) = 1 by omega, show 4 * j + 8 - 1 = 4 * j + 7 by omega] at h
    exact h
  · have h := q_dig1 (4 * j + 9) (by omega) (q_axis9 j)
    rw [show 4 * j + 9 - (4 * j + 9 - 1) = 1 by omega, show 4 * j + 9 - 2 = 4 * j + 7 by omega] at h
    exact h
  · have h := q_dig2 (4 * j + 10) (by omega) (q_axis10 j)
    rw [show 4 * j + 10 - (4 * j + 10 - 1) = 1 by omega, show 4 * j + 10 - 1 = 4 * j + 9 by omega] at h
    exact h

lemma q_d_0 : dN 0 = 1 := by decide
lemma q_d_1 : dN 1 = 11 := by decide
lemma q_d_2 : dN 2 = 101 := by decide
lemma q_d_3 : dN 3 = 1101 := by decide
lemma q_d_4 : dN 4 = 10101 := by decide
lemma q_d_5 : dN 5 = 110101 := by
  have H := q_E5
  unfold E5 at H
  obtain ⟨-, -, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -⟩ := H
  have e : ∀ i ∈ Finset.range (5 + 1),
      (state 5 ((i : ℤ) - ((5 : ℕ) : ℤ)) 0).toNat * 10 ^ (5 - i) =
        (if i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5 then 10 ^ (5 - i) else 0) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state 5 ((i : ℤ) - ((5 : ℕ) : ℤ)) 0 = state 5 (((5 : ℕ) : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - ((5 : ℕ) : ℤ) = -(((5 : ℕ) : ℤ) - (i : ℤ)) by ring]
      exact q_symX 5 _ 0
    rw [hs]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h0_0 (((5 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_1 (((5 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_2 (((5 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_3 (((5 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_4 (((5 : ℕ) : ℤ) - ((4 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_5 (((5 : ℕ) : ℤ) - ((5 : ℕ) : ℤ)) (by norm_num)]
      decide
  unfold dN
  rw [Finset.sum_congr rfl e]
  decide
lemma q_d_6 : dN 6 = 1011101 := by
  have H := q_E6
  unfold E6 at H
  obtain ⟨-, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -⟩ := H
  have e : ∀ i ∈ Finset.range (6 + 1),
      (state 6 ((i : ℤ) - ((6 : ℕ) : ℤ)) 0).toNat * 10 ^ (6 - i) =
        (if i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 6 then 10 ^ (6 - i) else 0) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state 6 ((i : ℤ) - ((6 : ℕ) : ℤ)) 0 = state 6 (((6 : ℕ) : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - ((6 : ℕ) : ℤ) = -(((6 : ℕ) : ℤ) - (i : ℤ)) by ring]
      exact q_symX 6 _ 0
    rw [hs]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h0_0 (((6 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_1 (((6 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_2 (((6 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_3 (((6 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_4 (((6 : ℕ) : ℤ) - ((4 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_5 (((6 : ℕ) : ℤ) - ((5 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_6 (((6 : ℕ) : ℤ) - ((6 : ℕ) : ℤ)) (by norm_num)]
      decide
  unfold dN
  rw [Finset.sum_congr rfl e]
  decide
lemma q_d_7 : dN 7 = 11001101 := by
  have key : ∀ j : ℕ, j = 0 → dN (4 * j + 7) = 11001101 := by
    intro j hj
    have h := (q_v j).1
    have e0 : (10 : ℕ) ^ (4 * j + 5) = 100000 := by
      subst hj
      norm_num
    have e1 : (10 : ℕ) ^ (4 * j + 4) = 10000 := by
      subst hj
      norm_num
    have e2 : (10 : ℕ) ^ (4 * j + 7 + 1) = 100000000 := by
      subst hj
      norm_num
    rw [e0, e1, e2] at h
    generalize dN (4 * j + 7) = d at h ⊢
    omega
  exact key 0 rfl
lemma q_d_8 : dN 8 = 101111101 := by
  have key : ∀ j : ℕ, j = 0 → dN (4 * j + 8) = 101111101 := by
    intro j hj
    have h := (q_v j).2.1
    have e0 : (10 : ℕ) ^ (4 * j + 7) = 10000000 := by
      subst hj
      norm_num
    have e1 : (10 : ℕ) ^ (4 * j + 8 + 1) = 1000000000 := by
      subst hj
      norm_num
    rw [e0, e1] at h
    generalize dN (4 * j + 8) = d at h ⊢
    omega
  exact key 0 rfl
lemma q_d_9 : dN 9 = 1101111101 := by
  have key : ∀ j : ℕ, j = 0 → dN (4 * j + 9) = 1101111101 := by
    intro j hj
    have h := (q_v j).2.2.1
    have e0 : (10 : ℕ) ^ (4 * j + 7) = 10000000 := by
      subst hj
      norm_num
    have e1 : (10 : ℕ) ^ (4 * j + 9 + 1) = 10000000000 := by
      subst hj
      norm_num
    rw [e0, e1] at h
    generalize dN (4 * j + 9) = d at h ⊢
    omega
  exact key 0 rfl
lemma q_d_10 : dN 10 = 10111111101 := by
  have key : ∀ j : ℕ, j = 0 → dN (4 * j + 10) = 10111111101 := by
    intro j hj
    have h := (q_v j).2.2.2
    have e0 : (10 : ℕ) ^ (4 * j + 9) = 1000000000 := by
      subst hj
      norm_num
    have e1 : (10 : ℕ) ^ (4 * j + 10 + 1) = 100000000000 := by
      subst hj
      norm_num
    rw [e0, e1] at h
    generalize dN (4 * j + 10) = d at h ⊢
    omega
  exact key 0 rfl
lemma q_d_11 : dN 11 = 110011111101 := by
  have key : ∀ j : ℕ, j = 1 → dN (4 * j + 7) = 110011111101 := by
    intro j hj
    have h := (q_v j).1
    have e0 : (10 : ℕ) ^ (4 * j + 5) = 1000000000 := by
      subst hj
      norm_num
    have e1 : (10 : ℕ) ^ (4 * j + 4) = 100000000 := by
      subst hj
      norm_num
    have e2 : (10 : ℕ) ^ (4 * j + 7 + 1) = 1000000000000 := by
      subst hj
      norm_num
    rw [e0, e1, e2] at h
    generalize dN (4 * j + 7) = d at h ⊢
    omega
  exact key 1 rfl
lemma a0 : a 0 = 1 := by
  have h := a_eq 0
  rw [q_d_0] at h
  exact_mod_cast h
lemma a1 : a 1 = 11 := by
  have h := a_eq 1
  rw [q_d_1] at h
  exact_mod_cast h
lemma a2 : a 2 = 101 := by
  have h := a_eq 2
  rw [q_d_2] at h
  exact_mod_cast h
lemma a3 : a 3 = 1101 := by
  have h := a_eq 3
  rw [q_d_3] at h
  exact_mod_cast h
lemma a4 : a 4 = 10101 := by
  have h := a_eq 4
  rw [q_d_4] at h
  exact_mod_cast h
lemma a5 : a 5 = 110101 := by
  have h := a_eq 5
  rw [q_d_5] at h
  exact_mod_cast h
lemma a6 : a 6 = 1011101 := by
  have h := a_eq 6
  rw [q_d_6] at h
  exact_mod_cast h
lemma a7 : a 7 = 11001101 := by
  have h := a_eq 7
  rw [q_d_7] at h
  exact_mod_cast h
lemma a8 : a 8 = 101111101 := by
  have h := a_eq 8
  rw [q_d_8] at h
  exact_mod_cast h
lemma a9 : a 9 = 1101111101 := by
  have h := a_eq 9
  rw [q_d_9] at h
  exact_mod_cast h
lemma a10 : a 10 = 10111111101 := by
  have h := a_eq 10
  rw [q_d_10] at h
  exact_mod_cast h
lemma a11 : a 11 = 110011111101 := by
  have h := a_eq 11
  rw [q_d_11] at h
  exact_mod_cast h

/-- The recurrence, from index 12 on (from the digit sums). -/
lemma q_rec_hi (m : ℕ) : (a (m + 12) : ℤ) = a (m + 11) + 10000 * a (m + 8) - 10000 * a (m + 7) := by
  rw [a_eq, a_eq, a_eq, a_eq]
  obtain ⟨j, hj⟩ : ∃ j, m = 4 * j ∨ m = 4 * j + 1 ∨ m = 4 * j + 2 ∨ m = 4 * j + 3 :=
    ⟨m / 4, by omega⟩
  rcases hj with rfl | rfl | rfl | rfl
  · have h12 : 9 * dN (4 * j + 12) + 9 * 10 ^ 1 + 9 * 10 ^ (4 * (j + 1) + 7) + 1 = 10 ^ (4 * (j + 1) + 8 + 1) := (q_v (j + 1)).2.1
    rw [show (10 : ℕ) ^ (4 * (j + 1) + 7) = 100000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 8 + 1) = 10000000000000 * 10 ^ (4 * j) by ring] at h12
    have h11 : 9 * dN (4 * j + 11) + 9 * 10 ^ 1 + 9 * 10 ^ (4 * (j + 1) + 5) + 9 * 10 ^ (4 * (j + 1) + 4) + 1 = 10 ^ (4 * (j + 1) + 7 + 1) := (q_v (j + 1)).1
    rw [show (10 : ℕ) ^ (4 * (j + 1) + 5) = 1000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 4) = 100000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 7 + 1) = 1000000000000 * 10 ^ (4 * j) by ring] at h11
    have h8 : 9 * dN (4 * j + 8) + 9 * 10 ^ 1 + 9 * 10 ^ (4 * j + 7) + 1 = 10 ^ (4 * j + 8 + 1) := (q_v j).2.1
    rw [show (10 : ℕ) ^ (4 * j + 7) = 10000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 8 + 1) = 1000000000 * 10 ^ (4 * j) by ring] at h8
    have h7 : 9 * dN (4 * j + 7) + 9 * 10 ^ 1 + 9 * 10 ^ (4 * j + 5) + 9 * 10 ^ (4 * j + 4) + 1 = 10 ^ (4 * j + 7 + 1) := (q_v j).1
    rw [show (10 : ℕ) ^ (4 * j + 5) = 100000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 4) = 10000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 7 + 1) = 100000000 * 10 ^ (4 * j) by ring] at h7
    generalize (10 : ℕ) ^ (4 * j) = P at h12 h11 h8 h7
    generalize dN (4 * j + 12) = d12 at h12 ⊢
    generalize dN (4 * j + 11) = d11 at h11 ⊢
    generalize dN (4 * j + 8) = d8 at h8 ⊢
    generalize dN (4 * j + 7) = d7 at h7 ⊢
    linarith
  · have h12 : 9 * dN (4 * j + 1 + 12) + 9 * 10 ^ 1 + 9 * 10 ^ (4 * (j + 1) + 7) + 1 = 10 ^ (4 * (j + 1) + 9 + 1) := (q_v (j + 1)).2.2.1
    rw [show (10 : ℕ) ^ (4 * (j + 1) + 7) = 100000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 9 + 1) = 100000000000000 * 10 ^ (4 * j) by ring] at h12
    have h11 : 9 * dN (4 * j + 1 + 11) + 9 * 10 ^ 1 + 9 * 10 ^ (4 * (j + 1) + 7) + 1 = 10 ^ (4 * (j + 1) + 8 + 1) := (q_v (j + 1)).2.1
    rw [show (10 : ℕ) ^ (4 * (j + 1) + 7) = 100000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 8 + 1) = 10000000000000 * 10 ^ (4 * j) by ring] at h11
    have h8 : 9 * dN (4 * j + 1 + 8) + 9 * 10 ^ 1 + 9 * 10 ^ (4 * j + 7) + 1 = 10 ^ (4 * j + 9 + 1) := (q_v j).2.2.1
    rw [show (10 : ℕ) ^ (4 * j + 7) = 10000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 9 + 1) = 10000000000 * 10 ^ (4 * j) by ring] at h8
    have h7 : 9 * dN (4 * j + 1 + 7) + 9 * 10 ^ 1 + 9 * 10 ^ (4 * j + 7) + 1 = 10 ^ (4 * j + 8 + 1) := (q_v j).2.1
    rw [show (10 : ℕ) ^ (4 * j + 7) = 10000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 8 + 1) = 1000000000 * 10 ^ (4 * j) by ring] at h7
    generalize (10 : ℕ) ^ (4 * j) = P at h12 h11 h8 h7
    generalize dN (4 * j + 1 + 12) = d12 at h12 ⊢
    generalize dN (4 * j + 1 + 11) = d11 at h11 ⊢
    generalize dN (4 * j + 1 + 8) = d8 at h8 ⊢
    generalize dN (4 * j + 1 + 7) = d7 at h7 ⊢
    linarith
  · have h12 : 9 * dN (4 * j + 2 + 12) + 9 * 10 ^ 1 + 9 * 10 ^ (4 * (j + 1) + 9) + 1 = 10 ^ (4 * (j + 1) + 10 + 1) := (q_v (j + 1)).2.2.2
    rw [show (10 : ℕ) ^ (4 * (j + 1) + 9) = 10000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 10 + 1) = 1000000000000000 * 10 ^ (4 * j) by ring] at h12
    have h11 : 9 * dN (4 * j + 2 + 11) + 9 * 10 ^ 1 + 9 * 10 ^ (4 * (j + 1) + 7) + 1 = 10 ^ (4 * (j + 1) + 9 + 1) := (q_v (j + 1)).2.2.1
    rw [show (10 : ℕ) ^ (4 * (j + 1) + 7) = 100000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 9 + 1) = 100000000000000 * 10 ^ (4 * j) by ring] at h11
    have h8 : 9 * dN (4 * j + 2 + 8) + 9 * 10 ^ 1 + 9 * 10 ^ (4 * j + 9) + 1 = 10 ^ (4 * j + 10 + 1) := (q_v j).2.2.2
    rw [show (10 : ℕ) ^ (4 * j + 9) = 1000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 10 + 1) = 100000000000 * 10 ^ (4 * j) by ring] at h8
    have h7 : 9 * dN (4 * j + 2 + 7) + 9 * 10 ^ 1 + 9 * 10 ^ (4 * j + 7) + 1 = 10 ^ (4 * j + 9 + 1) := (q_v j).2.2.1
    rw [show (10 : ℕ) ^ (4 * j + 7) = 10000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 9 + 1) = 10000000000 * 10 ^ (4 * j) by ring] at h7
    generalize (10 : ℕ) ^ (4 * j) = P at h12 h11 h8 h7
    generalize dN (4 * j + 2 + 12) = d12 at h12 ⊢
    generalize dN (4 * j + 2 + 11) = d11 at h11 ⊢
    generalize dN (4 * j + 2 + 8) = d8 at h8 ⊢
    generalize dN (4 * j + 2 + 7) = d7 at h7 ⊢
    linarith
  · have h12 : 9 * dN (4 * j + 3 + 12) + 9 * 10 ^ 1 + 9 * 10 ^ (4 * (j + 2) + 5) + 9 * 10 ^ (4 * (j + 2) + 4) + 1 = 10 ^ (4 * (j + 2) + 7 + 1) := (q_v (j + 2)).1
    rw [show (10 : ℕ) ^ (4 * (j + 2) + 5) = 10000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 2) + 4) = 1000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 2) + 7 + 1) = 10000000000000000 * 10 ^ (4 * j) by ring] at h12
    have h11 : 9 * dN (4 * j + 3 + 11) + 9 * 10 ^ 1 + 9 * 10 ^ (4 * (j + 1) + 9) + 1 = 10 ^ (4 * (j + 1) + 10 + 1) := (q_v (j + 1)).2.2.2
    rw [show (10 : ℕ) ^ (4 * (j + 1) + 9) = 10000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 10 + 1) = 1000000000000000 * 10 ^ (4 * j) by ring] at h11
    have h8 : 9 * dN (4 * j + 3 + 8) + 9 * 10 ^ 1 + 9 * 10 ^ (4 * (j + 1) + 5) + 9 * 10 ^ (4 * (j + 1) + 4) + 1 = 10 ^ (4 * (j + 1) + 7 + 1) := (q_v (j + 1)).1
    rw [show (10 : ℕ) ^ (4 * (j + 1) + 5) = 1000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 4) = 100000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 7 + 1) = 1000000000000 * 10 ^ (4 * j) by ring] at h8
    have h7 : 9 * dN (4 * j + 3 + 7) + 9 * 10 ^ 1 + 9 * 10 ^ (4 * j + 9) + 1 = 10 ^ (4 * j + 10 + 1) := (q_v j).2.2.2
    rw [show (10 : ℕ) ^ (4 * j + 9) = 1000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 10 + 1) = 100000000000 * 10 ^ (4 * j) by ring] at h7
    generalize (10 : ℕ) ^ (4 * j) = P at h12 h11 h8 h7
    generalize dN (4 * j + 3 + 12) = d12 at h12 ⊢
    generalize dN (4 * j + 3 + 11) = d11 at h11 ⊢
    generalize dN (4 * j + 3 + 8) = d8 at h8 ⊢
    generalize dN (4 * j + 3 + 7) = d7 at h7 ⊢
    linarith

/-- The recurrence, from index 9 on; the first 3 instances are checked on the values. -/
lemma q_rec (m : ℕ) : (a (m + 9) : ℤ) = a (m + 8) + 10000 * a (m + 5) - 10000 * a (m + 4) := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | rfl | h
  · show (a 9 : ℤ) = a 8 + 10000 * a 5 - 10000 * a 4
    rw [a9, a8, a5, a4]
    norm_num
  · show (a 10 : ℤ) = a 9 + 10000 * a 6 - 10000 * a 5
    rw [a10, a9, a6, a5]
    norm_num
  · show (a 11 : ℤ) = a 10 + 10000 * a 7 - 10000 * a 6
    rw [a11, a10, a7, a6]
    norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    have hk := q_rec_hi k
    have e1 : k + 3 + 9 = k + 12 := by omega
    have e2 : k + 3 + 8 = k + 11 := by omega
    have e3 : k + 3 + 5 = k + 8 := by omega
    have e4 : k + 3 + 4 = k + 7 := by omega
    rw [e1, e2, e3, e4]
    exact hk

lemma q_el (S : PowerSeries ℤ) : S * ((1 - X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2) : PowerSeries ℤ) =
    C (1 : ℤ) * (S * X ^ 0) + C (-1 : ℤ) * (S * X ^ 1) + C (-10000 : ℤ) * (S * X ^ 4) + C (10000 : ℤ) * (S * X ^ 5) := by
  simp only [map_neg, map_one, map_ofNat]
  ring

lemma q_er : (1 + 10 * X + 90 * X ^ 2 + 1000 * X ^ 3 - 1000 * X ^ 4 + 1000 * X ^ 6 - 10000 * X ^ 7 + 110000 * X ^ 8 : PowerSeries ℤ) =
    C (1 : ℤ) * X ^ 0 + C (10 : ℤ) * X ^ 1 + C (90 : ℤ) * X ^ 2 + C (1000 : ℤ) * X ^ 3 + C (-1000 : ℤ) * X ^ 4 + C (1000 : ℤ) * X ^ 6 + C (-10000 : ℤ) * X ^ 7 + C (110000 : ℤ) * X ^ 8 := by
  simp only [map_neg, map_one, map_ofNat]
  ring

lemma q_gf_lo0 (g : ℕ → ℤ) (a0 : g 0 = 1) (a1 : g 1 = 11) (a2 : g 2 = 101) (a3 : g 3 = 1101) (a4 : g 4 = 10101)
    (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 5) :
    coeff n (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 1) + C (-10000 : ℤ) * (PowerSeries.mk g * X ^ 4) + C (10000 : ℤ) * (PowerSeries.mk g * X ^ 5)) =
    coeff n (C (1 : ℤ) * X ^ 0 + C (10 : ℤ) * X ^ 1 + C (90 : ℤ) * X ^ 2 + C (1000 : ℤ) * X ^ 3 + C (-1000 : ℤ) * X ^ 4 + C (1000 : ℤ) * X ^ 6 + C (-10000 : ℤ) * X ^ 7 + C (110000 : ℤ) * X ^ 8 : PowerSeries ℤ) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  interval_cases n <;> norm_num [a0, a1, a2, a3, a4]

lemma q_gf_lo1 (g : ℕ → ℤ) (a0 : g 0 = 1) (a1 : g 1 = 11) (a2 : g 2 = 101) (a3 : g 3 = 1101) (a4 : g 4 = 10101) (a5 : g 5 = 110101) (a6 : g 6 = 1011101) (a7 : g 7 = 11001101) (a8 : g 8 = 101111101)
    (n : ℕ) (h1 : 5 ≤ n) (h2 : n < 9) :
    coeff n (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 1) + C (-10000 : ℤ) * (PowerSeries.mk g * X ^ 4) + C (10000 : ℤ) * (PowerSeries.mk g * X ^ 5)) =
    coeff n (C (1 : ℤ) * X ^ 0 + C (10 : ℤ) * X ^ 1 + C (90 : ℤ) * X ^ 2 + C (1000 : ℤ) * X ^ 3 + C (-1000 : ℤ) * X ^ 4 + C (1000 : ℤ) * X ^ 6 + C (-10000 : ℤ) * X ^ 7 + C (110000 : ℤ) * X ^ 8 : PowerSeries ℤ) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8]

lemma q_gf_hi (g : ℕ → ℤ)
    (hrec : ∀ m : ℕ, g (m + 9) = g (m + 8) + 10000 * g (m + 5) - 10000 * g (m + 4)) (m : ℕ) :
    coeff (m + 9) (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 1) + C (-10000 : ℤ) * (PowerSeries.mk g * X ^ 4) + C (10000 : ℤ) * (PowerSeries.mk g * X ^ 5)) =
    coeff (m + 9) (C (1 : ℤ) * X ^ 0 + C (10 : ℤ) * X ^ 1 + C (90 : ℤ) * X ^ 2 + C (1000 : ℤ) * X ^ 3 + C (-1000 : ℤ) * X ^ 4 + C (1000 : ℤ) * X ^ 6 + C (-10000 : ℤ) * X ^ 7 + C (110000 : ℤ) * X ^ 8 : PowerSeries ℤ) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  have e1 : m + 9 - 1 = m + 8 := by omega
  have e2 : m + 9 - 2 = m + 7 := by omega
  have e3 : m + 9 - 3 = m + 6 := by omega
  have e4 : m + 9 - 4 = m + 5 := by omega
  have e5 : m + 9 - 5 = m + 4 := by omega
  have e6 : m + 9 - 6 = m + 3 := by omega
  have e7 : m + 9 - 7 = m + 2 := by omega
  have e8 : m + 9 - 8 = m + 1 := by omega
  simp only [e1, e2, e3, e4, e5, e6, e7, e8]
  have hr := hrec m
  norm_num [coeff_C]
  linarith

/-- The generating function of any integer sequence with these first values and this recurrence. -/
lemma q_gf (g : ℕ → ℤ) (a0 : g 0 = 1) (a1 : g 1 = 11) (a2 : g 2 = 101) (a3 : g 3 = 1101) (a4 : g 4 = 10101) (a5 : g 5 = 110101) (a6 : g 6 = 1011101) (a7 : g 7 = 11001101) (a8 : g 8 = 101111101)
    (hrec : ∀ m : ℕ, g (m + 9) = g (m + 8) + 10000 * g (m + 5) - 10000 * g (m + 4)) :
    PowerSeries.mk g * ((1 - X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2)) =
      (1 + 10 * X + 90 * X ^ 2 + 1000 * X ^ 3 - 1000 * X ^ 4 + 1000 * X ^ 6 - 10000 * X ^ 7 + 110000 * X ^ 8 : PowerSeries ℤ) := by
  rw [q_el, q_er]
  ext n
  rcases (by omega : (0 ≤ n ∧ n < 5) ∨ (5 ≤ n ∧ n < 9) ∨ 9 ≤ n) with h | h | h
  · exact q_gf_lo0 g a0 a1 a2 a3 a4 n h.1 h.2
  · exact q_gf_lo1 g a0 a1 a2 a3 a4 a5 a6 a7 a8 n h.1 h.2
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    exact q_gf_hi g hrec m

lemma q_z0 : ((a 0 : ℕ) : ℤ) = 1 := (congrArg (Nat.cast : ℕ → ℤ) a0).trans (by norm_num)
lemma q_z1 : ((a 1 : ℕ) : ℤ) = 11 := (congrArg (Nat.cast : ℕ → ℤ) a1).trans (by norm_num)
lemma q_z2 : ((a 2 : ℕ) : ℤ) = 101 := (congrArg (Nat.cast : ℕ → ℤ) a2).trans (by norm_num)
lemma q_z3 : ((a 3 : ℕ) : ℤ) = 1101 := (congrArg (Nat.cast : ℕ → ℤ) a3).trans (by norm_num)
lemma q_z4 : ((a 4 : ℕ) : ℤ) = 10101 := (congrArg (Nat.cast : ℕ → ℤ) a4).trans (by norm_num)
lemma q_z5 : ((a 5 : ℕ) : ℤ) = 110101 := (congrArg (Nat.cast : ℕ → ℤ) a5).trans (by norm_num)
lemma q_z6 : ((a 6 : ℕ) : ℤ) = 1011101 := (congrArg (Nat.cast : ℕ → ℤ) a6).trans (by norm_num)
lemma q_z7 : ((a 7 : ℕ) : ℤ) = 11001101 := (congrArg (Nat.cast : ℕ → ℤ) a7).trans (by norm_num)
lemma q_z8 : ((a 8 : ℕ) : ℤ) = 101111101 := (congrArg (Nat.cast : ℕ → ℤ) a8).trans (by norm_num)

end A283712Corrected

open OMA.S_oeis_a283712 A283712Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a283712.main := by
  refine ⟨?_, ?_⟩
  · exact q_gf (fun n => (a n : ℤ)) q_z0 q_z1 q_z2 q_z3 q_z4 q_z5 q_z6 q_z7 q_z8 q_rec
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have e1 : m + 9 - 1 = m + 8 := by omega
    have e4 : m + 9 - 4 = m + 5 := by omega
    have e5 : m + 9 - 5 = m + 4 := by omega
    rw [e1, e4, e5]
    exact q_rec m

