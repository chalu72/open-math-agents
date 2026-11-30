import OMAStatements.S_oeis_a278664

import Mathlib

/-!
# OEIS A278664 (2D Rule 62, x-axis to the left, base 10): g.f. and recurrence for n > 10

The whole plane is not described. A strip invariant of period 4 in `t` (tip tables in the rows
`y = 0, 1, 2`, five cells at the origin and the checkerboard on rows 0 and 1 in between) is shown to
reproduce itself; it starts at `t = 9` after an explicit chain of cells for the times 4 to 9. The
digit string is an alternating part plus a fixed tip part.
-/

namespace A278664Corrected
open OMA.S_oeis_a278664 PowerSeries

/-- The local rule: bit `c + 2 s` of 62, where `s` is the number of ON neighbours. -/
def nx (c l r d u : Bool) : Bool :=
  Nat.testBit 62 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma q_succ (n : ℕ) (x y : ℤ) : state (n + 1) x y =
    nx (state n x y) (state n (x - 1) y) (state n (x + 1) y) (state n x (y - 1))
      (state n x (y + 1)) := by
  show Nat.testBit 62 _ = Nat.testBit 62 _
  congr 1
  omega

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

/-- One step at a cell of the row `y = 3`. -/
lemma q_loc3 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 3 = c)
    (hl : state t (x - 1) 3 = l) (hr : state t (x + 1) 3 = r) (hd : state t x 2 = d)
    (hu : state t x 4 = u) : state (t + 1) x 3 = nx c l r d u := by
  rw [q_succ, show (3 : ℤ) - 1 = 2 by norm_num, show (3 : ℤ) + 1 = 4 by norm_num, hc, hl, hr,
    hd, hu]

/-- The tip at times `t ≡ 0 (mod 4)`, `t ≥ 8`; `k:v` stands for the cell `(t - k, y)`. row 0: 7:OFF, 6:ON, 5:OFF, 4:OFF, 3:OFF, 2:OFF, 1:ON, 0:ON; row 1: 7:ON, 6:OFF, 5:ON, 4:OFF, 3:ON, 2:ON, 1:ON; row 2: 5:OFF, 4:ON, 2:ON. -/
def Tip0 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true)

/-- The tip at times `t ≡ 1 (mod 4)`, `t ≥ 8`; `k:v` stands for the cell `(t - k, y)`. row 0: 7:ON, 6:OFF, 5:OFF, 4:ON, 3:OFF, 2:OFF, 1:ON, 0:ON; row 1: 7:OFF, 6:ON, 5:OFF, 4:ON, 3:OFF, 2:ON, 1:ON; row 2: 5:ON, 4:OFF, 3:ON. -/
def Tip1 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true)

/-- The tip at times `t ≡ 2 (mod 4)`, `t ≥ 8`; `k:v` stands for the cell `(t - k, y)`. row 0: 7:OFF, 6:ON, 5:ON, 4:ON, 3:OFF, 2:OFF, 1:ON, 0:ON; row 1: 7:ON, 6:OFF, 5:ON, 4:OFF, 3:ON, 2:ON, 1:ON; row 2: 5:OFF, 4:ON, 2:ON. -/
def Tip2 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true)

/-- The tip at times `t ≡ 3 (mod 4)`, `t ≥ 8`; `k:v` stands for the cell `(t - k, y)`. row 0: 7:ON, 6:OFF, 5:ON, 4:OFF, 3:OFF, 2:OFF, 1:ON, 0:ON; row 1: 7:OFF, 6:ON, 5:OFF, 4:ON, 3:OFF, 2:ON, 1:ON; row 2: 5:ON, 4:OFF, 3:ON. -/
def Tip3 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true)

/-- The five cells at the origin. -/
def Org (t : ℕ) : Prop :=
  state t 0 0 = false ∧ state t 1 0 = false ∧ state t 2 0 = true ∧ state t 1 1 = true ∧
    state t 2 1 = false

/-- Between the origin and the tip the rows 0 and 1 form a checkerboard. -/
def Inner (t : ℕ) : Prop := ∀ x : ℤ, 3 ≤ x → x + 8 ≤ (t : ℤ) →
  state t x 0 = decide (x % 2 = 0) ∧ state t x 1 = decide (x % 2 = 1)

/-- The tip at `t ≡ 0` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip0 (t : ℕ) (H : Tip0 t) : Tip1 (t + 1) := by
  unfold Tip0 at H
  unfold Tip1
  obtain ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_5, h2_4, h2_2⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_6 _ (by omega)) (h0_7 _ (by omega)) (h0_5 _ (by omega)) (h1_6 _ (by omega))]
    decide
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_6 _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_5 _ (by omega)) (h1_6 _ (by omega)) (h1_4 _ (by omega)) (h0_5 _ (by omega)) (h2_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_4 _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_3 _ (by omega)) (h1_4 _ (by omega)) (h1_2 _ (by omega)) (h0_3 _ (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t _ _ (by omega)) (h1_1 _ (by omega)) (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_4 _ (by omega)) (h2_5 _ (by omega)) rfl (h1_4 _ (by omega)) rfl]
    generalize state t (x + 1) 2 = u0
    generalize state t x 3 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ rfl (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) rfl]
    generalize state t x 2 = u0
    generalize state t x 3 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) rfl (q_far t _ _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega))]
    generalize state t (x - 1) 2 = u0
    cases u0 <;> decide

/-- The tip at `t ≡ 1` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip1 (t : ℕ) (H : Tip1 t) : Tip2 (t + 1) := by
  unfold Tip1 at H
  unfold Tip2
  obtain ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_5, h2_4, h2_3⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_6 _ (by omega)) (h0_7 _ (by omega)) (h0_5 _ (by omega)) (h1_6 _ (by omega))]
    decide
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_6 _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_5 _ (by omega)) (h1_6 _ (by omega)) (h1_4 _ (by omega)) (h0_5 _ (by omega)) (h2_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_4 _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_3 _ (by omega)) (h1_4 _ (by omega)) (h1_2 _ (by omega)) (h0_3 _ (by omega)) (h2_3 _ (by omega))]
    decide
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
    rw [q_loc2 t x _ _ _ _ _ (h2_4 _ (by omega)) (h2_5 _ (by omega)) (h2_3 _ (by omega)) (h1_4 _ (by omega)) rfl]
    generalize state t x 3 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_3 _ (by omega)) (h2_4 _ (by omega)) rfl (h1_3 _ (by omega)) rfl]
    generalize state t (x + 1) 2 = u0
    generalize state t x 3 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t _ _ (by omega)) rfl (q_far t _ _ (by omega)) (h1_1 _ (by omega)) (q_far t _ _ (by omega))]
    generalize state t (x - 1) 2 = u0
    cases u0 <;> decide

/-- The tip at `t ≡ 2` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip2 (t : ℕ) (H : Tip2 t) : Tip3 (t + 1) := by
  unfold Tip2 at H
  unfold Tip3
  obtain ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_5, h2_4, h2_2⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_6 _ (by omega)) (h0_7 _ (by omega)) (h0_5 _ (by omega)) (h1_6 _ (by omega))]
    decide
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_6 _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_5 _ (by omega)) (h1_6 _ (by omega)) (h1_4 _ (by omega)) (h0_5 _ (by omega)) (h2_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_4 _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_3 _ (by omega)) (h1_4 _ (by omega)) (h1_2 _ (by omega)) (h0_3 _ (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t _ _ (by omega)) (h1_1 _ (by omega)) (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_4 _ (by omega)) (h2_5 _ (by omega)) rfl (h1_4 _ (by omega)) rfl]
    generalize state t (x + 1) 2 = u0
    generalize state t x 3 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ rfl (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) rfl]
    generalize state t x 2 = u0
    generalize state t x 3 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) rfl (q_far t _ _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega))]
    generalize state t (x - 1) 2 = u0
    cases u0 <;> decide

/-- The tip at `t ≡ 3` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip3 (t : ℕ) (H : Tip3 t) : Tip0 (t + 1) := by
  unfold Tip3 at H
  unfold Tip0
  obtain ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_5, h2_4, h2_3⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_6 _ (by omega)) (h0_7 _ (by omega)) (h0_5 _ (by omega)) (h1_6 _ (by omega))]
    decide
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_6 _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_5 _ (by omega)) (h1_6 _ (by omega)) (h1_4 _ (by omega)) (h0_5 _ (by omega)) (h2_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_4 _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_3 _ (by omega)) (h1_4 _ (by omega)) (h1_2 _ (by omega)) (h0_3 _ (by omega)) (h2_3 _ (by omega))]
    decide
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
    rw [q_loc2 t x _ _ _ _ _ (h2_4 _ (by omega)) (h2_5 _ (by omega)) (h2_3 _ (by omega)) (h1_4 _ (by omega)) rfl]
    generalize state t x 3 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_3 _ (by omega)) (h2_4 _ (by omega)) rfl (h1_3 _ (by omega)) rfl]
    generalize state t (x + 1) 2 = u0
    generalize state t x 3 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t _ _ (by omega)) rfl (q_far t _ _ (by omega)) (h1_1 _ (by omega)) (q_far t _ _ (by omega))]
    generalize state t (x - 1) 2 = u0
    cases u0 <;> decide

/-- The five cells at the origin are preserved as long as `(3, 0)` is OFF and `(3, 1)` is ON. -/
lemma q_org (t : ℕ) (H : Org t) (h30 : state t 3 0 = false) (h31 : state t 3 1 = true) :
    Org (t + 1) := by
  unfold Org at H
  unfold Org
  obtain ⟨h00, h10, h20, h11, h21⟩ := H
  have h01 : state t 0 1 = false := by
    rw [q_symT t 1 0]
    exact h10
  have h12 : state t 1 2 = false := by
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
  · have a1 : state t (1 - 1) 0 = false := by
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
    have a2 : state t (2 + 1) 0 = false := by
      rw [show (2 : ℤ) + 1 = 3 by norm_num]
      exact h30
    rw [q_loc0 t 2 _ _ _ _ h20 a1 a2 h21]
    decide
  · have a1 : state t (1 - 1) 1 = false := by
      rw [show (1 : ℤ) - 1 = 0 by norm_num]
      exact h01
    have a2 : state t (1 + 1) 1 = false := by
      rw [show (1 : ℤ) + 1 = 2 by norm_num]
      exact h21
    rw [q_loc1 t 1 _ _ _ _ _ h11 a1 a2 h10 h12]
    decide
  · have a1 : state t (2 - 1) 1 = true := by
      rw [show (2 : ℤ) - 1 = 1 by norm_num]
      exact h11
    have a2 : state t (2 + 1) 1 = true := by
      rw [show (2 : ℤ) + 1 = 3 by norm_num]
      exact h31
    rw [q_loc1 t 2 _ _ _ _ _ h21 a1 a2 h20 rfl]
    generalize state t 2 2 = u
    cases u <;> decide

/-- The checkerboard is preserved: every cell is determined by its neighbours in the rows 0 and 1. -/
lemma q_inner (t : ℕ) (A : ∀ z : ℤ, 2 ≤ z → z + 6 ≤ (t : ℤ) →
      state t z 0 = decide (z % 2 = 0) ∧ state t z 1 = decide (z % 2 = 1)) :
    Inner (t + 1) := by
  intro x h3 h8
  obtain ⟨c0, c1⟩ := A x (by omega) (by omega)
  obtain ⟨l0, l1⟩ := A (x - 1) (by omega) (by omega)
  obtain ⟨r0, r1⟩ := A (x + 1) (by omega) (by omega)
  rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h | h
  · have e1 : decide (x % 2 = 0) = true := decide_eq_true h
    have e2 : decide (x % 2 = 1) = false := decide_eq_false (by omega)
    have e3 : decide ((x - 1) % 2 = 0) = false := decide_eq_false (by omega)
    have e4 : decide ((x - 1) % 2 = 1) = true := decide_eq_true (by omega)
    have e5 : decide ((x + 1) % 2 = 0) = false := decide_eq_false (by omega)
    have e6 : decide ((x + 1) % 2 = 1) = true := decide_eq_true (by omega)
    rw [e1] at c0
    rw [e2] at c1
    rw [e3] at l0
    rw [e4] at l1
    rw [e5] at r0
    rw [e6] at r1
    rw [e1, e2]
    constructor
    · rw [q_loc0 t x _ _ _ _ c0 l0 r0 c1]
      decide
    · rw [q_loc1 t x _ _ _ _ _ c1 l1 r1 c0 rfl]
      generalize state t x 2 = u
      cases u <;> decide
  · have e1 : decide (x % 2 = 0) = false := decide_eq_false (by omega)
    have e2 : decide (x % 2 = 1) = true := decide_eq_true h
    have e3 : decide ((x - 1) % 2 = 0) = true := decide_eq_true (by omega)
    have e4 : decide ((x - 1) % 2 = 1) = false := decide_eq_false (by omega)
    have e5 : decide ((x + 1) % 2 = 0) = true := decide_eq_true (by omega)
    have e6 : decide ((x + 1) % 2 = 1) = false := decide_eq_false (by omega)
    rw [e1] at c0
    rw [e2] at c1
    rw [e3] at l0
    rw [e4] at l1
    rw [e5] at r0
    rw [e6] at r1
    rw [e1, e2]
    constructor
    · rw [q_loc0 t x _ _ _ _ c0 l0 r0 c1]
      decide
    · rw [q_loc1 t x _ _ _ _ _ c1 l1 r1 c0 rfl]
      generalize state t x 2 = u
      cases u <;> decide

/-- The checkerboard between the origin and the tip, including the tip cells 7 and 6. -/
lemma q_A0 (t : ℕ) (hp : t % 2 = 0) (h07 : ∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false)
    (h06 : ∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true)
    (h17 : ∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true)
    (h16 : ∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false)
    (h20 : state t 2 0 = true) (h21 : state t 2 1 = false) (hI : Inner t) :
    ∀ z : ℤ, 2 ≤ z → z + 6 ≤ (t : ℤ) →
      state t z 0 = decide (z % 2 = 0) ∧ state t z 1 = decide (z % 2 = 1) := by
  intro z h2 h6
  rcases (by omega : z = 2 ∨ (3 ≤ z ∧ z + 8 ≤ (t : ℤ)) ∨ z = (t : ℤ) - 7 ∨ z = (t : ℤ) - 6) with
    h | h | h | h
  · subst h
    exact ⟨h20.trans (by decide), h21.trans (by decide)⟩
  · exact hI z h.1 h.2
  · exact ⟨(h07 z h).trans (decide_eq_false (by omega)).symm,
      (h17 z h).trans (decide_eq_true (by omega)).symm⟩
  · exact ⟨(h06 z h).trans (decide_eq_true (by omega)).symm,
      (h16 z h).trans (decide_eq_false (by omega)).symm⟩

lemma q_full0 (t : ℕ) (ht : 9 ≤ t) (hp : t % 2 = 0) (H : Tip0 t ∧ Org t ∧ Inner t) :
    Tip1 (t + 1) ∧ Org (t + 1) ∧ Inner (t + 1) := by
  obtain ⟨H, hO, hI⟩ := H
  have hT := q_tip0 t H
  have hO2 := hO
  unfold Tip0 at H
  unfold Org at hO2
  obtain ⟨h0_7, h0_6, -, -, -, -, -, -, h1_7, h1_6, -, -, -, -, -, -, -, -⟩ := H
  obtain ⟨-, -, h20, -, h21⟩ := hO2
  have A := q_A0 t hp h0_7 h0_6 h1_7 h1_6 h20 h21 hI
  have h30 : state t 3 0 = false := (A 3 (by norm_num) (by omega)).1.trans (by decide)
  have h31 : state t 3 1 = true := (A 3 (by norm_num) (by omega)).2.trans (by decide)
  exact ⟨hT, q_org t hO h30 h31, q_inner t A⟩

/-- The checkerboard between the origin and the tip, including the tip cells 7 and 6. -/
lemma q_A1 (t : ℕ) (hp : t % 2 = 1) (h07 : ∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true)
    (h06 : ∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false)
    (h17 : ∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false)
    (h16 : ∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true)
    (h20 : state t 2 0 = true) (h21 : state t 2 1 = false) (hI : Inner t) :
    ∀ z : ℤ, 2 ≤ z → z + 6 ≤ (t : ℤ) →
      state t z 0 = decide (z % 2 = 0) ∧ state t z 1 = decide (z % 2 = 1) := by
  intro z h2 h6
  rcases (by omega : z = 2 ∨ (3 ≤ z ∧ z + 8 ≤ (t : ℤ)) ∨ z = (t : ℤ) - 7 ∨ z = (t : ℤ) - 6) with
    h | h | h | h
  · subst h
    exact ⟨h20.trans (by decide), h21.trans (by decide)⟩
  · exact hI z h.1 h.2
  · exact ⟨(h07 z h).trans (decide_eq_true (by omega)).symm,
      (h17 z h).trans (decide_eq_false (by omega)).symm⟩
  · exact ⟨(h06 z h).trans (decide_eq_false (by omega)).symm,
      (h16 z h).trans (decide_eq_true (by omega)).symm⟩

lemma q_full1 (t : ℕ) (ht : 9 ≤ t) (hp : t % 2 = 1) (H : Tip1 t ∧ Org t ∧ Inner t) :
    Tip2 (t + 1) ∧ Org (t + 1) ∧ Inner (t + 1) := by
  obtain ⟨H, hO, hI⟩ := H
  have hT := q_tip1 t H
  have hO2 := hO
  unfold Tip1 at H
  unfold Org at hO2
  obtain ⟨h0_7, h0_6, -, -, -, -, -, -, h1_7, h1_6, -, -, -, -, -, -, -, -⟩ := H
  obtain ⟨-, -, h20, -, h21⟩ := hO2
  have A := q_A1 t hp h0_7 h0_6 h1_7 h1_6 h20 h21 hI
  have h30 : state t 3 0 = false := (A 3 (by norm_num) (by omega)).1.trans (by decide)
  have h31 : state t 3 1 = true := (A 3 (by norm_num) (by omega)).2.trans (by decide)
  exact ⟨hT, q_org t hO h30 h31, q_inner t A⟩

/-- The checkerboard between the origin and the tip, including the tip cells 7 and 6. -/
lemma q_A2 (t : ℕ) (hp : t % 2 = 0) (h07 : ∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false)
    (h06 : ∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true)
    (h17 : ∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true)
    (h16 : ∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false)
    (h20 : state t 2 0 = true) (h21 : state t 2 1 = false) (hI : Inner t) :
    ∀ z : ℤ, 2 ≤ z → z + 6 ≤ (t : ℤ) →
      state t z 0 = decide (z % 2 = 0) ∧ state t z 1 = decide (z % 2 = 1) := by
  intro z h2 h6
  rcases (by omega : z = 2 ∨ (3 ≤ z ∧ z + 8 ≤ (t : ℤ)) ∨ z = (t : ℤ) - 7 ∨ z = (t : ℤ) - 6) with
    h | h | h | h
  · subst h
    exact ⟨h20.trans (by decide), h21.trans (by decide)⟩
  · exact hI z h.1 h.2
  · exact ⟨(h07 z h).trans (decide_eq_false (by omega)).symm,
      (h17 z h).trans (decide_eq_true (by omega)).symm⟩
  · exact ⟨(h06 z h).trans (decide_eq_true (by omega)).symm,
      (h16 z h).trans (decide_eq_false (by omega)).symm⟩

lemma q_full2 (t : ℕ) (ht : 9 ≤ t) (hp : t % 2 = 0) (H : Tip2 t ∧ Org t ∧ Inner t) :
    Tip3 (t + 1) ∧ Org (t + 1) ∧ Inner (t + 1) := by
  obtain ⟨H, hO, hI⟩ := H
  have hT := q_tip2 t H
  have hO2 := hO
  unfold Tip2 at H
  unfold Org at hO2
  obtain ⟨h0_7, h0_6, -, -, -, -, -, -, h1_7, h1_6, -, -, -, -, -, -, -, -⟩ := H
  obtain ⟨-, -, h20, -, h21⟩ := hO2
  have A := q_A2 t hp h0_7 h0_6 h1_7 h1_6 h20 h21 hI
  have h30 : state t 3 0 = false := (A 3 (by norm_num) (by omega)).1.trans (by decide)
  have h31 : state t 3 1 = true := (A 3 (by norm_num) (by omega)).2.trans (by decide)
  exact ⟨hT, q_org t hO h30 h31, q_inner t A⟩

/-- The checkerboard between the origin and the tip, including the tip cells 7 and 6. -/
lemma q_A3 (t : ℕ) (hp : t % 2 = 1) (h07 : ∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true)
    (h06 : ∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false)
    (h17 : ∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false)
    (h16 : ∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true)
    (h20 : state t 2 0 = true) (h21 : state t 2 1 = false) (hI : Inner t) :
    ∀ z : ℤ, 2 ≤ z → z + 6 ≤ (t : ℤ) →
      state t z 0 = decide (z % 2 = 0) ∧ state t z 1 = decide (z % 2 = 1) := by
  intro z h2 h6
  rcases (by omega : z = 2 ∨ (3 ≤ z ∧ z + 8 ≤ (t : ℤ)) ∨ z = (t : ℤ) - 7 ∨ z = (t : ℤ) - 6) with
    h | h | h | h
  · subst h
    exact ⟨h20.trans (by decide), h21.trans (by decide)⟩
  · exact hI z h.1 h.2
  · exact ⟨(h07 z h).trans (decide_eq_true (by omega)).symm,
      (h17 z h).trans (decide_eq_false (by omega)).symm⟩
  · exact ⟨(h06 z h).trans (decide_eq_false (by omega)).symm,
      (h16 z h).trans (decide_eq_true (by omega)).symm⟩

lemma q_full3 (t : ℕ) (ht : 9 ≤ t) (hp : t % 2 = 1) (H : Tip3 t ∧ Org t ∧ Inner t) :
    Tip0 (t + 1) ∧ Org (t + 1) ∧ Inner (t + 1) := by
  obtain ⟨H, hO, hI⟩ := H
  have hT := q_tip3 t H
  have hO2 := hO
  unfold Tip3 at H
  unfold Org at hO2
  obtain ⟨h0_7, h0_6, -, -, -, -, -, -, h1_7, h1_6, -, -, -, -, -, -, -, -⟩ := H
  obtain ⟨-, -, h20, -, h21⟩ := hO2
  have A := q_A3 t hp h0_7 h0_6 h1_7 h1_6 h20 h21 hI
  have h30 : state t 3 0 = false := (A 3 (by norm_num) (by omega)).1.trans (by decide)
  have h31 : state t 3 1 = true := (A 3 (by norm_num) (by omega)).2.trans (by decide)
  exact ⟨hT, q_org t hO h30 h31, q_inner t A⟩

/-- Cells known at time 4; `k:v` stands for the cell `(t - k, y)`. row 0: 6:OFF, 5:OFF, 4:OFF, 3:OFF, 2:OFF, 1:ON, 0:ON; row 1: 7:ON, 5:ON, 4:OFF, 3:ON, 2:ON, 1:ON; row 2: 6:ON, 5:ON, 4:OFF, 3:ON, 2:ON; row 3: 5:ON, 4:ON, 3:ON. -/
def E4 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true)

/-- Cells known at time 5; `k:v` stands for the cell `(t - k, y)`. row 0: 6:ON, 5:OFF, 4:ON, 3:OFF, 2:OFF, 1:ON, 0:ON; row 1: 8:ON, 7:OFF, 6:ON, 5:ON, 4:ON, 3:OFF, 2:ON, 1:ON; row 2: 7:ON, 6:OFF, 5:OFF, 4:OFF, 3:ON; row 3: 6:ON, 4:ON, 3:ON. -/
def E5 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true)

/-- Cells known at time 6; `k:v` stands for the cell `(t - k, y)`. row 0: 8:ON, 6:OFF, 5:ON, 4:ON, 3:OFF, 2:OFF, 1:ON, 0:ON; row 1: 8:OFF, 7:ON, 6:ON, 5:ON, 4:OFF, 3:ON, 2:ON, 1:ON; row 2: 7:OFF, 6:ON, 5:OFF, 2:ON; row 3: 3:ON. -/
def E6 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true)

/-- Cells known at time 7; `k:v` stands for the cell `(t - k, y)`. row 0: 9:ON, 8:OFF, 7:OFF, 6:OFF, 5:ON, 4:OFF, 3:OFF, 2:OFF, 1:ON, 0:ON; row 1: 8:ON, 7:OFF, 6:ON, 4:ON, 3:OFF, 2:ON, 1:ON; row 2: 7:ON, 4:OFF, 3:ON; row 3: 4:ON. -/
def E7 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = true)

/-- Cells known at time 8; `k:v` stands for the cell `(t - k, y)`. row 0: 9:OFF, 8:OFF, 7:OFF, 6:ON, 5:OFF, 4:OFF, 3:OFF, 2:OFF, 1:ON, 0:ON; row 1: 8:OFF, 7:ON, 5:ON, 4:OFF, 3:ON, 2:ON, 1:ON; row 2: 5:OFF, 4:ON, 2:ON. -/
def E8 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true)

/-- Cells known at time 9; `k:v` stands for the cell `(t - k, y)`. row 0: 9:OFF, 8:OFF, 7:ON, 6:OFF, 5:OFF, 4:ON, 3:OFF, 2:OFF, 1:ON, 0:ON; row 1: 8:ON, 7:OFF, 6:ON, 5:OFF, 4:ON, 3:OFF, 2:ON, 1:ON; row 2: 5:ON, 4:OFF, 3:ON. -/
def E9 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true)

/-- The cells at time 4, computed from the definition. -/
lemma q_b4_h0_6 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 6 → state 4 x 0 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_5 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 5 → state 4 x 0 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_4 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 4 → state 4 x 0 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_3 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 3 → state 4 x 0 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_2 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 2 → state 4 x 0 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_1 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 1 → state 4 x 0 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_0 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 0 → state 4 x 0 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h1_7 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 7 → state 4 x 1 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h1_5 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 5 → state 4 x 1 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h1_4 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 4 → state 4 x 1 = false := by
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
lemma q_b4_h2_6 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 6 → state 4 x 2 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h2_5 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 5 → state 4 x 2 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h2_4 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 4 → state 4 x 2 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h2_3 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 3 → state 4 x 2 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h2_2 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 2 → state 4 x 2 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h3_5 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 5 → state 4 x 3 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h3_4 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 4 → state 4 x 3 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h3_3 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 3 → state 4 x 3 = true := by
  intro x hx
  subst hx
  decide

lemma q_E4 : E4 4 := by
  unfold E4
  exact ⟨q_b4_h0_6, q_b4_h0_5, q_b4_h0_4, q_b4_h0_3, q_b4_h0_2, q_b4_h0_1, q_b4_h0_0, q_b4_h1_7, q_b4_h1_5, q_b4_h1_4, q_b4_h1_3, q_b4_h1_2, q_b4_h1_1, q_b4_h2_6, q_b4_h2_5, q_b4_h2_4, q_b4_h2_3, q_b4_h2_2, q_b4_h3_5, q_b4_h3_4, q_b4_h3_3⟩

lemma q_e4 (t : ℕ) (ht : t = 4) (H : E4 t) : E5 (t + 1) := by
  unfold E4 at H
  unfold E5
  obtain ⟨h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_7, h1_5, h1_4, h1_3, h1_2, h1_1, h2_6, h2_5, h2_4, h2_3, h2_2, h3_5, h3_4, h3_3⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_7 _ (by omega)) (q_far t _ _ (by omega)) rfl rfl (q_far t _ _ (by omega))]
    generalize state t (x + 1) 1 = u0
    generalize state t x 0 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ rfl (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) (h2_6 _ (by omega))]
    generalize state t x 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_5 _ (by omega)) rfl (h1_4 _ (by omega)) (h0_5 _ (by omega)) (h2_5 _ (by omega))]
    generalize state t (x - 1) 1 = u0
    cases u0 <;> decide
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
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t _ _ (by omega)) (h1_1 _ (by omega)) (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_6 _ (by omega)) (q_far t _ _ (by omega)) (h2_5 _ (by omega)) rfl (q_far t _ _ (by omega))]
    generalize state t x 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_5 _ (by omega)) (h2_6 _ (by omega)) (h2_4 _ (by omega)) (h1_5 _ (by omega)) (h3_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_4 _ (by omega)) (h2_5 _ (by omega)) (h2_3 _ (by omega)) (h1_4 _ (by omega)) (h3_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_3 _ (by omega)) (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t _ _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_5 _ (by omega)) (q_far t _ _ (by omega)) (h3_4 _ (by omega)) (h2_5 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_3 _ (by omega)) (h3_4 _ (by omega)) (q_far t _ _ (by omega)) (h2_3 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_far t _ _ (by omega)) (h3_3 _ (by omega)) (q_far t _ _ (by omega)) (h2_2 _ (by omega)) (q_far t _ _ (by omega))]
    decide

lemma q_E5 : E5 5 := q_e4 4 rfl q_E4

lemma q_e5 (t : ℕ) (ht : t = 5) (H : E5 t) : E6 (t + 1) := by
  unfold E5 at H
  unfold E6
  obtain ⟨h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_7, h2_6, h2_5, h2_4, h2_3, h3_6, h3_4, h3_3⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ rfl rfl (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    generalize state t (x - 1) 0 = u0
    generalize state t x 0 = u1
    cases u0 <;> cases u1 <;> decide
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_7 _ (by omega)) (h1_8 _ (by omega)) (h1_6 _ (by omega)) rfl (h2_7 _ (by omega))]
    generalize state t x 0 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_6 _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) (h2_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_5 _ (by omega)) (h1_6 _ (by omega)) (h1_4 _ (by omega)) (h0_5 _ (by omega)) (h2_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_4 _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_3 _ (by omega)) (h1_4 _ (by omega)) (h1_2 _ (by omega)) (h0_3 _ (by omega)) (h2_3 _ (by omega))]
    decide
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
    rw [q_loc2 t x _ _ _ _ _ (h2_6 _ (by omega)) (h2_7 _ (by omega)) (h2_5 _ (by omega)) (h1_6 _ (by omega)) (h3_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_5 _ (by omega)) (h2_6 _ (by omega)) (h2_4 _ (by omega)) (h1_5 _ (by omega)) rfl]
    generalize state t x 3 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_4 _ (by omega)) (h2_5 _ (by omega)) (h2_3 _ (by omega)) (h1_4 _ (by omega)) (h3_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t _ _ (by omega)) rfl (q_far t _ _ (by omega)) (h1_1 _ (by omega)) (q_far t _ _ (by omega))]
    generalize state t (x - 1) 2 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_far t _ _ (by omega)) (h3_3 _ (by omega)) (q_far t _ _ (by omega)) rfl (q_far t _ _ (by omega))]
    generalize state t x 2 = u0
    cases u0 <;> decide

lemma q_E6 : E6 6 := q_e5 5 rfl q_E5

lemma q_e6 (t : ℕ) (ht : t = 6) (H : E6 t) : E7 (t + 1) := by
  unfold E6 at H
  unfold E7
  obtain ⟨h0_8, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_7, h2_6, h2_5, h2_2, h3_3⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_8 _ (by omega)) rfl rfl (h1_8 _ (by omega))]
    generalize state t (x + 1) 0 = u0
    generalize state t (x - 1) 0 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ rfl (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    generalize state t x 0 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_6 _ (by omega)) rfl (h0_5 _ (by omega)) (h1_6 _ (by omega))]
    generalize state t (x - 1) 0 = u0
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_7 _ (by omega)) (h1_8 _ (by omega)) (h1_6 _ (by omega)) rfl (h2_7 _ (by omega))]
    generalize state t x 0 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_6 _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) (h2_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_5 _ (by omega)) (h1_6 _ (by omega)) (h1_4 _ (by omega)) (h0_5 _ (by omega)) (h2_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_3 _ (by omega)) (h1_4 _ (by omega)) (h1_2 _ (by omega)) (h0_3 _ (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t _ _ (by omega)) (h1_1 _ (by omega)) (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_6 _ (by omega)) (h2_7 _ (by omega)) (h2_5 _ (by omega)) (h1_6 _ (by omega)) rfl]
    generalize state t x 3 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ rfl rfl (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    generalize state t (x - 1) 2 = u0
    generalize state t x 2 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) rfl (q_far t _ _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega))]
    generalize state t (x - 1) 2 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_3 _ (by omega)) rfl (q_far t _ _ (by omega)) rfl (q_far t _ _ (by omega))]
    generalize state t (x - 1) 3 = u0
    generalize state t x 2 = u1
    cases u0 <;> cases u1 <;> decide

lemma q_E7 : E7 7 := q_e6 6 rfl q_E6

lemma q_e7 (t : ℕ) (ht : t = 7) (H : E7 t) : E8 (t + 1) := by
  unfold E7 at H
  unfold E8
  obtain ⟨h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_8, h1_7, h1_6, h1_4, h1_3, h1_2, h1_1, h2_7, h2_4, h2_3, h3_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_8 _ (by omega)) (h0_9 _ (by omega)) (h0_7 _ (by omega)) (h1_8 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_7 _ (by omega)) (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    decide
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
    rw [q_loc1 t x _ _ _ _ _ (h1_7 _ (by omega)) (h1_8 _ (by omega)) (h1_6 _ (by omega)) (h0_7 _ (by omega)) (h2_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_6 _ (by omega)) (h1_7 _ (by omega)) rfl (h0_6 _ (by omega)) rfl]
    generalize state t (x + 1) 1 = u0
    generalize state t x 2 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_4 _ (by omega)) rfl (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    generalize state t (x - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_3 _ (by omega)) (h1_4 _ (by omega)) (h1_2 _ (by omega)) (h0_3 _ (by omega)) (h2_3 _ (by omega))]
    decide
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
    rw [q_loc2 t x _ _ _ _ _ (h2_4 _ (by omega)) rfl (h2_3 _ (by omega)) (h1_4 _ (by omega)) (h3_4 _ (by omega))]
    generalize state t (x - 1) 2 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_3 _ (by omega)) (h2_4 _ (by omega)) rfl (h1_3 _ (by omega)) rfl]
    generalize state t (x + 1) 2 = u0
    generalize state t x 3 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t _ _ (by omega)) rfl (q_far t _ _ (by omega)) (h1_1 _ (by omega)) (q_far t _ _ (by omega))]
    generalize state t (x - 1) 2 = u0
    cases u0 <;> decide

lemma q_E8 : E8 8 := q_e7 7 rfl q_E7

lemma q_e8 (t : ℕ) (ht : t = 8) (H : E8 t) : E9 (t + 1) := by
  unfold E8 at H
  unfold E9
  obtain ⟨h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_8, h1_7, h1_5, h1_4, h1_3, h1_2, h1_1, h2_5, h2_4, h2_2⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_8 _ (by omega)) (h0_9 _ (by omega)) (h0_7 _ (by omega)) (h1_8 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_7 _ (by omega)) (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    decide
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_7 _ (by omega)) (h1_8 _ (by omega)) rfl (h0_7 _ (by omega)) rfl]
    generalize state t (x + 1) 1 = u0
    generalize state t x 2 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ rfl (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) rfl]
    generalize state t x 1 = u0
    generalize state t x 2 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_5 _ (by omega)) rfl (h1_4 _ (by omega)) (h0_5 _ (by omega)) (h2_5 _ (by omega))]
    generalize state t (x - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_4 _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_3 _ (by omega)) (h1_4 _ (by omega)) (h1_2 _ (by omega)) (h0_3 _ (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega)) (h0_1 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t _ _ (by omega)) (h1_1 _ (by omega)) (q_far t _ _ (by omega)) (h0_0 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_4 _ (by omega)) (h2_5 _ (by omega)) rfl (h1_4 _ (by omega)) rfl]
    generalize state t (x + 1) 2 = u0
    generalize state t x 3 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ rfl (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) rfl]
    generalize state t x 2 = u0
    generalize state t x 3 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) rfl (q_far t _ _ (by omega)) (h1_2 _ (by omega)) (q_far t _ _ (by omega))]
    generalize state t (x - 1) 2 = u0
    cases u0 <;> decide

lemma q_E9 : E9 9 := q_e8 8 rfl q_E8

/-- The invariant at time 9. -/
lemma q_base9 : Tip1 9 ∧ Org 9 ∧ Inner 9 := by
  have H := q_E9
  unfold E9 at H
  obtain ⟨h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_5, h2_4, h2_3⟩ := H
  refine ⟨?_, ?_, ?_⟩
  · unfold Tip1
    exact ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_5, h2_4, h2_3⟩
  · unfold Org
    exact ⟨h0_9 0 (by omega), h0_8 1 (by omega), h0_7 2 (by omega),
      h1_8 1 (by omega), h1_7 2 (by omega)⟩
  · intro x h3 h8
    exfalso
    omega

/-- The invariant holds from time 9 on. -/
lemma q_inv (j : ℕ) : (Tip1 (4 * j + 9) ∧ Org (4 * j + 9) ∧ Inner (4 * j + 9)) ∧
    (Tip2 (4 * j + 10) ∧ Org (4 * j + 10) ∧ Inner (4 * j + 10)) ∧
    (Tip3 (4 * j + 11) ∧ Org (4 * j + 11) ∧ Inner (4 * j + 11)) ∧
    (Tip0 (4 * j + 12) ∧ Org (4 * j + 12) ∧ Inner (4 * j + 12)) := by
  induction j with
  | zero =>
    have A1 : Tip1 9 ∧ Org 9 ∧ Inner 9 := q_base9
    have A2 : Tip2 10 ∧ Org 10 ∧ Inner 10 := q_full1 9 (by norm_num) (by norm_num) A1
    have A3 : Tip3 11 ∧ Org 11 ∧ Inner 11 := q_full2 10 (by norm_num) (by norm_num) A2
    have A0 : Tip0 12 ∧ Org 12 ∧ Inner 12 := q_full3 11 (by norm_num) (by norm_num) A3
    exact ⟨A1, A2, A3, A0⟩
  | succ j ih =>
    have A1 := q_full0 _ (by omega) (by omega) ih.2.2.2
    have A2 := q_full1 _ (by omega) (by omega) A1
    have A3 := q_full2 _ (by omega) (by omega) A2
    have A0 := q_full3 _ (by omega) (by omega) A3
    have e0 : 4 * (j + 1) + 9 = 4 * j + 12 + 1 := by ring
    have e1 : 4 * (j + 1) + 10 = 4 * j + 12 + 1 + 1 := by ring
    have e2 : 4 * (j + 1) + 11 = 4 * j + 12 + 1 + 1 + 1 := by ring
    have e3 : 4 * (j + 1) + 12 = 4 * j + 12 + 1 + 1 + 1 + 1 := by ring
    rw [e0, e1, e2, e3]
    exact ⟨A1, A2, A3, A0⟩

/-- The axis at times `t ≡ 0 (mod 4)`, `t ≥ 8`: the cells 0 and 1 are OFF, the cells `2 ≤ x ≤ t - 8` are ON iff `x` is even, and the tip cells `t - k` are ON for `k` in [6, 1, 0]. -/
def Ax0 (t : ℕ) : Prop :=
  (∀ x : ℤ, 2 ≤ x → x + 8 ≤ (t : ℤ) → x % 2 = 0 → state t x 0 = true) ∧
  (∀ x : ℤ, 2 ≤ x → x + 8 ≤ (t : ℤ) → x % 2 = 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = 0 ∨ x = 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true)

lemma q_ax0 (t : ℕ) (H : Tip0 t ∧ Org t ∧ Inner t) : Ax0 t := by
  obtain ⟨H, hO, hI⟩ := H
  unfold Tip0 at H
  unfold Org at hO
  obtain ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -⟩ := H
  obtain ⟨h00, h10, h20, -, -⟩ := hO
  unfold Ax0
  refine ⟨?_, ?_, ?_, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0⟩
  · intro x h2 h8 hpar
    rcases (by omega : x = 2 ∨ 3 ≤ x) with h | h
    · subst h
      exact h20
    · exact (hI x h h8).1.trans (decide_eq_true hpar)
  · intro x h2 h8 hpar
    exact (hI x (by omega) h8).1.trans (decide_eq_false (by omega))
  · intro x h
    rcases h with h | h
    · subst h
      exact h00
    · subst h
      exact h10

/-- The axis at times `t ≡ 1 (mod 4)`, `t ≥ 8`: the cells 0 and 1 are OFF, the cells `2 ≤ x ≤ t - 8` are ON iff `x` is even, and the tip cells `t - k` are ON for `k` in [7, 4, 1, 0]. -/
def Ax1 (t : ℕ) : Prop :=
  (∀ x : ℤ, 2 ≤ x → x + 8 ≤ (t : ℤ) → x % 2 = 0 → state t x 0 = true) ∧
  (∀ x : ℤ, 2 ≤ x → x + 8 ≤ (t : ℤ) → x % 2 = 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = 0 ∨ x = 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true)

lemma q_ax1 (t : ℕ) (H : Tip1 t ∧ Org t ∧ Inner t) : Ax1 t := by
  obtain ⟨H, hO, hI⟩ := H
  unfold Tip1 at H
  unfold Org at hO
  obtain ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -⟩ := H
  obtain ⟨h00, h10, h20, -, -⟩ := hO
  unfold Ax1
  refine ⟨?_, ?_, ?_, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0⟩
  · intro x h2 h8 hpar
    rcases (by omega : x = 2 ∨ 3 ≤ x) with h | h
    · subst h
      exact h20
    · exact (hI x h h8).1.trans (decide_eq_true hpar)
  · intro x h2 h8 hpar
    exact (hI x (by omega) h8).1.trans (decide_eq_false (by omega))
  · intro x h
    rcases h with h | h
    · subst h
      exact h00
    · subst h
      exact h10

/-- The axis at times `t ≡ 2 (mod 4)`, `t ≥ 8`: the cells 0 and 1 are OFF, the cells `2 ≤ x ≤ t - 8` are ON iff `x` is even, and the tip cells `t - k` are ON for `k` in [6, 5, 4, 1, 0]. -/
def Ax2 (t : ℕ) : Prop :=
  (∀ x : ℤ, 2 ≤ x → x + 8 ≤ (t : ℤ) → x % 2 = 0 → state t x 0 = true) ∧
  (∀ x : ℤ, 2 ≤ x → x + 8 ≤ (t : ℤ) → x % 2 = 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = 0 ∨ x = 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true)

lemma q_ax2 (t : ℕ) (H : Tip2 t ∧ Org t ∧ Inner t) : Ax2 t := by
  obtain ⟨H, hO, hI⟩ := H
  unfold Tip2 at H
  unfold Org at hO
  obtain ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -⟩ := H
  obtain ⟨h00, h10, h20, -, -⟩ := hO
  unfold Ax2
  refine ⟨?_, ?_, ?_, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0⟩
  · intro x h2 h8 hpar
    rcases (by omega : x = 2 ∨ 3 ≤ x) with h | h
    · subst h
      exact h20
    · exact (hI x h h8).1.trans (decide_eq_true hpar)
  · intro x h2 h8 hpar
    exact (hI x (by omega) h8).1.trans (decide_eq_false (by omega))
  · intro x h
    rcases h with h | h
    · subst h
      exact h00
    · subst h
      exact h10

/-- The axis at times `t ≡ 3 (mod 4)`, `t ≥ 8`: the cells 0 and 1 are OFF, the cells `2 ≤ x ≤ t - 8` are ON iff `x` is even, and the tip cells `t - k` are ON for `k` in [7, 5, 1, 0]. -/
def Ax3 (t : ℕ) : Prop :=
  (∀ x : ℤ, 2 ≤ x → x + 8 ≤ (t : ℤ) → x % 2 = 0 → state t x 0 = true) ∧
  (∀ x : ℤ, 2 ≤ x → x + 8 ≤ (t : ℤ) → x % 2 = 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = 0 ∨ x = 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true)

lemma q_ax3 (t : ℕ) (H : Tip3 t ∧ Org t ∧ Inner t) : Ax3 t := by
  obtain ⟨H, hO, hI⟩ := H
  unfold Tip3 at H
  unfold Org at hO
  obtain ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -⟩ := H
  obtain ⟨h00, h10, h20, -, -⟩ := hO
  unfold Ax3
  refine ⟨?_, ?_, ?_, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0⟩
  · intro x h2 h8 hpar
    rcases (by omega : x = 2 ∨ 3 ≤ x) with h | h
    · subst h
      exact h20
    · exact (hI x h h8).1.trans (decide_eq_true hpar)
  · intro x h2 h8 hpar
    exact (hI x (by omega) h8).1.trans (decide_eq_false (by omega))
  · intro x h
    rcases h with h | h
    · subst h
      exact h00
    · subst h
      exact h10

lemma q_ax_8 : Ax0 8 := by
  have H := q_E8
  unfold E8 at H
  obtain ⟨-, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold Ax0
  refine ⟨?_, ?_, ?_, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0⟩
  · intro x h2 h8 _
    exfalso
    omega
  · intro x h2 h8 _
    exfalso
    omega
  · intro x h
    rcases h with h | h
    · exact h0_8 x (by omega)
    · exact h0_7 x (by omega)

/-- The axis from time 8 on. -/
lemma q_axis0 (j : ℕ) : Ax0 (4 * j + 8) := by
  rcases j with _ | j
  · exact q_ax_8
  · have e : 4 * (j + 1) + 8 = 4 * j + 12 := by ring
    rw [e]
    exact q_ax0 _ (q_inv j).2.2.2

lemma q_axis1 (j : ℕ) : Ax1 (4 * j + 9) := q_ax1 _ (q_inv j).1

lemma q_axis2 (j : ℕ) : Ax2 (4 * j + 10) := q_ax2 _ (q_inv j).2.1

lemma q_axis3 (j : ℕ) : Ax3 (4 * j + 11) := q_ax3 _ (q_inv j).2.2.1

lemma q_only_on (n c : ℕ) (hc : c ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (if i = c then 10 ^ (n - i) else 0) = 10 ^ (n - c) := by
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]

/-- The digit sum in the natural numbers. -/
def dN (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i)

lemma a_eq (n : ℕ) : a n = dN n := by
  unfold a dN
  refine Finset.sum_congr rfl (fun k _ => ?_)
  generalize state n ((k : ℤ) - (n : ℤ)) 0 = b
  cases b <;> rfl

/-- The digits of the checkerboard part of the axis (every second position). -/
def AL (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (if 8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0 then 10 ^ (n - i) else 0)

lemma q_alt_stepE (n : ℕ) (hn : 8 ≤ n) (hp : n % 2 = 0) : AL (n + 2) = AL n + 10 ^ (n - 6) := by
  unfold AL
  have e : ∀ i ∈ Finset.range (n + 1),
      (if 8 ≤ i + 1 + 1 ∧ i + 1 + 1 + 2 ≤ n + 2 ∧ (n + 2 - (i + 1 + 1)) % 2 = 0 then 10 ^ (n + 2 - (i + 1 + 1)) else 0) =
        (if 8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0 then 10 ^ (n - i) else 0) + (if i = 6 then 10 ^ (n - i) else 0) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have ex : n + 2 - (i + 1 + 1) = n - i := by omega
    by_cases h0 : i = 6
    · rw [if_pos (show 8 ≤ i + 1 + 1 ∧ i + 1 + 1 + 2 ≤ n + 2 ∧ (n + 2 - (i + 1 + 1)) % 2 = 0 by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega),
        if_pos h0, zero_add, ex]
    · by_cases hA : 8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0
      · rw [if_pos (show 8 ≤ i + 1 + 1 ∧ i + 1 + 1 + 2 ≤ n + 2 ∧ (n + 2 - (i + 1 + 1)) % 2 = 0 by omega), if_pos hA, if_neg h0, add_zero, ex]
      · rw [if_neg (show ¬ (8 ≤ i + 1 + 1 ∧ i + 1 + 1 + 2 ≤ n + 2 ∧ (n + 2 - (i + 1 + 1)) % 2 = 0) by omega), if_neg hA, if_neg h0, add_zero]
  show ∑ i ∈ Finset.range (n + 1 + 1 + 1), (if 8 ≤ i ∧ i + 2 ≤ n + 2 ∧ (n + 2 - i) % 2 = 0 then 10 ^ (n + 2 - i) else 0) = _
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_congr rfl e, Finset.sum_add_distrib,
    q_only_on n 6 (by omega), if_neg (show ¬ (8 ≤ 0 + 1 ∧ 0 + 1 + 2 ≤ n + 2 ∧ (n + 2 - (0 + 1)) % 2 = 0) by omega),
    if_neg (show ¬ (8 ≤ 0 ∧ 0 + 2 ≤ n + 2 ∧ (n + 2 - 0) % 2 = 0) by omega), add_zero, add_zero]

lemma q_alt_stepO (n : ℕ) (hn : 8 ≤ n) (hp : n % 2 = 1) : AL (n + 2) = AL n + 10 ^ (n - 7) := by
  unfold AL
  have e : ∀ i ∈ Finset.range (n + 1),
      (if 8 ≤ i + 1 + 1 ∧ i + 1 + 1 + 2 ≤ n + 2 ∧ (n + 2 - (i + 1 + 1)) % 2 = 0 then 10 ^ (n + 2 - (i + 1 + 1)) else 0) =
        (if 8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0 then 10 ^ (n - i) else 0) + (if i = 7 then 10 ^ (n - i) else 0) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have ex : n + 2 - (i + 1 + 1) = n - i := by omega
    by_cases h0 : i = 7
    · rw [if_pos (show 8 ≤ i + 1 + 1 ∧ i + 1 + 1 + 2 ≤ n + 2 ∧ (n + 2 - (i + 1 + 1)) % 2 = 0 by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega),
        if_pos h0, zero_add, ex]
    · by_cases hA : 8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0
      · rw [if_pos (show 8 ≤ i + 1 + 1 ∧ i + 1 + 1 + 2 ≤ n + 2 ∧ (n + 2 - (i + 1 + 1)) % 2 = 0 by omega), if_pos hA, if_neg h0, add_zero, ex]
      · rw [if_neg (show ¬ (8 ≤ i + 1 + 1 ∧ i + 1 + 1 + 2 ≤ n + 2 ∧ (n + 2 - (i + 1 + 1)) % 2 = 0) by omega), if_neg hA, if_neg h0, add_zero]
  show ∑ i ∈ Finset.range (n + 1 + 1 + 1), (if 8 ≤ i ∧ i + 2 ≤ n + 2 ∧ (n + 2 - i) % 2 = 0 then 10 ^ (n + 2 - i) else 0) = _
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_congr rfl e, Finset.sum_add_distrib,
    q_only_on n 7 (by omega), if_neg (show ¬ (8 ≤ 0 + 1 ∧ 0 + 1 + 2 ≤ n + 2 ∧ (n + 2 - (0 + 1)) % 2 = 0) by omega),
    if_neg (show ¬ (8 ≤ 0 ∧ 0 + 2 ≤ n + 2 ∧ (n + 2 - 0) % 2 = 0) by omega), add_zero, add_zero]

lemma q_altE (j : ℕ) : 99 * AL (2 * j + 8) + 100 = 10 ^ (2 * j + 2) := by
  induction j with
  | zero =>
    have h : AL 8 = 0 := by
      unfold AL
      exact Finset.sum_eq_zero (fun i _ => if_neg (by omega))
    norm_num [h]
  | succ j ih =>
    have e : 2 * (j + 1) + 8 = 2 * j + 8 + 2 := by ring
    rw [e, q_alt_stepE (2 * j + 8) (by omega) (by omega)]
    rw [show 2 * j + 8 - 6 = 2 * j + 2 by omega]
    rw [show (10 : ℕ) ^ (2 * (j + 1) + 2) = 100 * 10 ^ (2 * j + 2) by ring]
    generalize 10 ^ (2 * j + 2) = P at ih ⊢
    generalize AL (2 * j + 8) = S at ih ⊢
    omega

lemma q_altO (j : ℕ) : 99 * AL (2 * j + 9) + 100 = 10 ^ (2 * j + 2) := by
  induction j with
  | zero =>
    have h : AL 9 = 0 := by
      unfold AL
      exact Finset.sum_eq_zero (fun i _ => if_neg (by omega))
    norm_num [h]
  | succ j ih =>
    have e : 2 * (j + 1) + 9 = 2 * j + 9 + 2 := by ring
    rw [e, q_alt_stepO (2 * j + 9) (by omega) (by omega)]
    rw [show 2 * j + 9 - 7 = 2 * j + 2 by omega]
    rw [show (10 : ℕ) ^ (2 * (j + 1) + 2) = 100 * 10 ^ (2 * j + 2) by ring]
    generalize 10 ^ (2 * j + 2) = P at ih ⊢
    generalize AL (2 * j + 9) = S at ih ⊢
    omega

/-- The digit sum at times `n ≡ 0 (mod 4)`: the checkerboard part and the tip. -/
lemma q_dig0 (n : ℕ) (hn : 8 ≤ n) (H : Ax0 n) : dN n = AL n + (10 ^ (n - 6) + 10 ^ (n - 1) + 10 ^ n) := by
  unfold Ax0 at H
  obtain ⟨hE, hOd, hlow0, hk7, hk6, hk5, hk4, hk3, hk2, hk1, hk0⟩ := H
  unfold dN
  have e : ∀ i ∈ Finset.range (n + 1),
      (state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i) =
        (if 8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0 then 10 ^ (n - i) else 0) +
          ((if i = 6 then 10 ^ (n - i) else 0) + (if i = 1 then 10 ^ (n - i) else 0) + (if i = 0 then 10 ^ (n - i) else 0)) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state n ((i : ℤ) - (n : ℤ)) 0 = state n ((n : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - (n : ℤ) = -((n : ℤ) - (i : ℤ)) by ring]
      exact q_symX n _ 0
    rw [hs]
    by_cases ht0 : i = 0
    · rw [hk0 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 6 by omega), if_neg (show ¬ i = 1 by omega), if_pos ht0]
      simp
    · by_cases ht1 : i = 1
      · rw [hk1 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 6 by omega), if_pos ht1, if_neg (show ¬ i = 0 by omega)]
        simp
      · by_cases ht2 : i = 2
        · rw [hk2 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 6 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
          simp
        · by_cases ht3 : i = 3
          · rw [hk3 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 6 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
            simp
          · by_cases ht4 : i = 4
            · rw [hk4 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 6 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
              simp
            · by_cases ht5 : i = 5
              · rw [hk5 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 6 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                simp
              · by_cases ht6 : i = 6
                · rw [hk6 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_pos ht6, if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                  simp
                · by_cases ht7 : i = 7
                  · rw [hk7 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 6 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                    simp
                  · by_cases hlow : n ≤ i + 1
                    · rw [hlow0 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 6 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                      simp
                    · by_cases hpar : (n - i) % 2 = 0
                      · rw [hE ((n : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega), if_pos (show 8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0 by omega), if_neg (show ¬ i = 6 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                        simp
                      · rw [hOd ((n : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 6 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                        simp
  rw [Finset.sum_congr rfl e]
  simp only [Finset.sum_add_distrib]
  rw [q_only_on n 6 (by omega), q_only_on n 1 (by omega), q_only_on n 0 (by omega)]
  rw [Nat.sub_zero]
  unfold AL
  ring

/-- The digit sum at times `n ≡ 1 (mod 4)`: the checkerboard part and the tip. -/
lemma q_dig1 (n : ℕ) (hn : 8 ≤ n) (H : Ax1 n) : dN n = AL n + (10 ^ (n - 7) + 10 ^ (n - 4) + 10 ^ (n - 1) + 10 ^ n) := by
  unfold Ax1 at H
  obtain ⟨hE, hOd, hlow0, hk7, hk6, hk5, hk4, hk3, hk2, hk1, hk0⟩ := H
  unfold dN
  have e : ∀ i ∈ Finset.range (n + 1),
      (state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i) =
        (if 8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0 then 10 ^ (n - i) else 0) +
          ((if i = 7 then 10 ^ (n - i) else 0) + (if i = 4 then 10 ^ (n - i) else 0) + (if i = 1 then 10 ^ (n - i) else 0) + (if i = 0 then 10 ^ (n - i) else 0)) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state n ((i : ℤ) - (n : ℤ)) 0 = state n ((n : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - (n : ℤ) = -((n : ℤ) - (i : ℤ)) by ring]
      exact q_symX n _ 0
    rw [hs]
    by_cases ht0 : i = 0
    · rw [hk0 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 7 by omega), if_neg (show ¬ i = 4 by omega), if_neg (show ¬ i = 1 by omega), if_pos ht0]
      simp
    · by_cases ht1 : i = 1
      · rw [hk1 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 7 by omega), if_neg (show ¬ i = 4 by omega), if_pos ht1, if_neg (show ¬ i = 0 by omega)]
        simp
      · by_cases ht2 : i = 2
        · rw [hk2 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 7 by omega), if_neg (show ¬ i = 4 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
          simp
        · by_cases ht3 : i = 3
          · rw [hk3 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 7 by omega), if_neg (show ¬ i = 4 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
            simp
          · by_cases ht4 : i = 4
            · rw [hk4 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 7 by omega), if_pos ht4, if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
              simp
            · by_cases ht5 : i = 5
              · rw [hk5 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 7 by omega), if_neg (show ¬ i = 4 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                simp
              · by_cases ht6 : i = 6
                · rw [hk6 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 7 by omega), if_neg (show ¬ i = 4 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                  simp
                · by_cases ht7 : i = 7
                  · rw [hk7 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_pos ht7, if_neg (show ¬ i = 4 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                    simp
                  · by_cases hlow : n ≤ i + 1
                    · rw [hlow0 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 7 by omega), if_neg (show ¬ i = 4 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                      simp
                    · by_cases hpar : (n - i) % 2 = 0
                      · rw [hE ((n : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega), if_pos (show 8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0 by omega), if_neg (show ¬ i = 7 by omega), if_neg (show ¬ i = 4 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                        simp
                      · rw [hOd ((n : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 7 by omega), if_neg (show ¬ i = 4 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                        simp
  rw [Finset.sum_congr rfl e]
  simp only [Finset.sum_add_distrib]
  rw [q_only_on n 7 (by omega), q_only_on n 4 (by omega), q_only_on n 1 (by omega), q_only_on n 0 (by omega)]
  rw [Nat.sub_zero]
  unfold AL
  ring

/-- The digit sum at times `n ≡ 2 (mod 4)`: the checkerboard part and the tip. -/
lemma q_dig2 (n : ℕ) (hn : 8 ≤ n) (H : Ax2 n) : dN n = AL n + (10 ^ (n - 6) + 10 ^ (n - 5) + 10 ^ (n - 4) + 10 ^ (n - 1) + 10 ^ n) := by
  unfold Ax2 at H
  obtain ⟨hE, hOd, hlow0, hk7, hk6, hk5, hk4, hk3, hk2, hk1, hk0⟩ := H
  unfold dN
  have e : ∀ i ∈ Finset.range (n + 1),
      (state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i) =
        (if 8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0 then 10 ^ (n - i) else 0) +
          ((if i = 6 then 10 ^ (n - i) else 0) + (if i = 5 then 10 ^ (n - i) else 0) + (if i = 4 then 10 ^ (n - i) else 0) + (if i = 1 then 10 ^ (n - i) else 0) + (if i = 0 then 10 ^ (n - i) else 0)) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state n ((i : ℤ) - (n : ℤ)) 0 = state n ((n : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - (n : ℤ) = -((n : ℤ) - (i : ℤ)) by ring]
      exact q_symX n _ 0
    rw [hs]
    by_cases ht0 : i = 0
    · rw [hk0 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 6 by omega), if_neg (show ¬ i = 5 by omega), if_neg (show ¬ i = 4 by omega), if_neg (show ¬ i = 1 by omega), if_pos ht0]
      simp
    · by_cases ht1 : i = 1
      · rw [hk1 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 6 by omega), if_neg (show ¬ i = 5 by omega), if_neg (show ¬ i = 4 by omega), if_pos ht1, if_neg (show ¬ i = 0 by omega)]
        simp
      · by_cases ht2 : i = 2
        · rw [hk2 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 6 by omega), if_neg (show ¬ i = 5 by omega), if_neg (show ¬ i = 4 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
          simp
        · by_cases ht3 : i = 3
          · rw [hk3 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 6 by omega), if_neg (show ¬ i = 5 by omega), if_neg (show ¬ i = 4 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
            simp
          · by_cases ht4 : i = 4
            · rw [hk4 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 6 by omega), if_neg (show ¬ i = 5 by omega), if_pos ht4, if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
              simp
            · by_cases ht5 : i = 5
              · rw [hk5 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 6 by omega), if_pos ht5, if_neg (show ¬ i = 4 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                simp
              · by_cases ht6 : i = 6
                · rw [hk6 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_pos ht6, if_neg (show ¬ i = 5 by omega), if_neg (show ¬ i = 4 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                  simp
                · by_cases ht7 : i = 7
                  · rw [hk7 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 6 by omega), if_neg (show ¬ i = 5 by omega), if_neg (show ¬ i = 4 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                    simp
                  · by_cases hlow : n ≤ i + 1
                    · rw [hlow0 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 6 by omega), if_neg (show ¬ i = 5 by omega), if_neg (show ¬ i = 4 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                      simp
                    · by_cases hpar : (n - i) % 2 = 0
                      · rw [hE ((n : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega), if_pos (show 8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0 by omega), if_neg (show ¬ i = 6 by omega), if_neg (show ¬ i = 5 by omega), if_neg (show ¬ i = 4 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                        simp
                      · rw [hOd ((n : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 6 by omega), if_neg (show ¬ i = 5 by omega), if_neg (show ¬ i = 4 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                        simp
  rw [Finset.sum_congr rfl e]
  simp only [Finset.sum_add_distrib]
  rw [q_only_on n 6 (by omega), q_only_on n 5 (by omega), q_only_on n 4 (by omega), q_only_on n 1 (by omega), q_only_on n 0 (by omega)]
  rw [Nat.sub_zero]
  unfold AL
  ring

/-- The digit sum at times `n ≡ 3 (mod 4)`: the checkerboard part and the tip. -/
lemma q_dig3 (n : ℕ) (hn : 8 ≤ n) (H : Ax3 n) : dN n = AL n + (10 ^ (n - 7) + 10 ^ (n - 5) + 10 ^ (n - 1) + 10 ^ n) := by
  unfold Ax3 at H
  obtain ⟨hE, hOd, hlow0, hk7, hk6, hk5, hk4, hk3, hk2, hk1, hk0⟩ := H
  unfold dN
  have e : ∀ i ∈ Finset.range (n + 1),
      (state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i) =
        (if 8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0 then 10 ^ (n - i) else 0) +
          ((if i = 7 then 10 ^ (n - i) else 0) + (if i = 5 then 10 ^ (n - i) else 0) + (if i = 1 then 10 ^ (n - i) else 0) + (if i = 0 then 10 ^ (n - i) else 0)) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state n ((i : ℤ) - (n : ℤ)) 0 = state n ((n : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - (n : ℤ) = -((n : ℤ) - (i : ℤ)) by ring]
      exact q_symX n _ 0
    rw [hs]
    by_cases ht0 : i = 0
    · rw [hk0 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 7 by omega), if_neg (show ¬ i = 5 by omega), if_neg (show ¬ i = 1 by omega), if_pos ht0]
      simp
    · by_cases ht1 : i = 1
      · rw [hk1 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 7 by omega), if_neg (show ¬ i = 5 by omega), if_pos ht1, if_neg (show ¬ i = 0 by omega)]
        simp
      · by_cases ht2 : i = 2
        · rw [hk2 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 7 by omega), if_neg (show ¬ i = 5 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
          simp
        · by_cases ht3 : i = 3
          · rw [hk3 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 7 by omega), if_neg (show ¬ i = 5 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
            simp
          · by_cases ht4 : i = 4
            · rw [hk4 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 7 by omega), if_neg (show ¬ i = 5 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
              simp
            · by_cases ht5 : i = 5
              · rw [hk5 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 7 by omega), if_pos ht5, if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                simp
              · by_cases ht6 : i = 6
                · rw [hk6 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 7 by omega), if_neg (show ¬ i = 5 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                  simp
                · by_cases ht7 : i = 7
                  · rw [hk7 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_pos ht7, if_neg (show ¬ i = 5 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                    simp
                  · by_cases hlow : n ≤ i + 1
                    · rw [hlow0 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 7 by omega), if_neg (show ¬ i = 5 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                      simp
                    · by_cases hpar : (n - i) % 2 = 0
                      · rw [hE ((n : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega), if_pos (show 8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0 by omega), if_neg (show ¬ i = 7 by omega), if_neg (show ¬ i = 5 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                        simp
                      · rw [hOd ((n : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega), if_neg (show ¬ (8 ≤ i ∧ i + 2 ≤ n ∧ (n - i) % 2 = 0) by omega), if_neg (show ¬ i = 7 by omega), if_neg (show ¬ i = 5 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 0 by omega)]
                        simp
  rw [Finset.sum_congr rfl e]
  simp only [Finset.sum_add_distrib]
  rw [q_only_on n 7 (by omega), q_only_on n 5 (by omega), q_only_on n 1 (by omega), q_only_on n 0 (by omega)]
  rw [Nat.sub_zero]
  unfold AL
  ring

/-- The digit sums from time 8 on. -/
lemma q_v (j : ℕ) : (99 * dN (4 * j + 8) + 100 = 10 ^ (4 * j + 2) + 99 * 10 ^ (4 * j + 2) + 99 * 10 ^ (4 * j + 7) + 99 * 10 ^ (4 * j + 8)) ∧
    (99 * dN (4 * j + 9) + 100 = 10 ^ (4 * j + 2) + 99 * 10 ^ (4 * j + 2) + 99 * 10 ^ (4 * j + 5) + 99 * 10 ^ (4 * j + 8) + 99 * 10 ^ (4 * j + 9)) ∧
    (99 * dN (4 * j + 10) + 100 = 10 ^ (4 * j + 4) + 99 * 10 ^ (4 * j + 4) + 99 * 10 ^ (4 * j + 5) + 99 * 10 ^ (4 * j + 6) + 99 * 10 ^ (4 * j + 9) + 99 * 10 ^ (4 * j + 10)) ∧
    (99 * dN (4 * j + 11) + 100 = 10 ^ (4 * j + 4) + 99 * 10 ^ (4 * j + 4) + 99 * 10 ^ (4 * j + 6) + 99 * 10 ^ (4 * j + 10) + 99 * 10 ^ (4 * j + 11)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have d := q_dig0 (4 * j + 8) (by omega) (q_axis0 j)
    have g := q_altE (2 * j)
    rw [show 2 * (2 * j) + 8 = 4 * j + 8 by ring] at g
    rw [show 2 * (2 * j) + 2 = 4 * j + 2 by ring] at g
    rw [show 4 * j + 8 - 6 = 4 * j + 2 by omega, show 4 * j + 8 - 1 = 4 * j + 7 by omega] at d
    rw [d, ← g]
    ring
  · have d := q_dig1 (4 * j + 9) (by omega) (q_axis1 j)
    have g := q_altO (2 * j)
    rw [show 2 * (2 * j) + 9 = 4 * j + 9 by ring] at g
    rw [show 2 * (2 * j) + 2 = 4 * j + 2 by ring] at g
    rw [show 4 * j + 9 - 7 = 4 * j + 2 by omega, show 4 * j + 9 - 4 = 4 * j + 5 by omega, show 4 * j + 9 - 1 = 4 * j + 8 by omega] at d
    rw [d, ← g]
    ring
  · have d := q_dig2 (4 * j + 10) (by omega) (q_axis2 j)
    have g := q_altE (2 * j + 1)
    rw [show 2 * (2 * j + 1) + 8 = 4 * j + 10 by ring] at g
    rw [show 2 * (2 * j + 1) + 2 = 4 * j + 4 by ring] at g
    rw [show 4 * j + 10 - 6 = 4 * j + 4 by omega, show 4 * j + 10 - 5 = 4 * j + 5 by omega, show 4 * j + 10 - 4 = 4 * j + 6 by omega, show 4 * j + 10 - 1 = 4 * j + 9 by omega] at d
    rw [d, ← g]
    ring
  · have d := q_dig3 (4 * j + 11) (by omega) (q_axis3 j)
    have g := q_altO (2 * j + 1)
    rw [show 2 * (2 * j + 1) + 9 = 4 * j + 11 by ring] at g
    rw [show 2 * (2 * j + 1) + 2 = 4 * j + 4 by ring] at g
    rw [show 4 * j + 11 - 7 = 4 * j + 4 by omega, show 4 * j + 11 - 5 = 4 * j + 6 by omega, show 4 * j + 11 - 1 = 4 * j + 10 by omega] at d
    rw [d, ← g]
    ring

lemma q_d_0 : dN 0 = 1 := by decide
lemma q_d_1 : dN 1 = 11 := by decide
lemma q_d_2 : dN 2 = 110 := by decide
lemma q_d_3 : dN 3 = 1100 := by decide
lemma q_d_4 : dN 4 = 11000 := by decide
lemma q_d_5 : dN 5 = 110010 := by
  have H := q_E5
  unfold E5 at H
  obtain ⟨-, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  have e : ∀ i ∈ Finset.range (5 + 1),
      (state 5 ((i : ℤ) - ((5 : ℕ) : ℤ)) 0).toNat * 10 ^ (5 - i) =
        (if i = 0 ∨ i = 1 ∨ i = 4 then 10 ^ (5 - i) else 0) := by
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
lemma q_d_6 : dN 6 = 1100110 := by
  have H := q_E6
  unfold E6 at H
  obtain ⟨-, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  have e : ∀ i ∈ Finset.range (6 + 1),
      (state 6 ((i : ℤ) - ((6 : ℕ) : ℤ)) 0).toNat * 10 ^ (6 - i) =
        (if i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5 then 10 ^ (6 - i) else 0) := by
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
lemma q_d_7 : dN 7 = 11000100 := by
  have H := q_E7
  unfold E7 at H
  obtain ⟨-, -, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  have e : ∀ i ∈ Finset.range (7 + 1),
      (state 7 ((i : ℤ) - ((7 : ℕ) : ℤ)) 0).toNat * 10 ^ (7 - i) =
        (if i = 0 ∨ i = 1 ∨ i = 5 then 10 ^ (7 - i) else 0) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state 7 ((i : ℤ) - ((7 : ℕ) : ℤ)) 0 = state 7 (((7 : ℕ) : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - ((7 : ℕ) : ℤ) = -(((7 : ℕ) : ℤ) - (i : ℤ)) by ring]
      exact q_symX 7 _ 0
    rw [hs]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h0_0 (((7 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_1 (((7 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_2 (((7 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_3 (((7 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_4 (((7 : ℕ) : ℤ) - ((4 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_5 (((7 : ℕ) : ℤ) - ((5 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_6 (((7 : ℕ) : ℤ) - ((6 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_7 (((7 : ℕ) : ℤ) - ((7 : ℕ) : ℤ)) (by norm_num)]
      decide
  unfold dN
  rw [Finset.sum_congr rfl e]
  decide
lemma q_d_8 : dN 8 = 110000100 := by
  have key : ∀ j : ℕ, j = 0 → dN (4 * j + 8) = 110000100 := by
    intro j hj
    have h := (q_v j).1
    have e0 : (10 : ℕ) ^ (4 * j + 2) = 100 := by
      subst hj
      norm_num
    have e1 : (10 : ℕ) ^ (4 * j + 7) = 10000000 := by
      subst hj
      norm_num
    have e2 : (10 : ℕ) ^ (4 * j + 8) = 100000000 := by
      subst hj
      norm_num
    rw [e0, e1, e2] at h
    generalize dN (4 * j + 8) = d at h ⊢
    omega
  exact key 0 rfl
lemma q_d_9 : dN 9 = 1100100100 := by
  have key : ∀ j : ℕ, j = 0 → dN (4 * j + 9) = 1100100100 := by
    intro j hj
    have h := (q_v j).2.1
    have e0 : (10 : ℕ) ^ (4 * j + 2) = 100 := by
      subst hj
      norm_num
    have e1 : (10 : ℕ) ^ (4 * j + 5) = 100000 := by
      subst hj
      norm_num
    have e2 : (10 : ℕ) ^ (4 * j + 8) = 100000000 := by
      subst hj
      norm_num
    have e3 : (10 : ℕ) ^ (4 * j + 9) = 1000000000 := by
      subst hj
      norm_num
    rw [e0, e1, e2, e3] at h
    generalize dN (4 * j + 9) = d at h ⊢
    omega
  exact key 0 rfl
lemma q_d_10 : dN 10 = 11001110100 := by
  have key : ∀ j : ℕ, j = 0 → dN (4 * j + 10) = 11001110100 := by
    intro j hj
    have h := (q_v j).2.2.1
    have e0 : (10 : ℕ) ^ (4 * j + 4) = 10000 := by
      subst hj
      norm_num
    have e1 : (10 : ℕ) ^ (4 * j + 5) = 100000 := by
      subst hj
      norm_num
    have e2 : (10 : ℕ) ^ (4 * j + 6) = 1000000 := by
      subst hj
      norm_num
    have e3 : (10 : ℕ) ^ (4 * j + 9) = 1000000000 := by
      subst hj
      norm_num
    have e4 : (10 : ℕ) ^ (4 * j + 10) = 10000000000 := by
      subst hj
      norm_num
    rw [e0, e1, e2, e3, e4] at h
    generalize dN (4 * j + 10) = d at h ⊢
    omega
  exact key 0 rfl
lemma q_d_11 : dN 11 = 110001010100 := by
  have key : ∀ j : ℕ, j = 0 → dN (4 * j + 11) = 110001010100 := by
    intro j hj
    have h := (q_v j).2.2.2
    have e0 : (10 : ℕ) ^ (4 * j + 4) = 10000 := by
      subst hj
      norm_num
    have e1 : (10 : ℕ) ^ (4 * j + 6) = 1000000 := by
      subst hj
      norm_num
    have e2 : (10 : ℕ) ^ (4 * j + 10) = 10000000000 := by
      subst hj
      norm_num
    have e3 : (10 : ℕ) ^ (4 * j + 11) = 100000000000 := by
      subst hj
      norm_num
    rw [e0, e1, e2, e3] at h
    generalize dN (4 * j + 11) = d at h ⊢
    omega
  exact key 0 rfl
lemma q_d_12 : dN 12 = 1100001010100 := by
  have key : ∀ j : ℕ, j = 1 → dN (4 * j + 8) = 1100001010100 := by
    intro j hj
    have h := (q_v j).1
    have e0 : (10 : ℕ) ^ (4 * j + 2) = 1000000 := by
      subst hj
      norm_num
    have e1 : (10 : ℕ) ^ (4 * j + 7) = 100000000000 := by
      subst hj
      norm_num
    have e2 : (10 : ℕ) ^ (4 * j + 8) = 1000000000000 := by
      subst hj
      norm_num
    rw [e0, e1, e2] at h
    generalize dN (4 * j + 8) = d at h ⊢
    omega
  exact key 1 rfl
lemma a0 : a 0 = 1 := by
  rw [a_eq]
  exact q_d_0
lemma a1 : a 1 = 11 := by
  rw [a_eq]
  exact q_d_1
lemma a2 : a 2 = 110 := by
  rw [a_eq]
  exact q_d_2
lemma a3 : a 3 = 1100 := by
  rw [a_eq]
  exact q_d_3
lemma a4 : a 4 = 11000 := by
  rw [a_eq]
  exact q_d_4
lemma a5 : a 5 = 110010 := by
  rw [a_eq]
  exact q_d_5
lemma a6 : a 6 = 1100110 := by
  rw [a_eq]
  exact q_d_6
lemma a7 : a 7 = 11000100 := by
  rw [a_eq]
  exact q_d_7
lemma a8 : a 8 = 110000100 := by
  rw [a_eq]
  exact q_d_8
lemma a9 : a 9 = 1100100100 := by
  rw [a_eq]
  exact q_d_9
lemma a10 : a 10 = 11001110100 := by
  rw [a_eq]
  exact q_d_10
lemma a11 : a 11 = 110001010100 := by
  rw [a_eq]
  exact q_d_11
lemma a12 : a 12 = 1100001010100 := by
  rw [a_eq]
  exact q_d_12
lemma q_rec0 : (a (11) : ℤ) = (a (10) : ℤ) + 10000 * (a (7) : ℤ) - 10000 * (a (6) : ℤ) := by
  norm_num [a11, a10, a7, a6]
lemma q_rec1 : (a (12) : ℤ) = (a (11) : ℤ) + 10000 * (a (8) : ℤ) - 10000 * (a (7) : ℤ) := by
  norm_num [a12, a11, a8, a7]

/-- The recurrence, from index 11 on. -/
lemma q_rec (m : ℕ) : (a (m + 11) : ℤ) = (a (m + 10) : ℤ) + 10000 * (a (m + 7) : ℤ) - 10000 * (a (m + 6) : ℤ) := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | h2
  · exact q_rec0
  · exact q_rec1
  · obtain ⟨j, hj⟩ : ∃ j, m = 4 * j + 2 ∨ m = 4 * j + 3 ∨ m = 4 * j + 4 ∨ m = 4 * j + 5 :=
      ⟨(m - 2) / 4, by omega⟩
    rcases hj with rfl | rfl | rfl | rfl
    · rw [a_eq, a_eq, a_eq, a_eq]
      have h11 : 99 * dN (4 * j + 2 + 11) + 100 = 10 ^ (4 * (j + 1) + 2) + 99 * 10 ^ (4 * (j + 1) + 2) + 99 * 10 ^ (4 * (j + 1) + 5) + 99 * 10 ^ (4 * (j + 1) + 8) + 99 * 10 ^ (4 * (j + 1) + 9) := (q_v (j + 1)).2.1
      rw [show (10 : ℕ) ^ (4 * (j + 1) + 2) = 1000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 5) = 1000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 8) = 1000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 9) = 10000000000000 * 10 ^ (4 * j) by ring] at h11
      have h10 : 99 * dN (4 * j + 2 + 10) + 100 = 10 ^ (4 * (j + 1) + 2) + 99 * 10 ^ (4 * (j + 1) + 2) + 99 * 10 ^ (4 * (j + 1) + 7) + 99 * 10 ^ (4 * (j + 1) + 8) := (q_v (j + 1)).1
      rw [show (10 : ℕ) ^ (4 * (j + 1) + 2) = 1000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 7) = 100000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 8) = 1000000000000 * 10 ^ (4 * j) by ring] at h10
      have h7 : 99 * dN (4 * j + 2 + 7) + 100 = 10 ^ (4 * j + 2) + 99 * 10 ^ (4 * j + 2) + 99 * 10 ^ (4 * j + 5) + 99 * 10 ^ (4 * j + 8) + 99 * 10 ^ (4 * j + 9) := (q_v j).2.1
      rw [show (10 : ℕ) ^ (4 * j + 2) = 100 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 5) = 100000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 8) = 100000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 9) = 1000000000 * 10 ^ (4 * j) by ring] at h7
      have h6 : 99 * dN (4 * j + 2 + 6) + 100 = 10 ^ (4 * j + 2) + 99 * 10 ^ (4 * j + 2) + 99 * 10 ^ (4 * j + 7) + 99 * 10 ^ (4 * j + 8) := (q_v j).1
      rw [show (10 : ℕ) ^ (4 * j + 2) = 100 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 7) = 10000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 8) = 100000000 * 10 ^ (4 * j) by ring] at h6
      generalize (10 : ℕ) ^ (4 * j) = P at h11 h10 h7 h6
      generalize dN (4 * j + 2 + 11) = d11 at h11 ⊢
      generalize dN (4 * j + 2 + 10) = d10 at h10 ⊢
      generalize dN (4 * j + 2 + 7) = d7 at h7 ⊢
      generalize dN (4 * j + 2 + 6) = d6 at h6 ⊢
      linarith
    · rw [a_eq, a_eq, a_eq, a_eq]
      have h11 : 99 * dN (4 * j + 3 + 11) + 100 = 10 ^ (4 * (j + 1) + 4) + 99 * 10 ^ (4 * (j + 1) + 4) + 99 * 10 ^ (4 * (j + 1) + 5) + 99 * 10 ^ (4 * (j + 1) + 6) + 99 * 10 ^ (4 * (j + 1) + 9) + 99 * 10 ^ (4 * (j + 1) + 10) := (q_v (j + 1)).2.2.1
      rw [show (10 : ℕ) ^ (4 * (j + 1) + 4) = 100000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 5) = 1000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 6) = 10000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 9) = 10000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 10) = 100000000000000 * 10 ^ (4 * j) by ring] at h11
      have h10 : 99 * dN (4 * j + 3 + 10) + 100 = 10 ^ (4 * (j + 1) + 2) + 99 * 10 ^ (4 * (j + 1) + 2) + 99 * 10 ^ (4 * (j + 1) + 5) + 99 * 10 ^ (4 * (j + 1) + 8) + 99 * 10 ^ (4 * (j + 1) + 9) := (q_v (j + 1)).2.1
      rw [show (10 : ℕ) ^ (4 * (j + 1) + 2) = 1000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 5) = 1000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 8) = 1000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 9) = 10000000000000 * 10 ^ (4 * j) by ring] at h10
      have h7 : 99 * dN (4 * j + 3 + 7) + 100 = 10 ^ (4 * j + 4) + 99 * 10 ^ (4 * j + 4) + 99 * 10 ^ (4 * j + 5) + 99 * 10 ^ (4 * j + 6) + 99 * 10 ^ (4 * j + 9) + 99 * 10 ^ (4 * j + 10) := (q_v j).2.2.1
      rw [show (10 : ℕ) ^ (4 * j + 4) = 10000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 5) = 100000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 6) = 1000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 9) = 1000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 10) = 10000000000 * 10 ^ (4 * j) by ring] at h7
      have h6 : 99 * dN (4 * j + 3 + 6) + 100 = 10 ^ (4 * j + 2) + 99 * 10 ^ (4 * j + 2) + 99 * 10 ^ (4 * j + 5) + 99 * 10 ^ (4 * j + 8) + 99 * 10 ^ (4 * j + 9) := (q_v j).2.1
      rw [show (10 : ℕ) ^ (4 * j + 2) = 100 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 5) = 100000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 8) = 100000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 9) = 1000000000 * 10 ^ (4 * j) by ring] at h6
      generalize (10 : ℕ) ^ (4 * j) = P at h11 h10 h7 h6
      generalize dN (4 * j + 3 + 11) = d11 at h11 ⊢
      generalize dN (4 * j + 3 + 10) = d10 at h10 ⊢
      generalize dN (4 * j + 3 + 7) = d7 at h7 ⊢
      generalize dN (4 * j + 3 + 6) = d6 at h6 ⊢
      linarith
    · rw [a_eq, a_eq, a_eq, a_eq]
      have h11 : 99 * dN (4 * j + 4 + 11) + 100 = 10 ^ (4 * (j + 1) + 4) + 99 * 10 ^ (4 * (j + 1) + 4) + 99 * 10 ^ (4 * (j + 1) + 6) + 99 * 10 ^ (4 * (j + 1) + 10) + 99 * 10 ^ (4 * (j + 1) + 11) := (q_v (j + 1)).2.2.2
      rw [show (10 : ℕ) ^ (4 * (j + 1) + 4) = 100000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 6) = 10000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 10) = 100000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 11) = 1000000000000000 * 10 ^ (4 * j) by ring] at h11
      have h10 : 99 * dN (4 * j + 4 + 10) + 100 = 10 ^ (4 * (j + 1) + 4) + 99 * 10 ^ (4 * (j + 1) + 4) + 99 * 10 ^ (4 * (j + 1) + 5) + 99 * 10 ^ (4 * (j + 1) + 6) + 99 * 10 ^ (4 * (j + 1) + 9) + 99 * 10 ^ (4 * (j + 1) + 10) := (q_v (j + 1)).2.2.1
      rw [show (10 : ℕ) ^ (4 * (j + 1) + 4) = 100000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 5) = 1000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 6) = 10000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 9) = 10000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 10) = 100000000000000 * 10 ^ (4 * j) by ring] at h10
      have h7 : 99 * dN (4 * j + 4 + 7) + 100 = 10 ^ (4 * j + 4) + 99 * 10 ^ (4 * j + 4) + 99 * 10 ^ (4 * j + 6) + 99 * 10 ^ (4 * j + 10) + 99 * 10 ^ (4 * j + 11) := (q_v j).2.2.2
      rw [show (10 : ℕ) ^ (4 * j + 4) = 10000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 6) = 1000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 10) = 10000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 11) = 100000000000 * 10 ^ (4 * j) by ring] at h7
      have h6 : 99 * dN (4 * j + 4 + 6) + 100 = 10 ^ (4 * j + 4) + 99 * 10 ^ (4 * j + 4) + 99 * 10 ^ (4 * j + 5) + 99 * 10 ^ (4 * j + 6) + 99 * 10 ^ (4 * j + 9) + 99 * 10 ^ (4 * j + 10) := (q_v j).2.2.1
      rw [show (10 : ℕ) ^ (4 * j + 4) = 10000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 5) = 100000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 6) = 1000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 9) = 1000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 10) = 10000000000 * 10 ^ (4 * j) by ring] at h6
      generalize (10 : ℕ) ^ (4 * j) = P at h11 h10 h7 h6
      generalize dN (4 * j + 4 + 11) = d11 at h11 ⊢
      generalize dN (4 * j + 4 + 10) = d10 at h10 ⊢
      generalize dN (4 * j + 4 + 7) = d7 at h7 ⊢
      generalize dN (4 * j + 4 + 6) = d6 at h6 ⊢
      linarith
    · rw [a_eq, a_eq, a_eq, a_eq]
      have h11 : 99 * dN (4 * j + 5 + 11) + 100 = 10 ^ (4 * (j + 2) + 2) + 99 * 10 ^ (4 * (j + 2) + 2) + 99 * 10 ^ (4 * (j + 2) + 7) + 99 * 10 ^ (4 * (j + 2) + 8) := (q_v (j + 2)).1
      rw [show (10 : ℕ) ^ (4 * (j + 2) + 2) = 10000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 2) + 7) = 1000000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 2) + 8) = 10000000000000000 * 10 ^ (4 * j) by ring] at h11
      have h10 : 99 * dN (4 * j + 5 + 10) + 100 = 10 ^ (4 * (j + 1) + 4) + 99 * 10 ^ (4 * (j + 1) + 4) + 99 * 10 ^ (4 * (j + 1) + 6) + 99 * 10 ^ (4 * (j + 1) + 10) + 99 * 10 ^ (4 * (j + 1) + 11) := (q_v (j + 1)).2.2.2
      rw [show (10 : ℕ) ^ (4 * (j + 1) + 4) = 100000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 6) = 10000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 10) = 100000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 11) = 1000000000000000 * 10 ^ (4 * j) by ring] at h10
      have h7 : 99 * dN (4 * j + 5 + 7) + 100 = 10 ^ (4 * (j + 1) + 2) + 99 * 10 ^ (4 * (j + 1) + 2) + 99 * 10 ^ (4 * (j + 1) + 7) + 99 * 10 ^ (4 * (j + 1) + 8) := (q_v (j + 1)).1
      rw [show (10 : ℕ) ^ (4 * (j + 1) + 2) = 1000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 7) = 100000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 8) = 1000000000000 * 10 ^ (4 * j) by ring] at h7
      have h6 : 99 * dN (4 * j + 5 + 6) + 100 = 10 ^ (4 * j + 4) + 99 * 10 ^ (4 * j + 4) + 99 * 10 ^ (4 * j + 6) + 99 * 10 ^ (4 * j + 10) + 99 * 10 ^ (4 * j + 11) := (q_v j).2.2.2
      rw [show (10 : ℕ) ^ (4 * j + 4) = 10000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 6) = 1000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 10) = 10000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 11) = 100000000000 * 10 ^ (4 * j) by ring] at h6
      generalize (10 : ℕ) ^ (4 * j) = P at h11 h10 h7 h6
      generalize dN (4 * j + 5 + 11) = d11 at h11 ⊢
      generalize dN (4 * j + 5 + 10) = d10 at h10 ⊢
      generalize dN (4 * j + 5 + 7) = d7 at h7 ⊢
      generalize dN (4 * j + 5 + 6) = d6 at h6 ⊢
      linarith

end A278664Corrected

open OMA.S_oeis_a278664 A278664Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a278664.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    have e1 : m + 11 - 1 = m + 10 := by omega
    have e4 : m + 11 - 4 = m + 7 := by omega
    have e5 : m + 11 - 5 = m + 6 := by omega
    rw [e1, e4, e5]
    exact q_rec m
  · have el : ∀ S : PowerSeries ℤ, S * ((1 - X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2) : PowerSeries ℤ) =
        C (1 : ℤ) * (S * X ^ 0) + C (-1 : ℤ) * (S * X ^ 1) + C (-10000 : ℤ) * (S * X ^ 4) + C (10000 : ℤ) * (S * X ^ 5) := by
      intro S
      simp only [map_neg, map_one, map_ofNat]
      ring
    have er : (1 + 10 * X + 99 * X ^ 2 + 990 * X ^ 3 - 100 * X ^ 4 - 990 * X ^ 5 + 100 * X ^ 6 - 10 * X ^ 7 + 10000 * X ^ 10 : PowerSeries ℤ) =
        C (1 : ℤ) * X ^ 0 + C (10 : ℤ) * X ^ 1 + C (99 : ℤ) * X ^ 2 + C (990 : ℤ) * X ^ 3 + C (-100 : ℤ) * X ^ 4 + C (-990 : ℤ) * X ^ 5 + C (100 : ℤ) * X ^ 6 + C (-10 : ℤ) * X ^ 7 + C (10000 : ℤ) * X ^ 10 := by
      simp only [map_neg, map_one, map_ofNat]
      ring
    rw [el, er]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
    rcases Nat.lt_or_ge n 11 with h | h
    · interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
      have e1 : m + 11 - 1 = m + 10 := by omega
      have e2 : m + 11 - 2 = m + 9 := by omega
      have e3 : m + 11 - 3 = m + 8 := by omega
      have e4 : m + 11 - 4 = m + 7 := by omega
      have e5 : m + 11 - 5 = m + 6 := by omega
      have e6 : m + 11 - 6 = m + 5 := by omega
      have e7 : m + 11 - 7 = m + 4 := by omega
      have e10 : m + 11 - 10 = m + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7, e10]
      have hr := q_rec m
      norm_num [coeff_C]
      linarith

