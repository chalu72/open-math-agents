import OMAStatements.S_oeis_a280371

import Mathlib

/-!
# OEIS A280371 (2D Rule 260, x-axis): g.f. and recurrence for n > 12

The whole plane is not described. ON cells live on a sublattice inside the light cone; a triangle of 15 cells behind
the light-cone edge next to the axis is a closed system (explicit for the stages 0..8, period 8 afterwards), and the
axis behind it stays OFF by the reflection symmetry.
-/

namespace A280371Corrected
open OMA.S_oeis_a280371 PowerSeries

/-- The local rule: bit `c + 2 s` of 260, where `s` is the number of ON neighbours. -/
def q_nx (c l r d u : Bool) : Bool :=
  Nat.testBit 260 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma q_succ (n : ℕ) (x y : ℤ) : state (n + 1) x y =
    q_nx (state n x y) (state n (x - 1) y) (state n (x + 1) y) (state n x (y - 1))
      (state n x (y + 1)) := rfl

lemma q_zero (x y : ℤ) : state 0 x y = decide (x = 0 ∧ y = 0) := rfl

/-- Light cone: outside the diamond `|x| + |y| ≤ n` every cell is OFF. -/
lemma q_cone (n : ℕ) : ∀ x y : ℤ, ((n : ℤ) < x + y ∨ (n : ℤ) < x - y ∨ (n : ℤ) < y - x ∨ (n : ℤ) < -x - y) → state n x y = false := by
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

/-- ON cells only live on the sublattice `x + y ≡ n (mod 2)`. -/
lemma q_par (n : ℕ) : ∀ x y : ℤ, (x + y + (n : ℤ)) % 2 = 1 → state n x y = false := by
  induction n with
  | zero =>
    intro x y h
    rw [q_zero]
    exact decide_eq_false (by omega)
  | succ n ih =>
    intro x y h
    rw [q_succ, ih (x - 1) y (by omega), ih (x + 1) y (by omega), ih x (y - 1) (by omega),
      ih x (y + 1) (by omega)]
    generalize state n x y = c
    cases c <;> decide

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
    unfold q_nx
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
    unfold q_nx
    congr 1
    omega

/-- One step at an axis cell: the two vertical neighbours are equal. -/
lemma q_loc0 (t : ℕ) (x : ℤ) (c l r u : Bool) (hc : state t x 0 = c)
    (hl : state t (x - 1) 0 = l) (hr : state t (x + 1) 0 = r) (hu : state t x 1 = u) :
    state (t + 1) x 0 = q_nx c l r u u := by
  have h : state t x (0 - 1) = state t x (0 + 1) := by
    rw [show (0 : ℤ) - 1 = -(0 + 1) by norm_num]
    exact q_symY t x (0 + 1)
  rw [q_succ, h, show (0 : ℤ) + 1 = 1 by norm_num, hc, hl, hr, hu]

/-- One step at a cell of the row `y = 1`. -/
lemma q_loc1 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 1 = c)
    (hl : state t (x - 1) 1 = l) (hr : state t (x + 1) 1 = r) (hd : state t x 0 = d)
    (hu : state t x 2 = u) : state (t + 1) x 1 = q_nx c l r d u := by
  rw [q_succ, show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num, hc, hl, hr,
    hd, hu]

/-- One step at a cell of the row `y = 2`. -/
lemma q_loc2 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 2 = c)
    (hl : state t (x - 1) 2 = l) (hr : state t (x + 1) 2 = r) (hd : state t x 1 = d)
    (hu : state t x 3 = u) : state (t + 1) x 2 = q_nx c l r d u := by
  rw [q_succ, show (2 : ℤ) - 1 = 1 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num, hc, hl, hr,
    hd, hu]

/-- One step at a cell of the row `y = 3`. -/
lemma q_loc3 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 3 = c)
    (hl : state t (x - 1) 3 = l) (hr : state t (x + 1) 3 = r) (hd : state t x 2 = d)
    (hu : state t x 4 = u) : state (t + 1) x 3 = q_nx c l r d u := by
  rw [q_succ, show (3 : ℤ) - 1 = 2 by norm_num, show (3 : ℤ) + 1 = 4 by norm_num, hc, hl, hr,
    hd, hu]

/-- One step at a cell of the row `y = 4`. -/
lemma q_loc4 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 4 = c)
    (hl : state t (x - 1) 4 = l) (hr : state t (x + 1) 4 = r) (hd : state t x 3 = d)
    (hu : state t x 5 = u) : state (t + 1) x 4 = q_nx c l r d u := by
  rw [q_succ, show (4 : ℤ) - 1 = 3 by norm_num, show (4 : ℤ) + 1 = 5 by norm_num, hc, hl, hr,
    hd, hu]

/-- The triangle behind the light-cone edge at time 0; `k:v` stands for the cell `(t - k, y)`. row 0: 0:ON, 2:OFF, 4:OFF, 6:OFF, 8:OFF; row 1: 1:OFF, 3:OFF, 5:OFF, 7:OFF; row 2: 2:OFF, 4:OFF, 6:OFF; row 3: 3:OFF, 5:OFF; row 4: 4:OFF. -/
def q_E0 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false)

/-- The triangle behind the light-cone edge at time 1; `k:v` stands for the cell `(t - k, y)`. row 0: 0:ON, 2:ON, 4:OFF, 6:OFF, 8:OFF; row 1: 1:ON, 3:OFF, 5:OFF, 7:OFF; row 2: 2:OFF, 4:OFF, 6:OFF; row 3: 3:OFF, 5:OFF; row 4: 4:OFF. -/
def q_E1 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false)

/-- The triangle behind the light-cone edge at time 2; `k:v` stands for the cell `(t - k, y)`. row 0: 0:ON, 2:ON, 4:ON, 6:OFF, 8:OFF; row 1: 1:OFF, 3:OFF, 5:OFF, 7:OFF; row 2: 2:ON, 4:OFF, 6:OFF; row 3: 3:OFF, 5:OFF; row 4: 4:OFF. -/
def q_E2 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false)

/-- The triangle behind the light-cone edge at time 3; `k:v` stands for the cell `(t - k, y)`. row 0: 0:ON, 2:OFF, 4:OFF, 6:ON, 8:OFF; row 1: 1:ON, 3:OFF, 5:ON, 7:OFF; row 2: 2:ON, 4:ON, 6:OFF; row 3: 3:ON, 5:OFF; row 4: 4:OFF. -/
def q_E3 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false)

/-- The triangle behind the light-cone edge at time 4; `k:v` stands for the cell `(t - k, y)`. row 0: 0:ON, 2:OFF, 4:OFF, 6:OFF, 8:ON; row 1: 1:OFF, 3:OFF, 5:OFF, 7:OFF; row 2: 2:OFF, 4:OFF, 6:OFF; row 3: 3:OFF, 5:OFF; row 4: 4:ON. -/
def q_E4 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- The triangle behind the light-cone edge at time 5; `k:v` stands for the cell `(t - k, y)`. row 0: 0:ON, 2:ON, 4:OFF, 6:OFF, 8:ON; row 1: 1:ON, 3:OFF, 5:OFF, 7:OFF; row 2: 2:OFF, 4:OFF, 6:OFF; row 3: 3:OFF, 5:ON; row 4: 4:ON. -/
def q_E5 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- The triangle behind the light-cone edge at time 6; `k:v` stands for the cell `(t - k, y)`. row 0: 0:ON, 2:ON, 4:ON, 6:OFF, 8:ON; row 1: 1:OFF, 3:OFF, 5:OFF, 7:OFF; row 2: 2:ON, 4:OFF, 6:ON; row 3: 3:OFF, 5:OFF; row 4: 4:ON. -/
def q_E6 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- The triangle behind the light-cone edge at time 7; `k:v` stands for the cell `(t - k, y)`. row 0: 0:ON, 2:OFF, 4:OFF, 6:ON, 8:ON; row 1: 1:ON, 3:OFF, 5:ON, 7:ON; row 2: 2:ON, 4:ON, 6:ON; row 3: 3:ON, 5:ON; row 4: 4:ON. -/
def q_E7 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- The triangle behind the light-cone edge at time 8; `k:v` stands for the cell `(t - k, y)`. row 0: 0:ON, 2:OFF, 4:OFF, 6:OFF, 8:ON; row 1: 1:OFF, 3:OFF, 5:OFF, 7:ON; row 2: 2:OFF, 4:OFF, 6:ON; row 3: 3:OFF, 5:ON; row 4: 4:OFF. -/
def q_E8 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false)

/-- The triangle behind the light-cone edge at times `t ≡ 0 (mod 8)`, `t ≥ 9`; `k:v` stands for the cell `(t - k, y)`. row 0: 0:ON, 2:OFF, 4:OFF, 6:OFF, 8:OFF; row 1: 1:OFF, 3:OFF, 5:OFF, 7:ON; row 2: 2:OFF, 4:OFF, 6:ON; row 3: 3:OFF, 5:ON; row 4: 4:OFF. -/
def q_Tip0 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false)

/-- The triangle behind the light-cone edge at times `t ≡ 1 (mod 8)`, `t ≥ 9`; `k:v` stands for the cell `(t - k, y)`. row 0: 0:ON, 2:ON, 4:OFF, 6:OFF, 8:OFF; row 1: 1:ON, 3:OFF, 5:OFF, 7:OFF; row 2: 2:OFF, 4:OFF, 6:OFF; row 3: 3:OFF, 5:ON; row 4: 4:OFF. -/
def q_Tip1 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false)

/-- The triangle behind the light-cone edge at times `t ≡ 2 (mod 8)`, `t ≥ 9`; `k:v` stands for the cell `(t - k, y)`. row 0: 0:ON, 2:ON, 4:ON, 6:OFF, 8:OFF; row 1: 1:OFF, 3:OFF, 5:OFF, 7:OFF; row 2: 2:ON, 4:OFF, 6:ON; row 3: 3:OFF, 5:ON; row 4: 4:OFF. -/
def q_Tip2 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false)

/-- The triangle behind the light-cone edge at times `t ≡ 3 (mod 8)`, `t ≥ 9`; `k:v` stands for the cell `(t - k, y)`. row 0: 0:ON, 2:OFF, 4:OFF, 6:ON, 8:OFF; row 1: 1:ON, 3:OFF, 5:ON, 7:ON; row 2: 2:ON, 4:ON, 6:OFF; row 3: 3:ON, 5:ON; row 4: 4:OFF. -/
def q_Tip3 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false)

/-- The triangle behind the light-cone edge at times `t ≡ 4 (mod 8)`, `t ≥ 9`; `k:v` stands for the cell `(t - k, y)`. row 0: 0:ON, 2:OFF, 4:OFF, 6:OFF, 8:OFF; row 1: 1:OFF, 3:OFF, 5:OFF, 7:OFF; row 2: 2:OFF, 4:OFF, 6:OFF; row 3: 3:OFF, 5:OFF; row 4: 4:ON. -/
def q_Tip4 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- The triangle behind the light-cone edge at times `t ≡ 5 (mod 8)`, `t ≥ 9`; `k:v` stands for the cell `(t - k, y)`. row 0: 0:ON, 2:ON, 4:OFF, 6:OFF, 8:OFF; row 1: 1:ON, 3:OFF, 5:OFF, 7:OFF; row 2: 2:OFF, 4:OFF, 6:OFF; row 3: 3:OFF, 5:ON; row 4: 4:ON. -/
def q_Tip5 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- The triangle behind the light-cone edge at times `t ≡ 6 (mod 8)`, `t ≥ 9`; `k:v` stands for the cell `(t - k, y)`. row 0: 0:ON, 2:ON, 4:ON, 6:OFF, 8:OFF; row 1: 1:OFF, 3:OFF, 5:OFF, 7:OFF; row 2: 2:ON, 4:OFF, 6:ON; row 3: 3:OFF, 5:OFF; row 4: 4:ON. -/
def q_Tip6 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- The triangle behind the light-cone edge at times `t ≡ 7 (mod 8)`, `t ≥ 9`; `k:v` stands for the cell `(t - k, y)`. row 0: 0:ON, 2:OFF, 4:OFF, 6:ON, 8:OFF; row 1: 1:ON, 3:OFF, 5:ON, 7:ON; row 2: 2:ON, 4:ON, 6:ON; row 3: 3:ON, 5:ON; row 4: 4:ON. -/
def q_Tip7 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

lemma q_e0 : q_E0 0 := by
  unfold q_E0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_zero]
    exact decide_eq_true (by omega)
  · intro x hx
    rw [q_zero]
    exact decide_eq_false (by omega)
  · intro x hx
    rw [q_zero]
    exact decide_eq_false (by omega)
  · intro x hx
    rw [q_zero]
    exact decide_eq_false (by omega)
  · intro x hx
    rw [q_zero]
    exact decide_eq_false (by omega)
  · intro x hx
    rw [q_zero]
    exact decide_eq_false (by omega)
  · intro x hx
    rw [q_zero]
    exact decide_eq_false (by omega)
  · intro x hx
    rw [q_zero]
    exact decide_eq_false (by omega)
  · intro x hx
    rw [q_zero]
    exact decide_eq_false (by omega)
  · intro x hx
    rw [q_zero]
    exact decide_eq_false (by omega)
  · intro x hx
    rw [q_zero]
    exact decide_eq_false (by omega)
  · intro x hx
    rw [q_zero]
    exact decide_eq_false (by omega)
  · intro x hx
    rw [q_zero]
    exact decide_eq_false (by omega)
  · intro x hx
    rw [q_zero]
    exact decide_eq_false (by omega)
  · intro x hx
    rw [q_zero]
    exact decide_eq_false (by omega)

lemma q_es0 (t : ℕ) (H : q_E0 t) : q_E1 (t + 1) := by
  unfold q_E0 at H
  unfold q_E1
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, h1_1, h1_3, h1_5, h1_7, h2_2, h2_4, h2_6, h3_3, h3_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) (h2_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_6 _ (by omega)) (h2_4 _ (by omega)) (h1_5 _ (by omega)) (h3_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h4_4 _ (by omega)) (q_cone t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega))]
    decide

lemma q_e1 : q_E1 1 := q_es0 0 q_e0

lemma q_es1 (t : ℕ) (H : q_E1 t) : q_E2 (t + 1) := by
  unfold q_E1 at H
  unfold q_E2
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, h1_1, h1_3, h1_5, h1_7, h2_2, h2_4, h2_6, h3_3, h3_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) (h2_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_6 _ (by omega)) (h2_4 _ (by omega)) (h1_5 _ (by omega)) (h3_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h4_4 _ (by omega)) (q_cone t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega))]
    decide

lemma q_e2 : q_E2 2 := q_es1 1 q_e1

lemma q_es2 (t : ℕ) (H : q_E2 t) : q_E3 (t + 1) := by
  unfold q_E2 at H
  unfold q_E3
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, h1_1, h1_3, h1_5, h1_7, h2_2, h2_4, h2_6, h3_3, h3_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) (h2_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_6 _ (by omega)) (h2_4 _ (by omega)) (h1_5 _ (by omega)) (h3_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h4_4 _ (by omega)) (q_cone t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega))]
    decide

lemma q_e3 : q_E3 3 := q_es2 2 q_e2

lemma q_es3 (t : ℕ) (H : q_E3 t) : q_E4 (t + 1) := by
  unfold q_E3 at H
  unfold q_E4
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, h1_1, h1_3, h1_5, h1_7, h2_2, h2_4, h2_6, h3_3, h3_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) (h2_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_6 _ (by omega)) (h2_4 _ (by omega)) (h1_5 _ (by omega)) (h3_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h4_4 _ (by omega)) (q_cone t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega))]
    decide

lemma q_e4 : q_E4 4 := q_es3 3 q_e3

lemma q_es4 (t : ℕ) (H : q_E4 t) : q_E5 (t + 1) := by
  unfold q_E4 at H
  unfold q_E5
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, h1_1, h1_3, h1_5, h1_7, h2_2, h2_4, h2_6, h3_3, h3_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) (h2_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_6 _ (by omega)) (h2_4 _ (by omega)) (h1_5 _ (by omega)) (h3_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h4_4 _ (by omega)) (q_cone t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega))]
    decide

lemma q_e5 : q_E5 5 := q_es4 4 q_e4

lemma q_es5 (t : ℕ) (H : q_E5 t) : q_E6 (t + 1) := by
  unfold q_E5 at H
  unfold q_E6
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, h1_1, h1_3, h1_5, h1_7, h2_2, h2_4, h2_6, h3_3, h3_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) (h2_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_6 _ (by omega)) (h2_4 _ (by omega)) (h1_5 _ (by omega)) (h3_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h4_4 _ (by omega)) (q_cone t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega))]
    decide

lemma q_e6 : q_E6 6 := q_es5 5 q_e5

lemma q_es6 (t : ℕ) (H : q_E6 t) : q_E7 (t + 1) := by
  unfold q_E6 at H
  unfold q_E7
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, h1_1, h1_3, h1_5, h1_7, h2_2, h2_4, h2_6, h3_3, h3_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) (h2_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_6 _ (by omega)) (h2_4 _ (by omega)) (h1_5 _ (by omega)) (h3_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h4_4 _ (by omega)) (q_cone t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega))]
    decide

lemma q_e7 : q_E7 7 := q_es6 6 q_e6

lemma q_es7 (t : ℕ) (H : q_E7 t) : q_E8 (t + 1) := by
  unfold q_E7 at H
  unfold q_E8
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, h1_1, h1_3, h1_5, h1_7, h2_2, h2_4, h2_6, h3_3, h3_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) (h2_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_6 _ (by omega)) (h2_4 _ (by omega)) (h1_5 _ (by omega)) (h3_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h4_4 _ (by omega)) (q_cone t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega))]
    decide

lemma q_e8 : q_E8 8 := q_es7 7 q_e7

lemma q_es8 (t : ℕ) (H : q_E8 t) : q_Tip1 (t + 1) := by
  unfold q_E8 at H
  unfold q_Tip1
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, h1_1, h1_3, h1_5, h1_7, h2_2, h2_4, h2_6, h3_3, h3_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) (h2_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_6 _ (by omega)) (h2_4 _ (by omega)) (h1_5 _ (by omega)) (h3_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h4_4 _ (by omega)) (q_cone t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega))]
    decide

lemma q_e9 : q_Tip1 9 := q_es8 8 q_e8

lemma q_tip0 (t : ℕ) (H : q_Tip0 t) : q_Tip1 (t + 1) := by
  unfold q_Tip0 at H
  unfold q_Tip1
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, h1_1, h1_3, h1_5, h1_7, h2_2, h2_4, h2_6, h3_3, h3_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) (h2_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_6 _ (by omega)) (h2_4 _ (by omega)) (h1_5 _ (by omega)) (h3_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h4_4 _ (by omega)) (q_cone t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega))]
    decide

lemma q_tip1 (t : ℕ) (H : q_Tip1 t) : q_Tip2 (t + 1) := by
  unfold q_Tip1 at H
  unfold q_Tip2
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, h1_1, h1_3, h1_5, h1_7, h2_2, h2_4, h2_6, h3_3, h3_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) (h2_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_6 _ (by omega)) (h2_4 _ (by omega)) (h1_5 _ (by omega)) (h3_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h4_4 _ (by omega)) (q_cone t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega))]
    decide

lemma q_tip2 (t : ℕ) (H : q_Tip2 t) : q_Tip3 (t + 1) := by
  unfold q_Tip2 at H
  unfold q_Tip3
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, h1_1, h1_3, h1_5, h1_7, h2_2, h2_4, h2_6, h3_3, h3_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) (h2_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_6 _ (by omega)) (h2_4 _ (by omega)) (h1_5 _ (by omega)) (h3_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h4_4 _ (by omega)) (q_cone t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega))]
    decide

lemma q_tip3 (t : ℕ) (H : q_Tip3 t) : q_Tip4 (t + 1) := by
  unfold q_Tip3 at H
  unfold q_Tip4
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, h1_1, h1_3, h1_5, h1_7, h2_2, h2_4, h2_6, h3_3, h3_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) (h2_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_6 _ (by omega)) (h2_4 _ (by omega)) (h1_5 _ (by omega)) (h3_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h4_4 _ (by omega)) (q_cone t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega))]
    decide

lemma q_tip4 (t : ℕ) (H : q_Tip4 t) : q_Tip5 (t + 1) := by
  unfold q_Tip4 at H
  unfold q_Tip5
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, h1_1, h1_3, h1_5, h1_7, h2_2, h2_4, h2_6, h3_3, h3_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) (h2_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_6 _ (by omega)) (h2_4 _ (by omega)) (h1_5 _ (by omega)) (h3_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h4_4 _ (by omega)) (q_cone t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega))]
    decide

lemma q_tip5 (t : ℕ) (H : q_Tip5 t) : q_Tip6 (t + 1) := by
  unfold q_Tip5 at H
  unfold q_Tip6
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, h1_1, h1_3, h1_5, h1_7, h2_2, h2_4, h2_6, h3_3, h3_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) (h2_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_6 _ (by omega)) (h2_4 _ (by omega)) (h1_5 _ (by omega)) (h3_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h4_4 _ (by omega)) (q_cone t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega))]
    decide

lemma q_tip6 (t : ℕ) (H : q_Tip6 t) : q_Tip7 (t + 1) := by
  unfold q_Tip6 at H
  unfold q_Tip7
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, h1_1, h1_3, h1_5, h1_7, h2_2, h2_4, h2_6, h3_3, h3_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) (h2_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_6 _ (by omega)) (h2_4 _ (by omega)) (h1_5 _ (by omega)) (h3_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h4_4 _ (by omega)) (q_cone t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega))]
    decide

lemma q_tip7 (t : ℕ) (H : q_Tip7 t) : q_Tip0 (t + 1) := by
  unfold q_Tip7 at H
  unfold q_Tip0
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, h1_1, h1_3, h1_5, h1_7, h2_2, h2_4, h2_6, h3_3, h3_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_par t _ _ (by omega)) (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega)) (h0_0 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h1_7 _ (by omega)) (h1_5 _ (by omega)) (h0_6 _ (by omega)) (h2_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega)) (h1_1 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h2_6 _ (by omega)) (h2_4 _ (by omega)) (h1_5 _ (by omega)) (h3_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega)) (h2_2 _ (by omega)) (q_cone t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_par t _ _ (by omega)) (h4_4 _ (by omega)) (q_cone t _ _ (by omega)) (h3_3 _ (by omega)) (q_cone t _ _ (by omega))]
    decide

/-- The axis far behind the tip is OFF. -/
def q_AX (t : ℕ) : Prop := ∀ x : ℤ, -((t : ℤ) - 8) ≤ x → x ≤ (t : ℤ) - 8 → state t x 0 = false

/-- An axis cell whose two horizontal neighbours are OFF stays OFF (its two vertical neighbours are equal, so
the number of ON neighbours is 0 or 2); the cell `x = t - 7` is handled by the triangle. -/
lemma q_inner (t : ℕ) (h9 : 9 ≤ t) (r6 u7 : Bool) (hd : q_nx false false r6 u7 u7 = false)
    (h6 : ∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = r6) (h7 : ∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = u7)
    (hI : q_AX t) : q_AX (t + 1) := by
  have pos : ∀ x : ℤ, 0 ≤ x → x ≤ ((t + 1 : ℕ) : ℤ) - 8 → state (t + 1) x 0 = false := by
    intro x h0 h2
    rcases (by omega : x + 9 ≤ (t : ℤ) ∨ x = (t : ℤ) - 8 ∨ x = (t : ℤ) - 7) with h | h | h
    · have hl := hI (x - 1) (by omega) (by omega)
      have hr := hI (x + 1) (by omega) (by omega)
      rw [q_loc0 t x _ _ _ _ rfl hl hr rfl]
      generalize state t x 0 = c
      generalize state t x 1 = u
      cases c <;> cases u <;> decide
    · exact q_par (t + 1) x 0 (by omega)
    · have hc := q_par t x 0 (by omega)
      have hl := hI (x - 1) (by omega) (by omega)
      rw [q_loc0 t x _ _ _ _ hc hl (h6 (x + 1) (by omega)) (h7 x (by omega))]
      exact hd
  intro x h1 h2
  rcases le_total 0 x with h | h
  · exact pos x h h2
  · rw [← q_symX]
    exact pos (-x) (by omega) (by omega)

lemma q_full0 (t : ℕ) (h9 : 9 ≤ t) (H : q_Tip0 t ∧ q_AX t) : q_Tip1 (t + 1) ∧ q_AX (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip0 t H, ?_⟩
  unfold q_Tip0 at H
  obtain ⟨-, -, -, h0_6, -, -, -, -, h1_7, -, -, -, -, -, -⟩ := H
  exact q_inner t h9 _ _ (by decide) h0_6 h1_7 hI

lemma q_full1 (t : ℕ) (h9 : 9 ≤ t) (H : q_Tip1 t ∧ q_AX t) : q_Tip2 (t + 1) ∧ q_AX (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip1 t H, ?_⟩
  unfold q_Tip1 at H
  obtain ⟨-, -, -, h0_6, -, -, -, -, h1_7, -, -, -, -, -, -⟩ := H
  exact q_inner t h9 _ _ (by decide) h0_6 h1_7 hI

lemma q_full2 (t : ℕ) (h9 : 9 ≤ t) (H : q_Tip2 t ∧ q_AX t) : q_Tip3 (t + 1) ∧ q_AX (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip2 t H, ?_⟩
  unfold q_Tip2 at H
  obtain ⟨-, -, -, h0_6, -, -, -, -, h1_7, -, -, -, -, -, -⟩ := H
  exact q_inner t h9 _ _ (by decide) h0_6 h1_7 hI

lemma q_full3 (t : ℕ) (h9 : 9 ≤ t) (H : q_Tip3 t ∧ q_AX t) : q_Tip4 (t + 1) ∧ q_AX (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip3 t H, ?_⟩
  unfold q_Tip3 at H
  obtain ⟨-, -, -, h0_6, -, -, -, -, h1_7, -, -, -, -, -, -⟩ := H
  exact q_inner t h9 _ _ (by decide) h0_6 h1_7 hI

lemma q_full4 (t : ℕ) (h9 : 9 ≤ t) (H : q_Tip4 t ∧ q_AX t) : q_Tip5 (t + 1) ∧ q_AX (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip4 t H, ?_⟩
  unfold q_Tip4 at H
  obtain ⟨-, -, -, h0_6, -, -, -, -, h1_7, -, -, -, -, -, -⟩ := H
  exact q_inner t h9 _ _ (by decide) h0_6 h1_7 hI

lemma q_full5 (t : ℕ) (h9 : 9 ≤ t) (H : q_Tip5 t ∧ q_AX t) : q_Tip6 (t + 1) ∧ q_AX (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip5 t H, ?_⟩
  unfold q_Tip5 at H
  obtain ⟨-, -, -, h0_6, -, -, -, -, h1_7, -, -, -, -, -, -⟩ := H
  exact q_inner t h9 _ _ (by decide) h0_6 h1_7 hI

lemma q_full6 (t : ℕ) (h9 : 9 ≤ t) (H : q_Tip6 t ∧ q_AX t) : q_Tip7 (t + 1) ∧ q_AX (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip6 t H, ?_⟩
  unfold q_Tip6 at H
  obtain ⟨-, -, -, h0_6, -, -, -, -, h1_7, -, -, -, -, -, -⟩ := H
  exact q_inner t h9 _ _ (by decide) h0_6 h1_7 hI

lemma q_full7 (t : ℕ) (h9 : 9 ≤ t) (H : q_Tip7 t ∧ q_AX t) : q_Tip0 (t + 1) ∧ q_AX (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip7 t H, ?_⟩
  unfold q_Tip7 at H
  obtain ⟨-, -, -, h0_6, -, -, -, -, h1_7, -, -, -, -, -, -⟩ := H
  exact q_inner t h9 _ _ (by decide) h0_6 h1_7 hI

/-- The invariant at time 9. -/
lemma q_base : q_Tip1 9 ∧ q_AX 9 := by
  refine ⟨q_e9, ?_⟩
  have H := q_e9
  unfold q_Tip1 at H
  obtain ⟨-, -, -, -, h0_8, -, -, -, -, -, -, -, -, -, -⟩ := H
  have pos : ∀ x : ℤ, 0 ≤ x → x ≤ 1 → state 9 x 0 = false := by
    intro x h0 h1
    rcases (by omega : x = 0 ∨ x = 1) with h | h
    · exact q_par 9 x 0 (by omega)
    · exact h0_8 x (by omega)
  intro x h1 h2
  rcases le_total 0 x with h | h
  · exact pos x h (by omega)
  · rw [← q_symX]
    exact pos (-x) (by omega) (by omega)

/-- The invariant holds from time 9 on. -/
lemma q_inv (j : ℕ) : (q_Tip1 (8 * j + 9) ∧ q_AX (8 * j + 9)) ∧
    (q_Tip2 (8 * j + 10) ∧ q_AX (8 * j + 10)) ∧
    (q_Tip3 (8 * j + 11) ∧ q_AX (8 * j + 11)) ∧
    (q_Tip4 (8 * j + 12) ∧ q_AX (8 * j + 12)) ∧
    (q_Tip5 (8 * j + 13) ∧ q_AX (8 * j + 13)) ∧
    (q_Tip6 (8 * j + 14) ∧ q_AX (8 * j + 14)) ∧
    (q_Tip7 (8 * j + 15) ∧ q_AX (8 * j + 15)) ∧
    (q_Tip0 (8 * j + 16) ∧ q_AX (8 * j + 16)) := by
  induction j with
  | zero =>
    have A0 : q_Tip1 9 ∧ q_AX 9 := q_base
    have A1 : q_Tip2 10 ∧ q_AX 10 := q_full1 9 (by norm_num) A0
    have A2 : q_Tip3 11 ∧ q_AX 11 := q_full2 10 (by norm_num) A1
    have A3 : q_Tip4 12 ∧ q_AX 12 := q_full3 11 (by norm_num) A2
    have A4 : q_Tip5 13 ∧ q_AX 13 := q_full4 12 (by norm_num) A3
    have A5 : q_Tip6 14 ∧ q_AX 14 := q_full5 13 (by norm_num) A4
    have A6 : q_Tip7 15 ∧ q_AX 15 := q_full6 14 (by norm_num) A5
    have A7 : q_Tip0 16 ∧ q_AX 16 := q_full7 15 (by norm_num) A6
    exact ⟨A0, A1, A2, A3, A4, A5, A6, A7⟩
  | succ j ih =>
    have A0 := q_full0 _ (by omega) ih.2.2.2.2.2.2.2
    have A1 := q_full1 _ (by omega) A0
    have A2 := q_full2 _ (by omega) A1
    have A3 := q_full3 _ (by omega) A2
    have A4 := q_full4 _ (by omega) A3
    have A5 := q_full5 _ (by omega) A4
    have A6 := q_full6 _ (by omega) A5
    have A7 := q_full7 _ (by omega) A6
    have e0 : 8 * (j + 1) + 9 = 8 * j + 16 + 1 := by ring
    have e1 : 8 * (j + 1) + 10 = 8 * j + 16 + 1 + 1 := by ring
    have e2 : 8 * (j + 1) + 11 = 8 * j + 16 + 1 + 1 + 1 := by ring
    have e3 : 8 * (j + 1) + 12 = 8 * j + 16 + 1 + 1 + 1 + 1 := by ring
    have e4 : 8 * (j + 1) + 13 = 8 * j + 16 + 1 + 1 + 1 + 1 + 1 := by ring
    have e5 : 8 * (j + 1) + 14 = 8 * j + 16 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    have e6 : 8 * (j + 1) + 15 = 8 * j + 16 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    have e7 : 8 * (j + 1) + 16 = 8 * j + 16 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
    exact ⟨A0, A1, A2, A3, A4, A5, A6, A7⟩

lemma q_at1 (n : ℕ) (h9 : 9 ≤ n) (hr : n % 8 = 1) : q_Tip1 n ∧ q_AX n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 8 * j + 9 := ⟨(n - 9) / 8, by omega⟩
  exact (q_inv j).1

lemma q_at2 (n : ℕ) (h9 : 9 ≤ n) (hr : n % 8 = 2) : q_Tip2 n ∧ q_AX n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 8 * j + 10 := ⟨(n - 10) / 8, by omega⟩
  exact (q_inv j).2.1

lemma q_at3 (n : ℕ) (h9 : 9 ≤ n) (hr : n % 8 = 3) : q_Tip3 n ∧ q_AX n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 8 * j + 11 := ⟨(n - 11) / 8, by omega⟩
  exact (q_inv j).2.2.1

lemma q_at4 (n : ℕ) (h9 : 9 ≤ n) (hr : n % 8 = 4) : q_Tip4 n ∧ q_AX n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 8 * j + 12 := ⟨(n - 12) / 8, by omega⟩
  exact (q_inv j).2.2.2.1

lemma q_at5 (n : ℕ) (h9 : 9 ≤ n) (hr : n % 8 = 5) : q_Tip5 n ∧ q_AX n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 8 * j + 13 := ⟨(n - 13) / 8, by omega⟩
  exact (q_inv j).2.2.2.2.1

lemma q_at6 (n : ℕ) (h9 : 9 ≤ n) (hr : n % 8 = 6) : q_Tip6 n ∧ q_AX n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 8 * j + 14 := ⟨(n - 14) / 8, by omega⟩
  exact (q_inv j).2.2.2.2.2.1

lemma q_at7 (n : ℕ) (h9 : 9 ≤ n) (hr : n % 8 = 7) : q_Tip7 n ∧ q_AX n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 8 * j + 15 := ⟨(n - 15) / 8, by omega⟩
  exact (q_inv j).2.2.2.2.2.2.1

lemma q_at0 (n : ℕ) (h9 : 9 ≤ n) (hr : n % 8 = 0) : q_Tip0 n ∧ q_AX n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 8 * j + 16 := ⟨(n - 16) / 8, by omega⟩
  exact (q_inv j).2.2.2.2.2.2.2

/-- The digit sum when the axis is known: the cells `n - k`, `k = 0, 2, 4, 6, 8` have the values `v k`, the
cells with odd `k` are OFF by parity and the cells further behind are OFF. -/
lemma q_digits (n : ℕ) (v0 v2 v4 v6 v8 : Bool)
    (h0 : ∀ x : ℤ, x = (n : ℤ) - 0 → state n x 0 = v0)
    (h2 : ∀ x : ℤ, x = (n : ℤ) - 2 → state n x 0 = v2)
    (h4 : ∀ x : ℤ, x = (n : ℤ) - 4 → state n x 0 = v4)
    (h6 : ∀ x : ℤ, x = (n : ℤ) - 6 → state n x 0 = v6)
    (h8 : ∀ x : ℤ, x = (n : ℤ) - 8 → state n x 0 = v8)
    (hI : ∀ x : ℤ, 0 ≤ x → x + 9 ≤ (n : ℤ) → state n x 0 = false) :
    a n = (if 0 < n + 1 then ((v0).toNat : ℤ) * 10 ^ (n - 0) else 0) +
      (if 2 < n + 1 then ((v2).toNat : ℤ) * 10 ^ (n - 2) else 0) +
      (if 4 < n + 1 then ((v4).toNat : ℤ) * 10 ^ (n - 4) else 0) +
      (if 6 < n + 1 then ((v6).toNat : ℤ) * 10 ^ (n - 6) else 0) +
      (if 8 < n + 1 then ((v8).toNat : ℤ) * 10 ^ (n - 8) else 0) := by
  have e : ∀ j ∈ Finset.range (n + 1), ((state n ((j : ℤ) - (n : ℤ)) 0).toNat : ℤ) * 10 ^ (n - j) =
      (if j = 0 then ((v0).toNat : ℤ) * 10 ^ (n - j) else 0) +
      (if j = 2 then ((v2).toNat : ℤ) * 10 ^ (n - j) else 0) +
      (if j = 4 then ((v4).toNat : ℤ) * 10 ^ (n - j) else 0) +
      (if j = 6 then ((v6).toNat : ℤ) * 10 ^ (n - j) else 0) +
      (if j = 8 then ((v8).toNat : ℤ) * 10 ^ (n - j) else 0) := by
    intro j hj
    have hs : state n ((j : ℤ) - (n : ℤ)) 0 = state n ((n : ℤ) - (j : ℤ)) 0 := by
      rw [show (j : ℤ) - (n : ℤ) = -((n : ℤ) - (j : ℤ)) by ring]
      exact q_symX n _ 0
    rw [hs]
    have hjn := Finset.mem_range.mp hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ 9 ≤ j) with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
    · rw [h0 _ (by omega)]
      simp [hk]
    · rw [q_par n _ 0 (by omega)]
      simp [hk]
    · rw [h2 _ (by omega)]
      simp [hk]
    · rw [q_par n _ 0 (by omega)]
      simp [hk]
    · rw [h4 _ (by omega)]
      simp [hk]
    · rw [q_par n _ 0 (by omega)]
      simp [hk]
    · rw [h6 _ (by omega)]
      simp [hk]
    · rw [q_par n _ 0 (by omega)]
      simp [hk]
    · rw [h8 _ (by omega)]
      simp [hk]
    · rw [hI _ (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
  unfold a
  rw [Finset.sum_congr rfl e]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]

lemma q_a0 : a 0 = 1 := by
  have H := q_e0
  unfold q_E0 at H
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, -, -, -, -, -, -, -, -, -, -⟩ := H
  rw [q_digits 0 _ _ _ _ _ h0_0 h0_2 h0_4 h0_6 h0_8 (fun x h0 h9 => by omega)]
  norm_num
lemma q_a1 : a 1 = 10 := by
  have H := q_e1
  unfold q_E1 at H
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, -, -, -, -, -, -, -, -, -, -⟩ := H
  rw [q_digits 1 _ _ _ _ _ h0_0 h0_2 h0_4 h0_6 h0_8 (fun x h0 h9 => by omega)]
  norm_num
lemma q_a2 : a 2 = 101 := by
  have H := q_e2
  unfold q_E2 at H
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, -, -, -, -, -, -, -, -, -, -⟩ := H
  rw [q_digits 2 _ _ _ _ _ h0_0 h0_2 h0_4 h0_6 h0_8 (fun x h0 h9 => by omega)]
  norm_num
lemma q_a3 : a 3 = 1000 := by
  have H := q_e3
  unfold q_E3 at H
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, -, -, -, -, -, -, -, -, -, -⟩ := H
  rw [q_digits 3 _ _ _ _ _ h0_0 h0_2 h0_4 h0_6 h0_8 (fun x h0 h9 => by omega)]
  norm_num
lemma q_a4 : a 4 = 10000 := by
  have H := q_e4
  unfold q_E4 at H
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, -, -, -, -, -, -, -, -, -, -⟩ := H
  rw [q_digits 4 _ _ _ _ _ h0_0 h0_2 h0_4 h0_6 h0_8 (fun x h0 h9 => by omega)]
  norm_num
lemma q_a5 : a 5 = 101000 := by
  have H := q_e5
  unfold q_E5 at H
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, -, -, -, -, -, -, -, -, -, -⟩ := H
  rw [q_digits 5 _ _ _ _ _ h0_0 h0_2 h0_4 h0_6 h0_8 (fun x h0 h9 => by omega)]
  norm_num
lemma q_a6 : a 6 = 1010100 := by
  have H := q_e6
  unfold q_E6 at H
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, -, -, -, -, -, -, -, -, -, -⟩ := H
  rw [q_digits 6 _ _ _ _ _ h0_0 h0_2 h0_4 h0_6 h0_8 (fun x h0 h9 => by omega)]
  norm_num
lemma q_a7 : a 7 = 10000010 := by
  have H := q_e7
  unfold q_E7 at H
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, -, -, -, -, -, -, -, -, -, -⟩ := H
  rw [q_digits 7 _ _ _ _ _ h0_0 h0_2 h0_4 h0_6 h0_8 (fun x h0 h9 => by omega)]
  norm_num
lemma q_a8 : a 8 = 100000001 := by
  have H := q_e8
  unfold q_E8 at H
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, -, -, -, -, -, -, -, -, -, -⟩ := H
  rw [q_digits 8 _ _ _ _ _ h0_0 h0_2 h0_4 h0_6 h0_8 (fun x h0 h9 => by omega)]
  norm_num
lemma q_val0 (n : ℕ) (h9 : 9 ≤ n) (hr : n % 8 = 0) : a n = 10 ^ n := by
  obtain ⟨H, hI⟩ := q_at0 n h9 hr
  unfold q_Tip0 at H
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, -, -, -, -, -, -, -, -, -, -⟩ := H
  rw [q_digits n _ _ _ _ _ h0_0 h0_2 h0_4 h0_6 h0_8 (fun x h0 h9 => hI x (by omega) (by omega)),
    if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  simp
lemma q_val1 (n : ℕ) (h9 : 9 ≤ n) (hr : n % 8 = 1) : a n = 10 ^ n + 10 ^ (n - 2) := by
  obtain ⟨H, hI⟩ := q_at1 n h9 hr
  unfold q_Tip1 at H
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, -, -, -, -, -, -, -, -, -, -⟩ := H
  rw [q_digits n _ _ _ _ _ h0_0 h0_2 h0_4 h0_6 h0_8 (fun x h0 h9 => hI x (by omega) (by omega)),
    if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  simp
lemma q_val2 (n : ℕ) (h9 : 9 ≤ n) (hr : n % 8 = 2) : a n = 10 ^ n + 10 ^ (n - 2) + 10 ^ (n - 4) := by
  obtain ⟨H, hI⟩ := q_at2 n h9 hr
  unfold q_Tip2 at H
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, -, -, -, -, -, -, -, -, -, -⟩ := H
  rw [q_digits n _ _ _ _ _ h0_0 h0_2 h0_4 h0_6 h0_8 (fun x h0 h9 => hI x (by omega) (by omega)),
    if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  simp
lemma q_val3 (n : ℕ) (h9 : 9 ≤ n) (hr : n % 8 = 3) : a n = 10 ^ n + 10 ^ (n - 6) := by
  obtain ⟨H, hI⟩ := q_at3 n h9 hr
  unfold q_Tip3 at H
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, -, -, -, -, -, -, -, -, -, -⟩ := H
  rw [q_digits n _ _ _ _ _ h0_0 h0_2 h0_4 h0_6 h0_8 (fun x h0 h9 => hI x (by omega) (by omega)),
    if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  simp
lemma q_val4 (n : ℕ) (h9 : 9 ≤ n) (hr : n % 8 = 4) : a n = 10 ^ n := by
  obtain ⟨H, hI⟩ := q_at4 n h9 hr
  unfold q_Tip4 at H
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, -, -, -, -, -, -, -, -, -, -⟩ := H
  rw [q_digits n _ _ _ _ _ h0_0 h0_2 h0_4 h0_6 h0_8 (fun x h0 h9 => hI x (by omega) (by omega)),
    if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  simp
lemma q_val5 (n : ℕ) (h9 : 9 ≤ n) (hr : n % 8 = 5) : a n = 10 ^ n + 10 ^ (n - 2) := by
  obtain ⟨H, hI⟩ := q_at5 n h9 hr
  unfold q_Tip5 at H
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, -, -, -, -, -, -, -, -, -, -⟩ := H
  rw [q_digits n _ _ _ _ _ h0_0 h0_2 h0_4 h0_6 h0_8 (fun x h0 h9 => hI x (by omega) (by omega)),
    if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  simp
lemma q_val6 (n : ℕ) (h9 : 9 ≤ n) (hr : n % 8 = 6) : a n = 10 ^ n + 10 ^ (n - 2) + 10 ^ (n - 4) := by
  obtain ⟨H, hI⟩ := q_at6 n h9 hr
  unfold q_Tip6 at H
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, -, -, -, -, -, -, -, -, -, -⟩ := H
  rw [q_digits n _ _ _ _ _ h0_0 h0_2 h0_4 h0_6 h0_8 (fun x h0 h9 => hI x (by omega) (by omega)),
    if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  simp
lemma q_val7 (n : ℕ) (h9 : 9 ≤ n) (hr : n % 8 = 7) : a n = 10 ^ n + 10 ^ (n - 6) := by
  obtain ⟨H, hI⟩ := q_at7 n h9 hr
  unfold q_Tip7 at H
  obtain ⟨h0_0, h0_2, h0_4, h0_6, h0_8, -, -, -, -, -, -, -, -, -, -⟩ := H
  rw [q_digits n _ _ _ _ _ h0_0 h0_2 h0_4 h0_6 h0_8 (fun x h0 h9 => hI x (by omega) (by omega)),
    if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  simp
lemma q_a9 : a 9 = 1010000000 := by
  rw [q_val1 9 (by norm_num) (by norm_num)]
  norm_num
lemma q_a10 : a 10 = 10101000000 := by
  rw [q_val2 10 (by norm_num) (by norm_num)]
  norm_num
lemma q_a11 : a 11 = 100000100000 := by
  rw [q_val3 11 (by norm_num) (by norm_num)]
  norm_num
lemma q_a12 : a 12 = 1000000000000 := by
  rw [q_val4 12 (by norm_num) (by norm_num)]
  norm_num

lemma q_rec (m : ℕ) : a (m + 13) = 10000 * a (m + 9) := by
  rcases (by omega : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7) with h | h | h | h | h | h | h | h
  · rw [q_val5 (m + 13) (by omega) (by omega), q_val1 (m + 9) (by omega) (by omega)]
    rw [show m + 13 - 2 = (m + 9 - 2) + 4 by omega]
    ring
  · rw [q_val6 (m + 13) (by omega) (by omega), q_val2 (m + 9) (by omega) (by omega)]
    rw [show m + 13 - 2 = (m + 9 - 2) + 4 by omega]
    rw [show m + 13 - 4 = (m + 9 - 4) + 4 by omega]
    ring
  · rw [q_val7 (m + 13) (by omega) (by omega), q_val3 (m + 9) (by omega) (by omega)]
    rw [show m + 13 - 6 = (m + 9 - 6) + 4 by omega]
    ring
  · rw [q_val0 (m + 13) (by omega) (by omega), q_val4 (m + 9) (by omega) (by omega)]
    ring
  · rw [q_val1 (m + 13) (by omega) (by omega), q_val5 (m + 9) (by omega) (by omega)]
    rw [show m + 13 - 2 = (m + 9 - 2) + 4 by omega]
    ring
  · rw [q_val2 (m + 13) (by omega) (by omega), q_val6 (m + 9) (by omega) (by omega)]
    rw [show m + 13 - 2 = (m + 9 - 2) + 4 by omega]
    rw [show m + 13 - 4 = (m + 9 - 4) + 4 by omega]
    ring
  · rw [q_val3 (m + 13) (by omega) (by omega), q_val7 (m + 9) (by omega) (by omega)]
    rw [show m + 13 - 6 = (m + 9 - 6) + 4 by omega]
    ring
  · rw [q_val4 (m + 13) (by omega) (by omega), q_val0 (m + 9) (by omega) (by omega)]
    ring

end A280371Corrected

open OMA.S_oeis_a280371 A280371Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a280371.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    rw [show m + 13 - 4 = m + 9 by omega]
    exact q_rec m
  · have el : ∀ S : PowerSeries ℤ, S * ((1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2) : PowerSeries ℤ) =
        C (1 : ℤ) * (S * X ^ 0) + C (-10000 : ℤ) * (S * X ^ 4) := by
      intro S
      simp only [map_neg, map_one, map_ofNat]
      ring
    have er : (1 + 10 * X + 101 * X ^ 2 + 1000 * X ^ 3 + 1000 * X ^ 5 + 100 * X ^ 6 + 10 * X ^ 7 + X ^ 8 - 10000 * X ^ 12 : PowerSeries ℤ) =
        C (1 : ℤ) * X ^ 0 + C (10 : ℤ) * X ^ 1 + C (101 : ℤ) * X ^ 2 + C (1000 : ℤ) * X ^ 3 + C (1000 : ℤ) * X ^ 5 + C (100 : ℤ) * X ^ 6 + C (10 : ℤ) * X ^ 7 + C (1 : ℤ) * X ^ 8 + C (-10000 : ℤ) * X ^ 12 := by
      simp only [map_neg, map_one, map_ofNat]
      ring
    rw [el, er]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
    rcases Nat.lt_or_ge n 13 with h | h
    · interval_cases n <;> norm_num [q_a0, q_a1, q_a2, q_a3, q_a4, q_a5, q_a6, q_a7, q_a8, q_a9, q_a10, q_a11, q_a12]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
      have e1 : m + 13 - 1 = m + 12 := by omega
      have e2 : m + 13 - 2 = m + 11 := by omega
      have e3 : m + 13 - 3 = m + 10 := by omega
      have e4 : m + 13 - 4 = m + 9 := by omega
      have e5 : m + 13 - 5 = m + 8 := by omega
      have e6 : m + 13 - 6 = m + 7 := by omega
      have e7 : m + 13 - 7 = m + 6 := by omega
      have e8 : m + 13 - 8 = m + 5 := by omega
      have e12 : m + 13 - 12 = m + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7, e8, e12]
      have hr := q_rec m
      norm_num [coeff_C]
      linarith

