import OMAStatements.S_oeis_a284179

import Mathlib

/-!
# OEIS A284179 (2D Rule 813, x-axis): g.f. and recurrence for n > 14

The whole plane is not described. A strip invariant (a triangular tip table of period 8 in `t` in the rows `y = 0..4`
and the axis behind the tip, where an ON cell with ON horizontal neighbours stays ON by the reflection symmetry) is
shown to reproduce itself; it starts at `t = 10` after an explicit chain of cells from stage 4.
-/

namespace A284179Corrected
open OMA.S_oeis_a284179 PowerSeries

/-- The local rule: bit `c + 2 s` of 813, where `s` is the number of ON neighbours. -/
def nx (c l r d u : Bool) : Bool :=
  Nat.testBit 813 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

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

/-- One step at a cell of the row `y = 4`. -/
lemma q_loc4 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 4 = c)
    (hl : state t (x - 1) 4 = l) (hr : state t (x + 1) 4 = r) (hd : state t x 3 = d)
    (hu : state t x 5 = u) : state (t + 1) x 4 = nx c l r d u := by
  rw [q_succ, show (4 : ℤ) - 1 = 3 by norm_num, show (4 : ℤ) + 1 = 5 by norm_num, hc, hl, hr,
    hd, hu]

/-- One step at a cell of the row `y = 5`. -/
lemma q_loc5 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 5 = c)
    (hl : state t (x - 1) 5 = l) (hr : state t (x + 1) 5 = r) (hd : state t x 4 = d)
    (hu : state t x 6 = u) : state (t + 1) x 5 = nx c l r d u := by
  rw [q_succ, show (5 : ℤ) - 1 = 4 by norm_num, show (5 : ℤ) + 1 = 6 by norm_num, hc, hl, hr,
    hd, hu]

/-- The tip at times `t ≡ 0 (mod 8)`, `t ≥ 10`; `k:v` stands for the cell `(t - k, y)`. row 0: 9:ON, 8:ON, 7:OFF, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:OFF, 0:ON; row 1: 8:OFF, 7:ON, 6:OFF, 5:ON, 4:ON, 3:ON, 2:OFF, 1:ON; row 2: 7:OFF, 6:ON, 5:OFF, 4:ON, 3:OFF, 2:ON; row 3: 6:OFF, 5:ON, 4:OFF, 3:ON; row 4: 5:OFF, 4:ON. -/
def Tip0 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- The tip at times `t ≡ 1 (mod 8)`, `t ≥ 10`; `k:v` stands for the cell `(t - k, y)`. row 0: 9:ON, 8:ON, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:OFF, 0:ON; row 1: 8:OFF, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:ON; row 2: 7:OFF, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON; row 3: 6:OFF, 5:ON, 4:ON, 3:ON; row 4: 5:ON, 4:ON. -/
def Tip1 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- The tip at times `t ≡ 2 (mod 8)`, `t ≥ 10`; `k:v` stands for the cell `(t - k, y)`. row 0: 9:ON, 8:ON, 7:ON, 6:ON, 5:ON, 4:ON, 3:OFF, 2:ON, 1:OFF, 0:ON; row 1: 8:ON, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:OFF, 1:ON; row 2: 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON; row 3: 6:OFF, 5:ON, 4:ON, 3:ON; row 4: 5:ON, 4:ON. -/
def Tip2 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- The tip at times `t ≡ 3 (mod 8)`, `t ≥ 10`; `k:v` stands for the cell `(t - k, y)`. row 0: 9:ON, 8:ON, 7:ON, 6:ON, 5:OFF, 4:ON, 3:OFF, 2:ON, 1:OFF, 0:ON; row 1: 8:ON, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:ON; row 2: 7:OFF, 6:ON, 5:ON, 4:ON, 3:OFF, 2:ON; row 3: 6:OFF, 5:ON, 4:ON, 3:ON; row 4: 5:ON, 4:ON. -/
def Tip3 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- The tip at times `t ≡ 4 (mod 8)`, `t ≥ 10`; `k:v` stands for the cell `(t - k, y)`. row 0: 9:ON, 8:ON, 7:OFF, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:OFF, 0:ON; row 1: 8:OFF, 7:ON, 6:OFF, 5:ON, 4:ON, 3:ON, 2:OFF, 1:ON; row 2: 7:ON, 6:ON, 5:OFF, 4:ON, 3:OFF, 2:ON; row 3: 6:OFF, 5:ON, 4:OFF, 3:ON; row 4: 5:ON, 4:ON. -/
def Tip4 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- The tip at times `t ≡ 5 (mod 8)`, `t ≥ 10`; `k:v` stands for the cell `(t - k, y)`. row 0: 9:ON, 8:ON, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:OFF, 0:ON; row 1: 8:ON, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:ON; row 2: 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON; row 3: 6:ON, 5:ON, 4:ON, 3:ON; row 4: 5:OFF, 4:ON. -/
def Tip5 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- The tip at times `t ≡ 6 (mod 8)`, `t ≥ 10`; `k:v` stands for the cell `(t - k, y)`. row 0: 9:ON, 8:ON, 7:ON, 6:ON, 5:ON, 4:ON, 3:OFF, 2:ON, 1:OFF, 0:ON; row 1: 8:ON, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:OFF, 1:ON; row 2: 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON; row 3: 6:OFF, 5:ON, 4:ON, 3:ON; row 4: 5:OFF, 4:ON. -/
def Tip6 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- The tip at times `t ≡ 7 (mod 8)`, `t ≥ 10`; `k:v` stands for the cell `(t - k, y)`. row 0: 9:ON, 8:ON, 7:ON, 6:ON, 5:OFF, 4:ON, 3:OFF, 2:ON, 1:OFF, 0:ON; row 1: 8:ON, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:ON; row 2: 7:OFF, 6:ON, 5:ON, 4:ON, 3:OFF, 2:ON; row 3: 6:ON, 5:ON, 4:ON, 3:ON; row 4: 5:OFF, 4:ON. -/
def Tip7 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- The axis behind the tip: ON. -/
def AxIn (t : ℕ) : Prop := ∀ x : ℤ, 0 ≤ x → x + 10 ≤ (t : ℤ) → state t x 0 = true

/-- The tip at `t ≡ 0` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip0 (t : ℕ) (hp : 1 ≤ t) (H : Tip0 t) : Tip1 (t + 1) := by
  unfold Tip0 at H
  unfold Tip1
  obtain ⟨h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_6, h3_5, h3_4, h3_3, h4_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    rw [q_loc1 t x _ _ _ _ _ (h1_7 _ (by omega)) (h1_8 _ (by omega)) (h1_6 _ (by omega)) (h0_7 _ (by omega)) (h2_7 _ (by omega))]
    decide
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
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_0 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_6 _ (by omega)) (h2_7 _ (by omega)) (h2_5 _ (by omega)) (h1_6 _ (by omega)) (h3_6 _ (by omega))]
    decide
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
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_5 _ (by omega)) (h3_6 _ (by omega)) (h3_4 _ (by omega)) (h2_5 _ (by omega)) (h4_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_4 _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_3 _ (by omega)) (h3_4 _ (by omega)) (q_far t hp _ _ (by omega)) (h2_3 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h3_3 _ (by omega)) (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (h4_4 _ (by omega)) (h4_5 _ (by omega)) (q_far t hp _ _ (by omega)) (h3_4 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h4_4 _ (by omega)) (q_far t hp _ _ (by omega)) (h3_3 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide

/-- The tip at `t ≡ 1` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip1 (t : ℕ) (hp : 1 ≤ t) (H : Tip1 t) : Tip2 (t + 1) := by
  unfold Tip1 at H
  unfold Tip2
  obtain ⟨h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_6, h3_5, h3_4, h3_3, h4_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    rw [q_loc1 t x _ _ _ _ _ (h1_7 _ (by omega)) (h1_8 _ (by omega)) (h1_6 _ (by omega)) (h0_7 _ (by omega)) (h2_7 _ (by omega))]
    decide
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
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_0 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_6 _ (by omega)) (h2_7 _ (by omega)) (h2_5 _ (by omega)) (h1_6 _ (by omega)) (h3_6 _ (by omega))]
    decide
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
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_5 _ (by omega)) (h3_6 _ (by omega)) (h3_4 _ (by omega)) (h2_5 _ (by omega)) (h4_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_4 _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_3 _ (by omega)) (h3_4 _ (by omega)) (q_far t hp _ _ (by omega)) (h2_3 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h3_3 _ (by omega)) (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (h4_4 _ (by omega)) (h4_5 _ (by omega)) (q_far t hp _ _ (by omega)) (h3_4 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h4_4 _ (by omega)) (q_far t hp _ _ (by omega)) (h3_3 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide

/-- The tip at `t ≡ 2` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip2 (t : ℕ) (hp : 1 ≤ t) (H : Tip2 t) : Tip3 (t + 1) := by
  unfold Tip2 at H
  unfold Tip3
  obtain ⟨h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_6, h3_5, h3_4, h3_3, h4_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    rw [q_loc1 t x _ _ _ _ _ (h1_7 _ (by omega)) (h1_8 _ (by omega)) (h1_6 _ (by omega)) (h0_7 _ (by omega)) (h2_7 _ (by omega))]
    decide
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
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_0 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_6 _ (by omega)) (h2_7 _ (by omega)) (h2_5 _ (by omega)) (h1_6 _ (by omega)) (h3_6 _ (by omega))]
    decide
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
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_5 _ (by omega)) (h3_6 _ (by omega)) (h3_4 _ (by omega)) (h2_5 _ (by omega)) (h4_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_4 _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_3 _ (by omega)) (h3_4 _ (by omega)) (q_far t hp _ _ (by omega)) (h2_3 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h3_3 _ (by omega)) (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (h4_4 _ (by omega)) (h4_5 _ (by omega)) (q_far t hp _ _ (by omega)) (h3_4 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h4_4 _ (by omega)) (q_far t hp _ _ (by omega)) (h3_3 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide

/-- The tip at `t ≡ 3` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip3 (t : ℕ) (hp : 1 ≤ t) (H : Tip3 t) : Tip4 (t + 1) := by
  unfold Tip3 at H
  unfold Tip4
  obtain ⟨h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_6, h3_5, h3_4, h3_3, h4_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    rw [q_loc1 t x _ _ _ _ _ (h1_7 _ (by omega)) (h1_8 _ (by omega)) (h1_6 _ (by omega)) (h0_7 _ (by omega)) (h2_7 _ (by omega))]
    decide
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
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_0 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_6 _ (by omega)) (h2_7 _ (by omega)) (h2_5 _ (by omega)) (h1_6 _ (by omega)) (h3_6 _ (by omega))]
    decide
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
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_5 _ (by omega)) (h3_6 _ (by omega)) (h3_4 _ (by omega)) (h2_5 _ (by omega)) (h4_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_4 _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_3 _ (by omega)) (h3_4 _ (by omega)) (q_far t hp _ _ (by omega)) (h2_3 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h3_3 _ (by omega)) (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (h4_4 _ (by omega)) (h4_5 _ (by omega)) (q_far t hp _ _ (by omega)) (h3_4 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h4_4 _ (by omega)) (q_far t hp _ _ (by omega)) (h3_3 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide

/-- The tip at `t ≡ 4` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip4 (t : ℕ) (hp : 1 ≤ t) (H : Tip4 t) : Tip5 (t + 1) := by
  unfold Tip4 at H
  unfold Tip5
  obtain ⟨h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_6, h3_5, h3_4, h3_3, h4_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    rw [q_loc1 t x _ _ _ _ _ (h1_7 _ (by omega)) (h1_8 _ (by omega)) (h1_6 _ (by omega)) (h0_7 _ (by omega)) (h2_7 _ (by omega))]
    decide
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
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_0 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_6 _ (by omega)) (h2_7 _ (by omega)) (h2_5 _ (by omega)) (h1_6 _ (by omega)) (h3_6 _ (by omega))]
    decide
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
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_5 _ (by omega)) (h3_6 _ (by omega)) (h3_4 _ (by omega)) (h2_5 _ (by omega)) (h4_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_4 _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_3 _ (by omega)) (h3_4 _ (by omega)) (q_far t hp _ _ (by omega)) (h2_3 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h3_3 _ (by omega)) (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (h4_4 _ (by omega)) (h4_5 _ (by omega)) (q_far t hp _ _ (by omega)) (h3_4 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h4_4 _ (by omega)) (q_far t hp _ _ (by omega)) (h3_3 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide

/-- The tip at `t ≡ 5` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip5 (t : ℕ) (hp : 1 ≤ t) (H : Tip5 t) : Tip6 (t + 1) := by
  unfold Tip5 at H
  unfold Tip6
  obtain ⟨h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_6, h3_5, h3_4, h3_3, h4_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    rw [q_loc1 t x _ _ _ _ _ (h1_7 _ (by omega)) (h1_8 _ (by omega)) (h1_6 _ (by omega)) (h0_7 _ (by omega)) (h2_7 _ (by omega))]
    decide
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
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_0 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_6 _ (by omega)) (h2_7 _ (by omega)) (h2_5 _ (by omega)) (h1_6 _ (by omega)) (h3_6 _ (by omega))]
    decide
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
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_5 _ (by omega)) (h3_6 _ (by omega)) (h3_4 _ (by omega)) (h2_5 _ (by omega)) (h4_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_4 _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_3 _ (by omega)) (h3_4 _ (by omega)) (q_far t hp _ _ (by omega)) (h2_3 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h3_3 _ (by omega)) (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (h4_4 _ (by omega)) (h4_5 _ (by omega)) (q_far t hp _ _ (by omega)) (h3_4 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h4_4 _ (by omega)) (q_far t hp _ _ (by omega)) (h3_3 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide

/-- The tip at `t ≡ 6` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip6 (t : ℕ) (hp : 1 ≤ t) (H : Tip6 t) : Tip7 (t + 1) := by
  unfold Tip6 at H
  unfold Tip7
  obtain ⟨h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_6, h3_5, h3_4, h3_3, h4_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    rw [q_loc1 t x _ _ _ _ _ (h1_7 _ (by omega)) (h1_8 _ (by omega)) (h1_6 _ (by omega)) (h0_7 _ (by omega)) (h2_7 _ (by omega))]
    decide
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
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_0 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_6 _ (by omega)) (h2_7 _ (by omega)) (h2_5 _ (by omega)) (h1_6 _ (by omega)) (h3_6 _ (by omega))]
    decide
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
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_5 _ (by omega)) (h3_6 _ (by omega)) (h3_4 _ (by omega)) (h2_5 _ (by omega)) (h4_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_4 _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_3 _ (by omega)) (h3_4 _ (by omega)) (q_far t hp _ _ (by omega)) (h2_3 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h3_3 _ (by omega)) (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (h4_4 _ (by omega)) (h4_5 _ (by omega)) (q_far t hp _ _ (by omega)) (h3_4 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h4_4 _ (by omega)) (q_far t hp _ _ (by omega)) (h3_3 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide

/-- The tip at `t ≡ 7` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip7 (t : ℕ) (hp : 1 ≤ t) (H : Tip7 t) : Tip0 (t + 1) := by
  unfold Tip7 at H
  unfold Tip0
  obtain ⟨h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_6, h3_5, h3_4, h3_3, h4_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    rw [q_loc1 t x _ _ _ _ _ (h1_7 _ (by omega)) (h1_8 _ (by omega)) (h1_6 _ (by omega)) (h0_7 _ (by omega)) (h2_7 _ (by omega))]
    decide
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
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega)) (h0_0 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_6 _ (by omega)) (h2_7 _ (by omega)) (h2_5 _ (by omega)) (h1_6 _ (by omega)) (h3_6 _ (by omega))]
    decide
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
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega)) (h1_1 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_5 _ (by omega)) (h3_6 _ (by omega)) (h3_4 _ (by omega)) (h2_5 _ (by omega)) (h4_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_4 _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_3 _ (by omega)) (h3_4 _ (by omega)) (q_far t hp _ _ (by omega)) (h2_3 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h3_3 _ (by omega)) (q_far t hp _ _ (by omega)) (h2_2 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (h4_4 _ (by omega)) (h4_5 _ (by omega)) (q_far t hp _ _ (by omega)) (h3_4 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_far t hp _ _ (by omega)) (h4_4 _ (by omega)) (q_far t hp _ _ (by omega)) (h3_3 _ (by omega)) (q_far t hp _ _ (by omega))]
    decide

/-- The axis behind the tip stays ON: an ON cell whose two horizontal neighbours are ON stays ON,
because its two vertical neighbours are equal. -/
lemma q_inner0 (t : ℕ) (hT : 10 ≤ t)
    (h0_9 : ∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true)
    (h0_8 : ∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true)
    (hI : AxIn t) : AxIn (t + 1) := by
  intro x hx0 hx
  have hl0 : ∀ z : ℤ, z = 1 → state t z 0 = true → state t (0 - 1) 0 = true := by
    intro z hz hv
    subst hz
    have e : state t (0 - 1) 0 = state t 1 0 := by
      rw [show (0 : ℤ) - 1 = -1 by norm_num]
      exact q_symX t 1 0
    rw [e]
    exact hv
  rcases (by omega : x + 11 ≤ (t : ℤ) ∨ x = (t : ℤ) - 10 ∨ x = (t : ℤ) - 9) with h | h | h
  · have hc : state t x 0 = true := hI x hx0 (by omega)
    have hr : state t (x + 1) 0 = true := hI (x + 1) (by omega) (by omega)
    have hl : state t (x - 1) 0 = true := by
      rcases (by omega : x = 0 ∨ 1 ≤ x) with h1 | h1
      · subst h1
        exact hl0 1 rfl (hI 1 (by omega) (by omega))
      · exact hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = true := hI x hx0 (by omega)
    have hr : state t (x + 1) 0 = true := h0_9 (x + 1) (by omega)
    have hl : state t (x - 1) 0 = true := by
      rcases (by omega : x = 0 ∨ 1 ≤ x) with h1 | h1
      · subst h1
        exact hl0 1 rfl (h0_9 1 (by omega))
      · exact hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = true := h0_9 x (by omega)
    have hr : state t (x + 1) 0 = true := h0_8 (x + 1) (by omega)
    have hl : state t (x - 1) 0 = true := hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide

lemma q_full0 (t : ℕ) (hT : 10 ≤ t) (H : Tip0 t ∧ AxIn t) :
    Tip1 (t + 1) ∧ AxIn (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip0 t (by omega) H, ?_⟩
  unfold Tip0 at H
  obtain ⟨h0_9, h0_8, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  exact q_inner0 t hT h0_9 h0_8 hI

/-- The axis behind the tip stays ON: an ON cell whose two horizontal neighbours are ON stays ON,
because its two vertical neighbours are equal. -/
lemma q_inner1 (t : ℕ) (hT : 10 ≤ t)
    (h0_9 : ∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true)
    (h0_8 : ∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true)
    (hI : AxIn t) : AxIn (t + 1) := by
  intro x hx0 hx
  have hl0 : ∀ z : ℤ, z = 1 → state t z 0 = true → state t (0 - 1) 0 = true := by
    intro z hz hv
    subst hz
    have e : state t (0 - 1) 0 = state t 1 0 := by
      rw [show (0 : ℤ) - 1 = -1 by norm_num]
      exact q_symX t 1 0
    rw [e]
    exact hv
  rcases (by omega : x + 11 ≤ (t : ℤ) ∨ x = (t : ℤ) - 10 ∨ x = (t : ℤ) - 9) with h | h | h
  · have hc : state t x 0 = true := hI x hx0 (by omega)
    have hr : state t (x + 1) 0 = true := hI (x + 1) (by omega) (by omega)
    have hl : state t (x - 1) 0 = true := by
      rcases (by omega : x = 0 ∨ 1 ≤ x) with h1 | h1
      · subst h1
        exact hl0 1 rfl (hI 1 (by omega) (by omega))
      · exact hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = true := hI x hx0 (by omega)
    have hr : state t (x + 1) 0 = true := h0_9 (x + 1) (by omega)
    have hl : state t (x - 1) 0 = true := by
      rcases (by omega : x = 0 ∨ 1 ≤ x) with h1 | h1
      · subst h1
        exact hl0 1 rfl (h0_9 1 (by omega))
      · exact hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = true := h0_9 x (by omega)
    have hr : state t (x + 1) 0 = true := h0_8 (x + 1) (by omega)
    have hl : state t (x - 1) 0 = true := hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide

lemma q_full1 (t : ℕ) (hT : 10 ≤ t) (H : Tip1 t ∧ AxIn t) :
    Tip2 (t + 1) ∧ AxIn (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip1 t (by omega) H, ?_⟩
  unfold Tip1 at H
  obtain ⟨h0_9, h0_8, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  exact q_inner1 t hT h0_9 h0_8 hI

/-- The axis behind the tip stays ON: an ON cell whose two horizontal neighbours are ON stays ON,
because its two vertical neighbours are equal. -/
lemma q_inner2 (t : ℕ) (hT : 10 ≤ t)
    (h0_9 : ∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true)
    (h0_8 : ∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true)
    (hI : AxIn t) : AxIn (t + 1) := by
  intro x hx0 hx
  have hl0 : ∀ z : ℤ, z = 1 → state t z 0 = true → state t (0 - 1) 0 = true := by
    intro z hz hv
    subst hz
    have e : state t (0 - 1) 0 = state t 1 0 := by
      rw [show (0 : ℤ) - 1 = -1 by norm_num]
      exact q_symX t 1 0
    rw [e]
    exact hv
  rcases (by omega : x + 11 ≤ (t : ℤ) ∨ x = (t : ℤ) - 10 ∨ x = (t : ℤ) - 9) with h | h | h
  · have hc : state t x 0 = true := hI x hx0 (by omega)
    have hr : state t (x + 1) 0 = true := hI (x + 1) (by omega) (by omega)
    have hl : state t (x - 1) 0 = true := by
      rcases (by omega : x = 0 ∨ 1 ≤ x) with h1 | h1
      · subst h1
        exact hl0 1 rfl (hI 1 (by omega) (by omega))
      · exact hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = true := hI x hx0 (by omega)
    have hr : state t (x + 1) 0 = true := h0_9 (x + 1) (by omega)
    have hl : state t (x - 1) 0 = true := by
      rcases (by omega : x = 0 ∨ 1 ≤ x) with h1 | h1
      · subst h1
        exact hl0 1 rfl (h0_9 1 (by omega))
      · exact hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = true := h0_9 x (by omega)
    have hr : state t (x + 1) 0 = true := h0_8 (x + 1) (by omega)
    have hl : state t (x - 1) 0 = true := hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide

lemma q_full2 (t : ℕ) (hT : 10 ≤ t) (H : Tip2 t ∧ AxIn t) :
    Tip3 (t + 1) ∧ AxIn (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip2 t (by omega) H, ?_⟩
  unfold Tip2 at H
  obtain ⟨h0_9, h0_8, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  exact q_inner2 t hT h0_9 h0_8 hI

/-- The axis behind the tip stays ON: an ON cell whose two horizontal neighbours are ON stays ON,
because its two vertical neighbours are equal. -/
lemma q_inner3 (t : ℕ) (hT : 10 ≤ t)
    (h0_9 : ∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true)
    (h0_8 : ∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true)
    (hI : AxIn t) : AxIn (t + 1) := by
  intro x hx0 hx
  have hl0 : ∀ z : ℤ, z = 1 → state t z 0 = true → state t (0 - 1) 0 = true := by
    intro z hz hv
    subst hz
    have e : state t (0 - 1) 0 = state t 1 0 := by
      rw [show (0 : ℤ) - 1 = -1 by norm_num]
      exact q_symX t 1 0
    rw [e]
    exact hv
  rcases (by omega : x + 11 ≤ (t : ℤ) ∨ x = (t : ℤ) - 10 ∨ x = (t : ℤ) - 9) with h | h | h
  · have hc : state t x 0 = true := hI x hx0 (by omega)
    have hr : state t (x + 1) 0 = true := hI (x + 1) (by omega) (by omega)
    have hl : state t (x - 1) 0 = true := by
      rcases (by omega : x = 0 ∨ 1 ≤ x) with h1 | h1
      · subst h1
        exact hl0 1 rfl (hI 1 (by omega) (by omega))
      · exact hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = true := hI x hx0 (by omega)
    have hr : state t (x + 1) 0 = true := h0_9 (x + 1) (by omega)
    have hl : state t (x - 1) 0 = true := by
      rcases (by omega : x = 0 ∨ 1 ≤ x) with h1 | h1
      · subst h1
        exact hl0 1 rfl (h0_9 1 (by omega))
      · exact hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = true := h0_9 x (by omega)
    have hr : state t (x + 1) 0 = true := h0_8 (x + 1) (by omega)
    have hl : state t (x - 1) 0 = true := hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide

lemma q_full3 (t : ℕ) (hT : 10 ≤ t) (H : Tip3 t ∧ AxIn t) :
    Tip4 (t + 1) ∧ AxIn (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip3 t (by omega) H, ?_⟩
  unfold Tip3 at H
  obtain ⟨h0_9, h0_8, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  exact q_inner3 t hT h0_9 h0_8 hI

/-- The axis behind the tip stays ON: an ON cell whose two horizontal neighbours are ON stays ON,
because its two vertical neighbours are equal. -/
lemma q_inner4 (t : ℕ) (hT : 10 ≤ t)
    (h0_9 : ∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true)
    (h0_8 : ∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true)
    (hI : AxIn t) : AxIn (t + 1) := by
  intro x hx0 hx
  have hl0 : ∀ z : ℤ, z = 1 → state t z 0 = true → state t (0 - 1) 0 = true := by
    intro z hz hv
    subst hz
    have e : state t (0 - 1) 0 = state t 1 0 := by
      rw [show (0 : ℤ) - 1 = -1 by norm_num]
      exact q_symX t 1 0
    rw [e]
    exact hv
  rcases (by omega : x + 11 ≤ (t : ℤ) ∨ x = (t : ℤ) - 10 ∨ x = (t : ℤ) - 9) with h | h | h
  · have hc : state t x 0 = true := hI x hx0 (by omega)
    have hr : state t (x + 1) 0 = true := hI (x + 1) (by omega) (by omega)
    have hl : state t (x - 1) 0 = true := by
      rcases (by omega : x = 0 ∨ 1 ≤ x) with h1 | h1
      · subst h1
        exact hl0 1 rfl (hI 1 (by omega) (by omega))
      · exact hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = true := hI x hx0 (by omega)
    have hr : state t (x + 1) 0 = true := h0_9 (x + 1) (by omega)
    have hl : state t (x - 1) 0 = true := by
      rcases (by omega : x = 0 ∨ 1 ≤ x) with h1 | h1
      · subst h1
        exact hl0 1 rfl (h0_9 1 (by omega))
      · exact hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = true := h0_9 x (by omega)
    have hr : state t (x + 1) 0 = true := h0_8 (x + 1) (by omega)
    have hl : state t (x - 1) 0 = true := hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide

lemma q_full4 (t : ℕ) (hT : 10 ≤ t) (H : Tip4 t ∧ AxIn t) :
    Tip5 (t + 1) ∧ AxIn (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip4 t (by omega) H, ?_⟩
  unfold Tip4 at H
  obtain ⟨h0_9, h0_8, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  exact q_inner4 t hT h0_9 h0_8 hI

/-- The axis behind the tip stays ON: an ON cell whose two horizontal neighbours are ON stays ON,
because its two vertical neighbours are equal. -/
lemma q_inner5 (t : ℕ) (hT : 10 ≤ t)
    (h0_9 : ∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true)
    (h0_8 : ∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true)
    (hI : AxIn t) : AxIn (t + 1) := by
  intro x hx0 hx
  have hl0 : ∀ z : ℤ, z = 1 → state t z 0 = true → state t (0 - 1) 0 = true := by
    intro z hz hv
    subst hz
    have e : state t (0 - 1) 0 = state t 1 0 := by
      rw [show (0 : ℤ) - 1 = -1 by norm_num]
      exact q_symX t 1 0
    rw [e]
    exact hv
  rcases (by omega : x + 11 ≤ (t : ℤ) ∨ x = (t : ℤ) - 10 ∨ x = (t : ℤ) - 9) with h | h | h
  · have hc : state t x 0 = true := hI x hx0 (by omega)
    have hr : state t (x + 1) 0 = true := hI (x + 1) (by omega) (by omega)
    have hl : state t (x - 1) 0 = true := by
      rcases (by omega : x = 0 ∨ 1 ≤ x) with h1 | h1
      · subst h1
        exact hl0 1 rfl (hI 1 (by omega) (by omega))
      · exact hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = true := hI x hx0 (by omega)
    have hr : state t (x + 1) 0 = true := h0_9 (x + 1) (by omega)
    have hl : state t (x - 1) 0 = true := by
      rcases (by omega : x = 0 ∨ 1 ≤ x) with h1 | h1
      · subst h1
        exact hl0 1 rfl (h0_9 1 (by omega))
      · exact hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = true := h0_9 x (by omega)
    have hr : state t (x + 1) 0 = true := h0_8 (x + 1) (by omega)
    have hl : state t (x - 1) 0 = true := hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide

lemma q_full5 (t : ℕ) (hT : 10 ≤ t) (H : Tip5 t ∧ AxIn t) :
    Tip6 (t + 1) ∧ AxIn (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip5 t (by omega) H, ?_⟩
  unfold Tip5 at H
  obtain ⟨h0_9, h0_8, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  exact q_inner5 t hT h0_9 h0_8 hI

/-- The axis behind the tip stays ON: an ON cell whose two horizontal neighbours are ON stays ON,
because its two vertical neighbours are equal. -/
lemma q_inner6 (t : ℕ) (hT : 10 ≤ t)
    (h0_9 : ∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true)
    (h0_8 : ∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true)
    (hI : AxIn t) : AxIn (t + 1) := by
  intro x hx0 hx
  have hl0 : ∀ z : ℤ, z = 1 → state t z 0 = true → state t (0 - 1) 0 = true := by
    intro z hz hv
    subst hz
    have e : state t (0 - 1) 0 = state t 1 0 := by
      rw [show (0 : ℤ) - 1 = -1 by norm_num]
      exact q_symX t 1 0
    rw [e]
    exact hv
  rcases (by omega : x + 11 ≤ (t : ℤ) ∨ x = (t : ℤ) - 10 ∨ x = (t : ℤ) - 9) with h | h | h
  · have hc : state t x 0 = true := hI x hx0 (by omega)
    have hr : state t (x + 1) 0 = true := hI (x + 1) (by omega) (by omega)
    have hl : state t (x - 1) 0 = true := by
      rcases (by omega : x = 0 ∨ 1 ≤ x) with h1 | h1
      · subst h1
        exact hl0 1 rfl (hI 1 (by omega) (by omega))
      · exact hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = true := hI x hx0 (by omega)
    have hr : state t (x + 1) 0 = true := h0_9 (x + 1) (by omega)
    have hl : state t (x - 1) 0 = true := by
      rcases (by omega : x = 0 ∨ 1 ≤ x) with h1 | h1
      · subst h1
        exact hl0 1 rfl (h0_9 1 (by omega))
      · exact hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = true := h0_9 x (by omega)
    have hr : state t (x + 1) 0 = true := h0_8 (x + 1) (by omega)
    have hl : state t (x - 1) 0 = true := hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide

lemma q_full6 (t : ℕ) (hT : 10 ≤ t) (H : Tip6 t ∧ AxIn t) :
    Tip7 (t + 1) ∧ AxIn (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip6 t (by omega) H, ?_⟩
  unfold Tip6 at H
  obtain ⟨h0_9, h0_8, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  exact q_inner6 t hT h0_9 h0_8 hI

/-- The axis behind the tip stays ON: an ON cell whose two horizontal neighbours are ON stays ON,
because its two vertical neighbours are equal. -/
lemma q_inner7 (t : ℕ) (hT : 10 ≤ t)
    (h0_9 : ∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true)
    (h0_8 : ∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true)
    (hI : AxIn t) : AxIn (t + 1) := by
  intro x hx0 hx
  have hl0 : ∀ z : ℤ, z = 1 → state t z 0 = true → state t (0 - 1) 0 = true := by
    intro z hz hv
    subst hz
    have e : state t (0 - 1) 0 = state t 1 0 := by
      rw [show (0 : ℤ) - 1 = -1 by norm_num]
      exact q_symX t 1 0
    rw [e]
    exact hv
  rcases (by omega : x + 11 ≤ (t : ℤ) ∨ x = (t : ℤ) - 10 ∨ x = (t : ℤ) - 9) with h | h | h
  · have hc : state t x 0 = true := hI x hx0 (by omega)
    have hr : state t (x + 1) 0 = true := hI (x + 1) (by omega) (by omega)
    have hl : state t (x - 1) 0 = true := by
      rcases (by omega : x = 0 ∨ 1 ≤ x) with h1 | h1
      · subst h1
        exact hl0 1 rfl (hI 1 (by omega) (by omega))
      · exact hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = true := hI x hx0 (by omega)
    have hr : state t (x + 1) 0 = true := h0_9 (x + 1) (by omega)
    have hl : state t (x - 1) 0 = true := by
      rcases (by omega : x = 0 ∨ 1 ≤ x) with h1 | h1
      · subst h1
        exact hl0 1 rfl (h0_9 1 (by omega))
      · exact hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide
  · have hc : state t x 0 = true := h0_9 x (by omega)
    have hr : state t (x + 1) 0 = true := h0_8 (x + 1) (by omega)
    have hl : state t (x - 1) 0 = true := hI (x - 1) (by omega) (by omega)
    rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
    generalize state t x 1 = u
    cases u <;> decide

lemma q_full7 (t : ℕ) (hT : 10 ≤ t) (H : Tip7 t ∧ AxIn t) :
    Tip0 (t + 1) ∧ AxIn (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip7 t (by omega) H, ?_⟩
  unfold Tip7 at H
  obtain ⟨h0_9, h0_8, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  exact q_inner7 t hT h0_9 h0_8 hI

/-- Cells known at time 4; `k:v` stands for the cell `(t - k, y)`. row 0: 8:ON, 7:OFF, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:OFF, 0:ON; row 1: 7:ON, 6:OFF, 5:ON, 4:ON, 3:ON, 2:OFF, 1:ON; row 2: 6:ON, 5:OFF, 4:ON, 3:OFF, 2:ON; row 3: 5:ON, 4:OFF, 3:ON; row 4: 4:ON. -/
def E4 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- Cells known at time 5; `k:v` stands for the cell `(t - k, y)`. row 0: 10:ON, 9:OFF, 8:ON, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:OFF, 0:ON; row 1: 9:ON, 8:ON, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:ON; row 2: 8:ON, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON; row 3: 7:ON, 6:ON, 5:ON, 4:ON, 3:ON; row 4: 6:ON, 5:OFF, 4:ON; row 5: 5:ON. -/
def E5 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 5 = true)

/-- Cells known at time 6; `k:v` stands for the cell `(t - k, y)`. row 0: 10:ON, 9:OFF, 8:ON, 7:ON, 6:ON, 5:ON, 4:ON, 3:OFF, 2:ON, 1:OFF, 0:ON; row 1: 9:ON, 8:ON, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:OFF, 1:ON; row 2: 8:ON, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON; row 3: 7:ON, 6:OFF, 5:ON, 4:ON, 3:ON; row 4: 6:ON, 5:OFF, 4:ON. -/
def E6 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- Cells known at time 7; `k:v` stands for the cell `(t - k, y)`. row 0: 10:ON, 9:OFF, 8:ON, 7:ON, 6:ON, 5:OFF, 4:ON, 3:OFF, 2:ON, 1:OFF, 0:ON; row 1: 9:ON, 8:ON, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:ON; row 2: 8:ON, 7:OFF, 6:ON, 5:ON, 4:ON, 3:OFF, 2:ON; row 3: 7:ON, 6:ON, 5:ON, 4:ON, 3:ON; row 4: 5:OFF, 4:ON. -/
def E7 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- Cells known at time 8; `k:v` stands for the cell `(t - k, y)`. row 0: 10:ON, 9:OFF, 8:ON, 7:OFF, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:OFF, 0:ON; row 1: 9:ON, 8:OFF, 7:ON, 6:OFF, 5:ON, 4:ON, 3:ON, 2:OFF, 1:ON; row 2: 8:ON, 7:OFF, 6:ON, 5:OFF, 4:ON, 3:OFF, 2:ON; row 3: 6:OFF, 5:ON, 4:OFF, 3:ON; row 4: 5:OFF, 4:ON. -/
def E8 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- Cells known at time 9; `k:v` stands for the cell `(t - k, y)`. row 0: 10:ON, 9:OFF, 8:ON, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:OFF, 0:ON; row 1: 9:ON, 8:OFF, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:ON; row 2: 7:OFF, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON; row 3: 6:OFF, 5:ON, 4:ON, 3:ON; row 4: 5:ON, 4:ON. -/
def E9 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- Cells known at time 10; `k:v` stands for the cell `(t - k, y)`. row 0: 10:ON, 9:ON, 8:ON, 7:ON, 6:ON, 5:ON, 4:ON, 3:OFF, 2:ON, 1:OFF, 0:ON; row 1: 8:ON, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:OFF, 1:ON; row 2: 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON; row 3: 6:OFF, 5:ON, 4:ON, 3:ON; row 4: 5:ON, 4:ON. -/
def E10 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = true)

/-- The cells at time 4, computed from the definition. -/
lemma q_b4_h0_8 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 8 → state 4 x 0 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_7 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 7 → state 4 x 0 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_6 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 6 → state 4 x 0 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_5 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 5 → state 4 x 0 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_4 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 4 → state 4 x 0 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_3 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 3 → state 4 x 0 = true := by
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
lemma q_b4_h1_7 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 7 → state 4 x 1 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h1_6 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 6 → state 4 x 1 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h1_5 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 5 → state 4 x 1 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h1_4 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 4 → state 4 x 1 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h1_3 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 3 → state 4 x 1 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h1_2 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 2 → state 4 x 1 = false := by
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
lemma q_b4_h2_5 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 5 → state 4 x 2 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h2_4 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 4 → state 4 x 2 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h2_3 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 3 → state 4 x 2 = false := by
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
lemma q_b4_h3_4 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 4 → state 4 x 3 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h3_3 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 3 → state 4 x 3 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h4_4 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 4 → state 4 x 4 = true := by
  intro x hx
  subst hx
  decide

lemma q_E4 : E4 4 := by
  unfold E4
  exact ⟨q_b4_h0_8, q_b4_h0_7, q_b4_h0_6, q_b4_h0_5, q_b4_h0_4, q_b4_h0_3, q_b4_h0_2, q_b4_h0_1, q_b4_h0_0, q_b4_h1_7, q_b4_h1_6, q_b4_h1_5, q_b4_h1_4, q_b4_h1_3, q_b4_h1_2, q_b4_h1_1, q_b4_h2_6, q_b4_h2_5, q_b4_h2_4, q_b4_h2_3, q_b4_h2_2, q_b4_h3_5, q_b4_h3_4, q_b4_h3_3, q_b4_h4_4⟩

lemma q_e4 (t : ℕ) (ht : t = 4) (H : E4 t) : E5 (t + 1) := by
  unfold E4 at H
  unfold E5
  obtain ⟨h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_6, h2_5, h2_4, h2_3, h2_2, h3_5, h3_4, h3_3, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h0_8 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_8 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h0_7 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_7 _ (by omega)) (h0_8 _ (by omega)) (h0_6 _ (by omega)) (h1_7 _ (by omega))]
    decide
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h0_0 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h1_7 _ (by omega)) (h0_8 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_7 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h1_6 _ (by omega)) (h0_7 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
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
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h0_1 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h1_1 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h0_0 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h2_6 _ (by omega)) (h1_7 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_6 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h2_5 _ (by omega)) (h1_6 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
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
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h1_2 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h2_2 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h1_1 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h3_5 _ (by omega)) (h2_6 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_5 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h3_4 _ (by omega)) (h2_5 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_4 _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_3 _ (by omega)) (h3_4 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h2_3 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h3_3 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h2_2 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h4_4 _ (by omega)) (h3_5 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (h4_4 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h3_4 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h4_4 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h3_3 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc5 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h4_4 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide

lemma q_E5 : E5 5 := q_e4 4 rfl q_E4

lemma q_e5 (t : ℕ) (ht : t = 5) (H : E5 t) : E6 (t + 1) := by
  unfold E5 at H
  unfold E6
  obtain ⟨h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_8, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_7, h3_6, h3_5, h3_4, h3_3, h4_6, h4_5, h4_4, h5_5⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_9 _ (by omega)) (h0_10 _ (by omega)) (h0_8 _ (by omega)) (h1_9 _ (by omega))]
    decide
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h0_0 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_8 _ (by omega)) (h1_9 _ (by omega)) (h1_7 _ (by omega)) (h0_8 _ (by omega)) (h2_8 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_7 _ (by omega)) (h1_8 _ (by omega)) (h1_6 _ (by omega)) (h0_7 _ (by omega)) (h2_7 _ (by omega))]
    decide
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
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h0_1 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h1_1 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h0_0 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_7 _ (by omega)) (h2_8 _ (by omega)) (h2_6 _ (by omega)) (h1_7 _ (by omega)) (h3_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_6 _ (by omega)) (h2_7 _ (by omega)) (h2_5 _ (by omega)) (h1_6 _ (by omega)) (h3_6 _ (by omega))]
    decide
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
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h1_2 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h2_2 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h1_1 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_6 _ (by omega)) (h3_7 _ (by omega)) (h3_5 _ (by omega)) (h2_6 _ (by omega)) (h4_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_5 _ (by omega)) (h3_6 _ (by omega)) (h3_4 _ (by omega)) (h2_5 _ (by omega)) (h4_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_4 _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_3 _ (by omega)) (h3_4 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h2_3 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h3_3 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h2_2 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (h4_5 _ (by omega)) (h4_6 _ (by omega)) (h4_4 _ (by omega)) (h3_5 _ (by omega)) (h5_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (h4_4 _ (by omega)) (h4_5 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h3_4 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h4_4 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h3_3 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide

lemma q_E6 : E6 6 := q_e5 5 rfl q_E5

lemma q_e6 (t : ℕ) (ht : t = 6) (H : E6 t) : E7 (t + 1) := by
  unfold E6 at H
  unfold E7
  obtain ⟨h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_8, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_7, h3_6, h3_5, h3_4, h3_3, h4_6, h4_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_9 _ (by omega)) (h0_10 _ (by omega)) (h0_8 _ (by omega)) (h1_9 _ (by omega))]
    decide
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h0_0 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_8 _ (by omega)) (h1_9 _ (by omega)) (h1_7 _ (by omega)) (h0_8 _ (by omega)) (h2_8 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_7 _ (by omega)) (h1_8 _ (by omega)) (h1_6 _ (by omega)) (h0_7 _ (by omega)) (h2_7 _ (by omega))]
    decide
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
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h0_1 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h1_1 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h0_0 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_7 _ (by omega)) (h2_8 _ (by omega)) (h2_6 _ (by omega)) (h1_7 _ (by omega)) (h3_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_6 _ (by omega)) (h2_7 _ (by omega)) (h2_5 _ (by omega)) (h1_6 _ (by omega)) (h3_6 _ (by omega))]
    decide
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
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h1_2 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h2_2 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h1_1 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_6 _ (by omega)) (h3_7 _ (by omega)) (h3_5 _ (by omega)) (h2_6 _ (by omega)) (h4_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_5 _ (by omega)) (h3_6 _ (by omega)) (h3_4 _ (by omega)) (h2_5 _ (by omega)) (h4_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_4 _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_3 _ (by omega)) (h3_4 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h2_3 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h3_3 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h2_2 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (h4_4 _ (by omega)) (h4_5 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h3_4 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h4_4 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h3_3 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide

lemma q_E7 : E7 7 := q_e6 6 rfl q_E6

lemma q_e7 (t : ℕ) (ht : t = 7) (H : E7 t) : E8 (t + 1) := by
  unfold E7 at H
  unfold E8
  obtain ⟨h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_8, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_7, h3_6, h3_5, h3_4, h3_3, h4_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_9 _ (by omega)) (h0_10 _ (by omega)) (h0_8 _ (by omega)) (h1_9 _ (by omega))]
    decide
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h0_0 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_8 _ (by omega)) (h1_9 _ (by omega)) (h1_7 _ (by omega)) (h0_8 _ (by omega)) (h2_8 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_7 _ (by omega)) (h1_8 _ (by omega)) (h1_6 _ (by omega)) (h0_7 _ (by omega)) (h2_7 _ (by omega))]
    decide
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
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h0_1 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h1_1 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h0_0 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_7 _ (by omega)) (h2_8 _ (by omega)) (h2_6 _ (by omega)) (h1_7 _ (by omega)) (h3_7 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_6 _ (by omega)) (h2_7 _ (by omega)) (h2_5 _ (by omega)) (h1_6 _ (by omega)) (h3_6 _ (by omega))]
    decide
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
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h1_2 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h2_2 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h1_1 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_5 _ (by omega)) (h3_6 _ (by omega)) (h3_4 _ (by omega)) (h2_5 _ (by omega)) (h4_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_4 _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_3 _ (by omega)) (h3_4 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h2_3 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h3_3 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h2_2 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (h4_4 _ (by omega)) (h4_5 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h3_4 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h4_4 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h3_3 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide

lemma q_E8 : E8 8 := q_e7 7 rfl q_E7

lemma q_e8 (t : ℕ) (ht : t = 8) (H : E8 t) : E9 (t + 1) := by
  unfold E8 at H
  unfold E9
  obtain ⟨h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_8, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_6, h3_5, h3_4, h3_3, h4_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_9 _ (by omega)) (h0_10 _ (by omega)) (h0_8 _ (by omega)) (h1_9 _ (by omega))]
    decide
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h0_0 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_8 _ (by omega)) (h1_9 _ (by omega)) (h1_7 _ (by omega)) (h0_8 _ (by omega)) (h2_8 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_7 _ (by omega)) (h1_8 _ (by omega)) (h1_6 _ (by omega)) (h0_7 _ (by omega)) (h2_7 _ (by omega))]
    decide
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
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h0_1 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h1_1 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h0_0 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_6 _ (by omega)) (h2_7 _ (by omega)) (h2_5 _ (by omega)) (h1_6 _ (by omega)) (h3_6 _ (by omega))]
    decide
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
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h1_2 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h2_2 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h1_1 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_5 _ (by omega)) (h3_6 _ (by omega)) (h3_4 _ (by omega)) (h2_5 _ (by omega)) (h4_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_4 _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_3 _ (by omega)) (h3_4 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h2_3 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h3_3 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h2_2 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (h4_4 _ (by omega)) (h4_5 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h3_4 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h4_4 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h3_3 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide

lemma q_E9 : E9 9 := q_e8 8 rfl q_E8

lemma q_e9 (t : ℕ) (ht : t = 9) (H : E9 t) : E10 (t + 1) := by
  unfold E9 at H
  unfold E10
  obtain ⟨h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_6, h3_5, h3_4, h3_3, h4_5, h4_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_9 _ (by omega)) (h0_10 _ (by omega)) (h0_8 _ (by omega)) (h1_9 _ (by omega))]
    decide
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
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h0_0 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_7 _ (by omega)) (h1_8 _ (by omega)) (h1_6 _ (by omega)) (h0_7 _ (by omega)) (h2_7 _ (by omega))]
    decide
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
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h0_1 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h1_1 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h0_0 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_6 _ (by omega)) (h2_7 _ (by omega)) (h2_5 _ (by omega)) (h1_6 _ (by omega)) (h3_6 _ (by omega))]
    decide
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
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h1_2 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h2_2 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h1_1 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_5 _ (by omega)) (h3_6 _ (by omega)) (h3_4 _ (by omega)) (h2_5 _ (by omega)) (h4_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_4 _ (by omega)) (h3_5 _ (by omega)) (h3_3 _ (by omega)) (h2_4 _ (by omega)) (h4_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_3 _ (by omega)) (h3_4 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h2_3 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h3_3 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h2_2 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (h4_4 _ (by omega)) (h4_5 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h3_4 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc4 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h4_4 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h3_3 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide

lemma q_E10 : E10 10 := q_e9 9 rfl q_E9

/-- The invariant at time 10. -/
lemma q_base10 : Tip2 10 ∧ AxIn 10 := by
  have H := q_E10
  unfold E10 at H
  obtain ⟨h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_6, h3_5, h3_4, h3_3, h4_5, h4_4⟩ := H
  refine ⟨?_, ?_⟩
  · unfold Tip2
    exact ⟨h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_6, h3_5, h3_4, h3_3, h4_5, h4_4⟩
  · intro x h0 h7
    exact h0_10 x (by omega)

/-- The invariant holds from time 10 on. -/
lemma q_inv (j : ℕ) : (Tip2 (8 * j + 10) ∧ AxIn (8 * j + 10)) ∧
    (Tip3 (8 * j + 11) ∧ AxIn (8 * j + 11)) ∧
    (Tip4 (8 * j + 12) ∧ AxIn (8 * j + 12)) ∧
    (Tip5 (8 * j + 13) ∧ AxIn (8 * j + 13)) ∧
    (Tip6 (8 * j + 14) ∧ AxIn (8 * j + 14)) ∧
    (Tip7 (8 * j + 15) ∧ AxIn (8 * j + 15)) ∧
    (Tip0 (8 * j + 16) ∧ AxIn (8 * j + 16)) ∧
    (Tip1 (8 * j + 17) ∧ AxIn (8 * j + 17)) := by
  induction j with
  | zero =>
    have A0 : Tip2 10 ∧ AxIn 10 := q_base10
    have A1 : Tip3 11 ∧ AxIn 11 := q_full2 10 (by norm_num) A0
    have A2 : Tip4 12 ∧ AxIn 12 := q_full3 11 (by norm_num) A1
    have A3 : Tip5 13 ∧ AxIn 13 := q_full4 12 (by norm_num) A2
    have A4 : Tip6 14 ∧ AxIn 14 := q_full5 13 (by norm_num) A3
    have A5 : Tip7 15 ∧ AxIn 15 := q_full6 14 (by norm_num) A4
    have A6 : Tip0 16 ∧ AxIn 16 := q_full7 15 (by norm_num) A5
    have A7 : Tip1 17 ∧ AxIn 17 := q_full0 16 (by norm_num) A6
    exact ⟨A0, A1, A2, A3, A4, A5, A6, A7⟩
  | succ j ih =>
    have A0 := q_full1 _ (by omega) ih.2.2.2.2.2.2.2
    have A1 := q_full2 _ (by omega) A0
    have A2 := q_full3 _ (by omega) A1
    have A3 := q_full4 _ (by omega) A2
    have A4 := q_full5 _ (by omega) A3
    have A5 := q_full6 _ (by omega) A4
    have A6 := q_full7 _ (by omega) A5
    have A7 := q_full0 _ (by omega) A6
    have e0 : 8 * (j + 1) + 10 = 8 * j + 17 + 1 := by ring
    have e1 : 8 * (j + 1) + 11 = 8 * j + 17 + 1 + 1 := by ring
    have e2 : 8 * (j + 1) + 12 = 8 * j + 17 + 1 + 1 + 1 := by ring
    have e3 : 8 * (j + 1) + 13 = 8 * j + 17 + 1 + 1 + 1 + 1 := by ring
    have e4 : 8 * (j + 1) + 14 = 8 * j + 17 + 1 + 1 + 1 + 1 + 1 := by ring
    have e5 : 8 * (j + 1) + 15 = 8 * j + 17 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    have e6 : 8 * (j + 1) + 16 = 8 * j + 17 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    have e7 : 8 * (j + 1) + 17 = 8 * j + 17 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
    exact ⟨A0, A1, A2, A3, A4, A5, A6, A7⟩

/-- The axis `[0, t]` at times `t ≡ 0 (mod 4)`, `t ≥ 10`: the cells `t - k` for `k` in [1, 7] are OFF, all the others are ON. -/
def Ax0 (t : ℕ) : Prop :=
  (∀ x : ℤ, 0 ≤ x → x ≤ (t : ℤ) → x ≠ (t : ℤ) - 1 → x ≠ (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false)

/-- The axis `[0, t]` at times `t ≡ 1 (mod 4)`, `t ≥ 10`: the cells `t - k` for `k` in [1] are OFF, all the others are ON. -/
def Ax1 (t : ℕ) : Prop :=
  (∀ x : ℤ, 0 ≤ x → x ≤ (t : ℤ) → x ≠ (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false)

/-- The axis `[0, t]` at times `t ≡ 2 (mod 4)`, `t ≥ 10`: the cells `t - k` for `k` in [1, 3] are OFF, all the others are ON. -/
def Ax2 (t : ℕ) : Prop :=
  (∀ x : ℤ, 0 ≤ x → x ≤ (t : ℤ) → x ≠ (t : ℤ) - 1 → x ≠ (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false)

/-- The axis `[0, t]` at times `t ≡ 3 (mod 4)`, `t ≥ 10`: the cells `t - k` for `k` in [1, 3, 5] are OFF, all the others are ON. -/
def Ax3 (t : ℕ) : Prop :=
  (∀ x : ℤ, 0 ≤ x → x ≤ (t : ℤ) → x ≠ (t : ℤ) - 1 → x ≠ (t : ℤ) - 3 → x ≠ (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false)

lemma q_ax0 (t : ℕ) (H : Tip0 t ∧ AxIn t) : Ax0 t := by
  obtain ⟨H, hI⟩ := H
  unfold Tip0 at H
  obtain ⟨h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold Ax0
  refine ⟨?_, h0_1, h0_7⟩
  intro x h0 h1 hne1 hne7
  rcases (by omega : x + 10 ≤ (t : ℤ) ∨ x = (t : ℤ) - 9 ∨ x = (t : ℤ) - 8 ∨ x = (t : ℤ) - 6 ∨ x = (t : ℤ) - 5 ∨ x = (t : ℤ) - 4 ∨ x = (t : ℤ) - 3 ∨ x = (t : ℤ) - 2 ∨ x = (t : ℤ) - 0) with h | h | h | h | h | h | h | h | h
  · exact hI x h0 h
  · exact h0_9 x h
  · exact h0_8 x h
  · exact h0_6 x h
  · exact h0_5 x h
  · exact h0_4 x h
  · exact h0_3 x h
  · exact h0_2 x h
  · exact h0_0 x h

lemma q_ax1 (t : ℕ) (H : Tip1 t ∧ AxIn t) : Ax1 t := by
  obtain ⟨H, hI⟩ := H
  unfold Tip1 at H
  obtain ⟨h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold Ax1
  refine ⟨?_, h0_1⟩
  intro x h0 h1 hne1
  rcases (by omega : x + 10 ≤ (t : ℤ) ∨ x = (t : ℤ) - 9 ∨ x = (t : ℤ) - 8 ∨ x = (t : ℤ) - 7 ∨ x = (t : ℤ) - 6 ∨ x = (t : ℤ) - 5 ∨ x = (t : ℤ) - 4 ∨ x = (t : ℤ) - 3 ∨ x = (t : ℤ) - 2 ∨ x = (t : ℤ) - 0) with h | h | h | h | h | h | h | h | h | h
  · exact hI x h0 h
  · exact h0_9 x h
  · exact h0_8 x h
  · exact h0_7 x h
  · exact h0_6 x h
  · exact h0_5 x h
  · exact h0_4 x h
  · exact h0_3 x h
  · exact h0_2 x h
  · exact h0_0 x h

lemma q_ax2 (t : ℕ) (H : Tip2 t ∧ AxIn t) : Ax2 t := by
  obtain ⟨H, hI⟩ := H
  unfold Tip2 at H
  obtain ⟨h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold Ax2
  refine ⟨?_, h0_1, h0_3⟩
  intro x h0 h1 hne1 hne3
  rcases (by omega : x + 10 ≤ (t : ℤ) ∨ x = (t : ℤ) - 9 ∨ x = (t : ℤ) - 8 ∨ x = (t : ℤ) - 7 ∨ x = (t : ℤ) - 6 ∨ x = (t : ℤ) - 5 ∨ x = (t : ℤ) - 4 ∨ x = (t : ℤ) - 2 ∨ x = (t : ℤ) - 0) with h | h | h | h | h | h | h | h | h
  · exact hI x h0 h
  · exact h0_9 x h
  · exact h0_8 x h
  · exact h0_7 x h
  · exact h0_6 x h
  · exact h0_5 x h
  · exact h0_4 x h
  · exact h0_2 x h
  · exact h0_0 x h

lemma q_ax3 (t : ℕ) (H : Tip3 t ∧ AxIn t) : Ax3 t := by
  obtain ⟨H, hI⟩ := H
  unfold Tip3 at H
  obtain ⟨h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold Ax3
  refine ⟨?_, h0_1, h0_3, h0_5⟩
  intro x h0 h1 hne1 hne3 hne5
  rcases (by omega : x + 10 ≤ (t : ℤ) ∨ x = (t : ℤ) - 9 ∨ x = (t : ℤ) - 8 ∨ x = (t : ℤ) - 7 ∨ x = (t : ℤ) - 6 ∨ x = (t : ℤ) - 4 ∨ x = (t : ℤ) - 2 ∨ x = (t : ℤ) - 0) with h | h | h | h | h | h | h | h
  · exact hI x h0 h
  · exact h0_9 x h
  · exact h0_8 x h
  · exact h0_7 x h
  · exact h0_6 x h
  · exact h0_4 x h
  · exact h0_2 x h
  · exact h0_0 x h

lemma q_ax4 (t : ℕ) (H : Tip4 t ∧ AxIn t) : Ax0 t := by
  obtain ⟨H, hI⟩ := H
  unfold Tip4 at H
  obtain ⟨h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold Ax0
  refine ⟨?_, h0_1, h0_7⟩
  intro x h0 h1 hne1 hne7
  rcases (by omega : x + 10 ≤ (t : ℤ) ∨ x = (t : ℤ) - 9 ∨ x = (t : ℤ) - 8 ∨ x = (t : ℤ) - 6 ∨ x = (t : ℤ) - 5 ∨ x = (t : ℤ) - 4 ∨ x = (t : ℤ) - 3 ∨ x = (t : ℤ) - 2 ∨ x = (t : ℤ) - 0) with h | h | h | h | h | h | h | h | h
  · exact hI x h0 h
  · exact h0_9 x h
  · exact h0_8 x h
  · exact h0_6 x h
  · exact h0_5 x h
  · exact h0_4 x h
  · exact h0_3 x h
  · exact h0_2 x h
  · exact h0_0 x h

lemma q_ax5 (t : ℕ) (H : Tip5 t ∧ AxIn t) : Ax1 t := by
  obtain ⟨H, hI⟩ := H
  unfold Tip5 at H
  obtain ⟨h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold Ax1
  refine ⟨?_, h0_1⟩
  intro x h0 h1 hne1
  rcases (by omega : x + 10 ≤ (t : ℤ) ∨ x = (t : ℤ) - 9 ∨ x = (t : ℤ) - 8 ∨ x = (t : ℤ) - 7 ∨ x = (t : ℤ) - 6 ∨ x = (t : ℤ) - 5 ∨ x = (t : ℤ) - 4 ∨ x = (t : ℤ) - 3 ∨ x = (t : ℤ) - 2 ∨ x = (t : ℤ) - 0) with h | h | h | h | h | h | h | h | h | h
  · exact hI x h0 h
  · exact h0_9 x h
  · exact h0_8 x h
  · exact h0_7 x h
  · exact h0_6 x h
  · exact h0_5 x h
  · exact h0_4 x h
  · exact h0_3 x h
  · exact h0_2 x h
  · exact h0_0 x h

lemma q_ax6 (t : ℕ) (H : Tip6 t ∧ AxIn t) : Ax2 t := by
  obtain ⟨H, hI⟩ := H
  unfold Tip6 at H
  obtain ⟨h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold Ax2
  refine ⟨?_, h0_1, h0_3⟩
  intro x h0 h1 hne1 hne3
  rcases (by omega : x + 10 ≤ (t : ℤ) ∨ x = (t : ℤ) - 9 ∨ x = (t : ℤ) - 8 ∨ x = (t : ℤ) - 7 ∨ x = (t : ℤ) - 6 ∨ x = (t : ℤ) - 5 ∨ x = (t : ℤ) - 4 ∨ x = (t : ℤ) - 2 ∨ x = (t : ℤ) - 0) with h | h | h | h | h | h | h | h | h
  · exact hI x h0 h
  · exact h0_9 x h
  · exact h0_8 x h
  · exact h0_7 x h
  · exact h0_6 x h
  · exact h0_5 x h
  · exact h0_4 x h
  · exact h0_2 x h
  · exact h0_0 x h

lemma q_ax7 (t : ℕ) (H : Tip7 t ∧ AxIn t) : Ax3 t := by
  obtain ⟨H, hI⟩ := H
  unfold Tip7 at H
  obtain ⟨h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold Ax3
  refine ⟨?_, h0_1, h0_3, h0_5⟩
  intro x h0 h1 hne1 hne3 hne5
  rcases (by omega : x + 10 ≤ (t : ℤ) ∨ x = (t : ℤ) - 9 ∨ x = (t : ℤ) - 8 ∨ x = (t : ℤ) - 7 ∨ x = (t : ℤ) - 6 ∨ x = (t : ℤ) - 4 ∨ x = (t : ℤ) - 2 ∨ x = (t : ℤ) - 0) with h | h | h | h | h | h | h | h
  · exact hI x h0 h
  · exact h0_9 x h
  · exact h0_8 x h
  · exact h0_7 x h
  · exact h0_6 x h
  · exact h0_4 x h
  · exact h0_2 x h
  · exact h0_0 x h

lemma q_axis10 (j : ℕ) : Ax2 (4 * j + 10) := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [show 4 * (2 * i) + 10 = 8 * i + 10 by ring]
    exact q_ax2 _ (q_inv i).1
  · rw [show 4 * (2 * i + 1) + 10 = 8 * i + 14 by ring]
    exact q_ax6 _ (q_inv i).2.2.2.2.1

lemma q_axis11 (j : ℕ) : Ax3 (4 * j + 11) := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [show 4 * (2 * i) + 11 = 8 * i + 11 by ring]
    exact q_ax3 _ (q_inv i).2.1
  · rw [show 4 * (2 * i + 1) + 11 = 8 * i + 15 by ring]
    exact q_ax7 _ (q_inv i).2.2.2.2.2.1

lemma q_axis12 (j : ℕ) : Ax0 (4 * j + 12) := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [show 4 * (2 * i) + 12 = 8 * i + 12 by ring]
    exact q_ax4 _ (q_inv i).2.2.1
  · rw [show 4 * (2 * i + 1) + 12 = 8 * i + 16 by ring]
    exact q_ax0 _ (q_inv i).2.2.2.2.2.2.1

lemma q_axis13 (j : ℕ) : Ax1 (4 * j + 13) := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [show 4 * (2 * i) + 13 = 8 * i + 13 by ring]
    exact q_ax5 _ (q_inv i).2.2.2.1
  · rw [show 4 * (2 * i + 1) + 13 = 8 * i + 17 by ring]
    exact q_ax1 _ (q_inv i).2.2.2.2.2.2.2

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

/-- The digit sum at times `n ≡ 0 (mod 4)`, `n ≥ 10` (the exponents are left unsimplified). -/
lemma q_dig0 (n : ℕ) (hn : 10 ≤ n) (H : Ax0 n) : 9 * dN n + 9 * 10 ^ (n - 1) + 9 * 10 ^ (n - 7) + 1 = 10 ^ (n + 1) := by
  unfold Ax0 at H
  obtain ⟨hB, hk1, hk7⟩ := H
  have e : ∀ i ∈ Finset.range (n + 1),
      (state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i) + (if i = 1 then 10 ^ (n - i) else 0) + (if i = 7 then 10 ^ (n - i) else 0) =
        10 ^ (n - i) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state n ((i : ℤ) - (n : ℤ)) 0 = state n ((n : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - (n : ℤ) = -((n : ℤ) - (i : ℤ)) by ring]
      exact q_symX n _ 0
    rw [hs]
    by_cases ht1 : i = 1
    · rw [hk1 ((n : ℤ) - (i : ℤ)) (by omega), if_pos ht1, if_neg (show ¬ i = 7 by omega)]
      simp
    · by_cases ht7 : i = 7
      · rw [hk7 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ i = 1 by omega), if_pos ht7]
        simp
      · rw [hB ((n : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega) (by omega), if_neg ht1, if_neg ht7]
        simp
  have hs := Finset.sum_congr rfl e
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, q_only_on n 1 (by omega), q_only_on n 7 (by omega)] at hs
  have h2 := q_geo_rev n
  unfold dN
  omega

/-- The digit sum at times `n ≡ 1 (mod 4)`, `n ≥ 10` (the exponents are left unsimplified). -/
lemma q_dig1 (n : ℕ) (hn : 10 ≤ n) (H : Ax1 n) : 9 * dN n + 9 * 10 ^ (n - 1) + 1 = 10 ^ (n + 1) := by
  unfold Ax1 at H
  obtain ⟨hB, hk1⟩ := H
  have e : ∀ i ∈ Finset.range (n + 1),
      (state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i) + (if i = 1 then 10 ^ (n - i) else 0) =
        10 ^ (n - i) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state n ((i : ℤ) - (n : ℤ)) 0 = state n ((n : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - (n : ℤ) = -((n : ℤ) - (i : ℤ)) by ring]
      exact q_symX n _ 0
    rw [hs]
    by_cases ht1 : i = 1
    · rw [hk1 ((n : ℤ) - (i : ℤ)) (by omega), if_pos ht1]
      simp
    · rw [hB ((n : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega), if_neg ht1]
      simp
  have hs := Finset.sum_congr rfl e
  rw [Finset.sum_add_distrib, q_only_on n 1 (by omega)] at hs
  have h2 := q_geo_rev n
  unfold dN
  omega

/-- The digit sum at times `n ≡ 2 (mod 4)`, `n ≥ 10` (the exponents are left unsimplified). -/
lemma q_dig2 (n : ℕ) (hn : 10 ≤ n) (H : Ax2 n) : 9 * dN n + 9 * 10 ^ (n - 1) + 9 * 10 ^ (n - 3) + 1 = 10 ^ (n + 1) := by
  unfold Ax2 at H
  obtain ⟨hB, hk1, hk3⟩ := H
  have e : ∀ i ∈ Finset.range (n + 1),
      (state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i) + (if i = 1 then 10 ^ (n - i) else 0) + (if i = 3 then 10 ^ (n - i) else 0) =
        10 ^ (n - i) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state n ((i : ℤ) - (n : ℤ)) 0 = state n ((n : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - (n : ℤ) = -((n : ℤ) - (i : ℤ)) by ring]
      exact q_symX n _ 0
    rw [hs]
    by_cases ht1 : i = 1
    · rw [hk1 ((n : ℤ) - (i : ℤ)) (by omega), if_pos ht1, if_neg (show ¬ i = 3 by omega)]
      simp
    · by_cases ht3 : i = 3
      · rw [hk3 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ i = 1 by omega), if_pos ht3]
        simp
      · rw [hB ((n : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega) (by omega), if_neg ht1, if_neg ht3]
        simp
  have hs := Finset.sum_congr rfl e
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, q_only_on n 1 (by omega), q_only_on n 3 (by omega)] at hs
  have h2 := q_geo_rev n
  unfold dN
  omega

/-- The digit sum at times `n ≡ 3 (mod 4)`, `n ≥ 10` (the exponents are left unsimplified). -/
lemma q_dig3 (n : ℕ) (hn : 10 ≤ n) (H : Ax3 n) : 9 * dN n + 9 * 10 ^ (n - 1) + 9 * 10 ^ (n - 3) + 9 * 10 ^ (n - 5) + 1 = 10 ^ (n + 1) := by
  unfold Ax3 at H
  obtain ⟨hB, hk1, hk3, hk5⟩ := H
  have e : ∀ i ∈ Finset.range (n + 1),
      (state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i) + (if i = 1 then 10 ^ (n - i) else 0) + (if i = 3 then 10 ^ (n - i) else 0) + (if i = 5 then 10 ^ (n - i) else 0) =
        10 ^ (n - i) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state n ((i : ℤ) - (n : ℤ)) 0 = state n ((n : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - (n : ℤ) = -((n : ℤ) - (i : ℤ)) by ring]
      exact q_symX n _ 0
    rw [hs]
    by_cases ht1 : i = 1
    · rw [hk1 ((n : ℤ) - (i : ℤ)) (by omega), if_pos ht1, if_neg (show ¬ i = 3 by omega), if_neg (show ¬ i = 5 by omega)]
      simp
    · by_cases ht3 : i = 3
      · rw [hk3 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ i = 1 by omega), if_pos ht3, if_neg (show ¬ i = 5 by omega)]
        simp
      · by_cases ht5 : i = 5
        · rw [hk5 ((n : ℤ) - (i : ℤ)) (by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 3 by omega), if_pos ht5]
          simp
        · rw [hB ((n : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega) (by omega) (by omega), if_neg ht1, if_neg ht3, if_neg ht5]
          simp
  have hs := Finset.sum_congr rfl e
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, q_only_on n 1 (by omega), q_only_on n 3 (by omega), q_only_on n 5 (by omega)] at hs
  have h2 := q_geo_rev n
  unfold dN
  omega

/-- The digit sums from time 10 on. -/
lemma q_v (j : ℕ) : (9 * dN (4 * j + 10) + 9 * 10 ^ (4 * j + 9) + 9 * 10 ^ (4 * j + 7) + 1 = 10 ^ (4 * j + 10 + 1)) ∧
    (9 * dN (4 * j + 11) + 9 * 10 ^ (4 * j + 10) + 9 * 10 ^ (4 * j + 8) + 9 * 10 ^ (4 * j + 6) + 1 = 10 ^ (4 * j + 11 + 1)) ∧
    (9 * dN (4 * j + 12) + 9 * 10 ^ (4 * j + 11) + 9 * 10 ^ (4 * j + 5) + 1 = 10 ^ (4 * j + 12 + 1)) ∧
    (9 * dN (4 * j + 13) + 9 * 10 ^ (4 * j + 12) + 1 = 10 ^ (4 * j + 13 + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := q_dig2 (4 * j + 10) (by omega) (q_axis10 j)
    rw [show 4 * j + 10 - 1 = 4 * j + 9 by omega, show 4 * j + 10 - 3 = 4 * j + 7 by omega] at h
    exact h
  · have h := q_dig3 (4 * j + 11) (by omega) (q_axis11 j)
    rw [show 4 * j + 11 - 1 = 4 * j + 10 by omega, show 4 * j + 11 - 3 = 4 * j + 8 by omega, show 4 * j + 11 - 5 = 4 * j + 6 by omega] at h
    exact h
  · have h := q_dig0 (4 * j + 12) (by omega) (q_axis12 j)
    rw [show 4 * j + 12 - 1 = 4 * j + 11 by omega, show 4 * j + 12 - 7 = 4 * j + 5 by omega] at h
    exact h
  · have h := q_dig1 (4 * j + 13) (by omega) (q_axis13 j)
    rw [show 4 * j + 13 - 1 = 4 * j + 12 by omega] at h
    exact h

lemma q_d_0 : dN 0 = 1 := by decide
lemma q_d_1 : dN 1 = 10 := by decide
lemma q_d_2 : dN 2 = 101 := by decide
lemma q_d_3 : dN 3 = 1010 := by decide
lemma q_d_4 : dN 4 = 10111 := by decide
lemma q_d_5 : dN 5 = 101111 := by
  have H := q_E5
  unfold E5 at H
  obtain ⟨-, -, -, -, -, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  have e : ∀ i ∈ Finset.range (5 + 1),
      (state 5 ((i : ℤ) - ((5 : ℕ) : ℤ)) 0).toNat * 10 ^ (5 - i) =
        (if i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 then 10 ^ (5 - i) else 0) := by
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
lemma q_d_6 : dN 6 = 1010111 := by
  have H := q_E6
  unfold E6 at H
  obtain ⟨-, -, -, -, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  have e : ∀ i ∈ Finset.range (6 + 1),
      (state 6 ((i : ℤ) - ((6 : ℕ) : ℤ)) 0).toNat * 10 ^ (6 - i) =
        (if i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 6 then 10 ^ (6 - i) else 0) := by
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
lemma q_d_7 : dN 7 = 10101011 := by
  have H := q_E7
  unfold E7 at H
  obtain ⟨-, -, -, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  have e : ∀ i ∈ Finset.range (7 + 1),
      (state 7 ((i : ℤ) - ((7 : ℕ) : ℤ)) 0).toNat * 10 ^ (7 - i) =
        (if i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6 ∨ i = 7 then 10 ^ (7 - i) else 0) := by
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
lemma q_d_8 : dN 8 = 101111101 := by
  have H := q_E8
  unfold E8 at H
  obtain ⟨-, -, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  have e : ∀ i ∈ Finset.range (8 + 1),
      (state 8 ((i : ℤ) - ((8 : ℕ) : ℤ)) 0).toNat * 10 ^ (8 - i) =
        (if i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 8 then 10 ^ (8 - i) else 0) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state 8 ((i : ℤ) - ((8 : ℕ) : ℤ)) 0 = state 8 (((8 : ℕ) : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - ((8 : ℕ) : ℤ) = -(((8 : ℕ) : ℤ) - (i : ℤ)) by ring]
      exact q_symX 8 _ 0
    rw [hs]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h0_0 (((8 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_1 (((8 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_2 (((8 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_3 (((8 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_4 (((8 : ℕ) : ℤ) - ((4 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_5 (((8 : ℕ) : ℤ) - ((5 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_6 (((8 : ℕ) : ℤ) - ((6 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_7 (((8 : ℕ) : ℤ) - ((7 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_8 (((8 : ℕ) : ℤ) - ((8 : ℕ) : ℤ)) (by norm_num)]
      decide
  unfold dN
  rw [Finset.sum_congr rfl e]
  decide
lemma q_d_9 : dN 9 = 1011111110 := by
  have H := q_E9
  unfold E9 at H
  obtain ⟨-, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  have e : ∀ i ∈ Finset.range (9 + 1),
      (state 9 ((i : ℤ) - ((9 : ℕ) : ℤ)) 0).toNat * 10 ^ (9 - i) =
        (if i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 then 10 ^ (9 - i) else 0) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state 9 ((i : ℤ) - ((9 : ℕ) : ℤ)) 0 = state 9 (((9 : ℕ) : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - ((9 : ℕ) : ℤ) = -(((9 : ℕ) : ℤ) - (i : ℤ)) by ring]
      exact q_symX 9 _ 0
    rw [hs]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h0_0 (((9 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_1 (((9 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_2 (((9 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_3 (((9 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_4 (((9 : ℕ) : ℤ) - ((4 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_5 (((9 : ℕ) : ℤ) - ((5 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_6 (((9 : ℕ) : ℤ) - ((6 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_7 (((9 : ℕ) : ℤ) - ((7 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_8 (((9 : ℕ) : ℤ) - ((8 : ℕ) : ℤ)) (by norm_num)]
      decide
    · rw [h0_9 (((9 : ℕ) : ℤ) - ((9 : ℕ) : ℤ)) (by norm_num)]
      decide
  unfold dN
  rw [Finset.sum_congr rfl e]
  decide
lemma q_d_10 : dN 10 = 10101111111 := by
  have key : ∀ j : ℕ, j = 0 → dN (4 * j + 10) = 10101111111 := by
    intro j hj
    have h := (q_v j).1
    have e0 : (10 : ℕ) ^ (4 * j + 9) = 1000000000 := by
      subst hj
      norm_num
    have e1 : (10 : ℕ) ^ (4 * j + 7) = 10000000 := by
      subst hj
      norm_num
    have e2 : (10 : ℕ) ^ (4 * j + 10 + 1) = 100000000000 := by
      subst hj
      norm_num
    rw [e0, e1, e2] at h
    generalize dN (4 * j + 10) = d at h ⊢
    omega
  exact key 0 rfl
lemma q_d_11 : dN 11 = 101010111111 := by
  have key : ∀ j : ℕ, j = 0 → dN (4 * j + 11) = 101010111111 := by
    intro j hj
    have h := (q_v j).2.1
    have e0 : (10 : ℕ) ^ (4 * j + 10) = 10000000000 := by
      subst hj
      norm_num
    have e1 : (10 : ℕ) ^ (4 * j + 8) = 100000000 := by
      subst hj
      norm_num
    have e2 : (10 : ℕ) ^ (4 * j + 6) = 1000000 := by
      subst hj
      norm_num
    have e3 : (10 : ℕ) ^ (4 * j + 11 + 1) = 1000000000000 := by
      subst hj
      norm_num
    rw [e0, e1, e2, e3] at h
    generalize dN (4 * j + 11) = d at h ⊢
    omega
  exact key 0 rfl
lemma q_d_12 : dN 12 = 1011111011111 := by
  have key : ∀ j : ℕ, j = 0 → dN (4 * j + 12) = 1011111011111 := by
    intro j hj
    have h := (q_v j).2.2.1
    have e0 : (10 : ℕ) ^ (4 * j + 11) = 100000000000 := by
      subst hj
      norm_num
    have e1 : (10 : ℕ) ^ (4 * j + 5) = 100000 := by
      subst hj
      norm_num
    have e2 : (10 : ℕ) ^ (4 * j + 12 + 1) = 10000000000000 := by
      subst hj
      norm_num
    rw [e0, e1, e2] at h
    generalize dN (4 * j + 12) = d at h ⊢
    omega
  exact key 0 rfl
lemma q_d_13 : dN 13 = 10111111111111 := by
  have key : ∀ j : ℕ, j = 0 → dN (4 * j + 13) = 10111111111111 := by
    intro j hj
    have h := (q_v j).2.2.2
    have e0 : (10 : ℕ) ^ (4 * j + 12) = 1000000000000 := by
      subst hj
      norm_num
    have e1 : (10 : ℕ) ^ (4 * j + 13 + 1) = 100000000000000 := by
      subst hj
      norm_num
    rw [e0, e1] at h
    generalize dN (4 * j + 13) = d at h ⊢
    omega
  exact key 0 rfl
lemma q_d_14 : dN 14 = 101011111111111 := by
  have key : ∀ j : ℕ, j = 1 → dN (4 * j + 10) = 101011111111111 := by
    intro j hj
    have h := (q_v j).1
    have e0 : (10 : ℕ) ^ (4 * j + 9) = 10000000000000 := by
      subst hj
      norm_num
    have e1 : (10 : ℕ) ^ (4 * j + 7) = 100000000000 := by
      subst hj
      norm_num
    have e2 : (10 : ℕ) ^ (4 * j + 10 + 1) = 1000000000000000 := by
      subst hj
      norm_num
    rw [e0, e1, e2] at h
    generalize dN (4 * j + 10) = d at h ⊢
    omega
  exact key 1 rfl
lemma a0 : a 0 = 1 := by
  have h := a_eq 0
  rw [q_d_0] at h
  exact_mod_cast h
lemma a1 : a 1 = 10 := by
  have h := a_eq 1
  rw [q_d_1] at h
  exact_mod_cast h
lemma a2 : a 2 = 101 := by
  have h := a_eq 2
  rw [q_d_2] at h
  exact_mod_cast h
lemma a3 : a 3 = 1010 := by
  have h := a_eq 3
  rw [q_d_3] at h
  exact_mod_cast h
lemma a4 : a 4 = 10111 := by
  have h := a_eq 4
  rw [q_d_4] at h
  exact_mod_cast h
lemma a5 : a 5 = 101111 := by
  have h := a_eq 5
  rw [q_d_5] at h
  exact_mod_cast h
lemma a6 : a 6 = 1010111 := by
  have h := a_eq 6
  rw [q_d_6] at h
  exact_mod_cast h
lemma a7 : a 7 = 10101011 := by
  have h := a_eq 7
  rw [q_d_7] at h
  exact_mod_cast h
lemma a8 : a 8 = 101111101 := by
  have h := a_eq 8
  rw [q_d_8] at h
  exact_mod_cast h
lemma a9 : a 9 = 1011111110 := by
  have h := a_eq 9
  rw [q_d_9] at h
  exact_mod_cast h
lemma a10 : a 10 = 10101111111 := by
  have h := a_eq 10
  rw [q_d_10] at h
  exact_mod_cast h
lemma a11 : a 11 = 101010111111 := by
  have h := a_eq 11
  rw [q_d_11] at h
  exact_mod_cast h
lemma a12 : a 12 = 1011111011111 := by
  have h := a_eq 12
  rw [q_d_12] at h
  exact_mod_cast h
lemma a13 : a 13 = 10111111111111 := by
  have h := a_eq 13
  rw [q_d_13] at h
  exact_mod_cast h
lemma a14 : a 14 = 101011111111111 := by
  have h := a_eq 14
  rw [q_d_14] at h
  exact_mod_cast h

/-- The recurrence, from index 15 on. -/
lemma q_rec (m : ℕ) : (a (m + 15) : ℤ) = a (m + 14) + 10000 * a (m + 11) - 10000 * a (m + 10) := by
  rw [a_eq, a_eq, a_eq, a_eq]
  obtain ⟨j, hj⟩ : ∃ j, m = 4 * j ∨ m = 4 * j + 1 ∨ m = 4 * j + 2 ∨ m = 4 * j + 3 :=
    ⟨m / 4, by omega⟩
  rcases hj with rfl | rfl | rfl | rfl
  · have h15 : 9 * dN (4 * j + 15) + 9 * 10 ^ (4 * (j + 1) + 10) + 9 * 10 ^ (4 * (j + 1) + 8) + 9 * 10 ^ (4 * (j + 1) + 6) + 1 = 10 ^ (4 * (j + 1) + 11 + 1) := (q_v (j + 1)).2.1
    rw [show (10 : ℕ) ^ (4 * (j + 1) + 10) = 100000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 8) = 1000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 6) = 10000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 11 + 1) = 10000000000000000 * 10 ^ (4 * j) by ring] at h15
    have h14 : 9 * dN (4 * j + 14) + 9 * 10 ^ (4 * (j + 1) + 9) + 9 * 10 ^ (4 * (j + 1) + 7) + 1 = 10 ^ (4 * (j + 1) + 10 + 1) := (q_v (j + 1)).1
    rw [show (10 : ℕ) ^ (4 * (j + 1) + 9) = 10000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 7) = 100000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 10 + 1) = 1000000000000000 * 10 ^ (4 * j) by ring] at h14
    have h11 : 9 * dN (4 * j + 11) + 9 * 10 ^ (4 * j + 10) + 9 * 10 ^ (4 * j + 8) + 9 * 10 ^ (4 * j + 6) + 1 = 10 ^ (4 * j + 11 + 1) := (q_v j).2.1
    rw [show (10 : ℕ) ^ (4 * j + 10) = 10000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 8) = 100000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 6) = 1000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 11 + 1) = 1000000000000 * 10 ^ (4 * j) by ring] at h11
    have h10 : 9 * dN (4 * j + 10) + 9 * 10 ^ (4 * j + 9) + 9 * 10 ^ (4 * j + 7) + 1 = 10 ^ (4 * j + 10 + 1) := (q_v j).1
    rw [show (10 : ℕ) ^ (4 * j + 9) = 1000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 7) = 10000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 10 + 1) = 100000000000 * 10 ^ (4 * j) by ring] at h10
    generalize (10 : ℕ) ^ (4 * j) = P at h15 h14 h11 h10
    generalize dN (4 * j + 15) = d15 at h15 ⊢
    generalize dN (4 * j + 14) = d14 at h14 ⊢
    generalize dN (4 * j + 11) = d11 at h11 ⊢
    generalize dN (4 * j + 10) = d10 at h10 ⊢
    linarith
  · have h15 : 9 * dN (4 * j + 1 + 15) + 9 * 10 ^ (4 * (j + 1) + 11) + 9 * 10 ^ (4 * (j + 1) + 5) + 1 = 10 ^ (4 * (j + 1) + 12 + 1) := (q_v (j + 1)).2.2.1
    rw [show (10 : ℕ) ^ (4 * (j + 1) + 11) = 1000000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 5) = 1000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 12 + 1) = 100000000000000000 * 10 ^ (4 * j) by ring] at h15
    have h14 : 9 * dN (4 * j + 1 + 14) + 9 * 10 ^ (4 * (j + 1) + 10) + 9 * 10 ^ (4 * (j + 1) + 8) + 9 * 10 ^ (4 * (j + 1) + 6) + 1 = 10 ^ (4 * (j + 1) + 11 + 1) := (q_v (j + 1)).2.1
    rw [show (10 : ℕ) ^ (4 * (j + 1) + 10) = 100000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 8) = 1000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 6) = 10000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 11 + 1) = 10000000000000000 * 10 ^ (4 * j) by ring] at h14
    have h11 : 9 * dN (4 * j + 1 + 11) + 9 * 10 ^ (4 * j + 11) + 9 * 10 ^ (4 * j + 5) + 1 = 10 ^ (4 * j + 12 + 1) := (q_v j).2.2.1
    rw [show (10 : ℕ) ^ (4 * j + 11) = 100000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 5) = 100000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 12 + 1) = 10000000000000 * 10 ^ (4 * j) by ring] at h11
    have h10 : 9 * dN (4 * j + 1 + 10) + 9 * 10 ^ (4 * j + 10) + 9 * 10 ^ (4 * j + 8) + 9 * 10 ^ (4 * j + 6) + 1 = 10 ^ (4 * j + 11 + 1) := (q_v j).2.1
    rw [show (10 : ℕ) ^ (4 * j + 10) = 10000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 8) = 100000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 6) = 1000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 11 + 1) = 1000000000000 * 10 ^ (4 * j) by ring] at h10
    generalize (10 : ℕ) ^ (4 * j) = P at h15 h14 h11 h10
    generalize dN (4 * j + 1 + 15) = d15 at h15 ⊢
    generalize dN (4 * j + 1 + 14) = d14 at h14 ⊢
    generalize dN (4 * j + 1 + 11) = d11 at h11 ⊢
    generalize dN (4 * j + 1 + 10) = d10 at h10 ⊢
    linarith
  · have h15 : 9 * dN (4 * j + 2 + 15) + 9 * 10 ^ (4 * (j + 1) + 12) + 1 = 10 ^ (4 * (j + 1) + 13 + 1) := (q_v (j + 1)).2.2.2
    rw [show (10 : ℕ) ^ (4 * (j + 1) + 12) = 10000000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 13 + 1) = 1000000000000000000 * 10 ^ (4 * j) by ring] at h15
    have h14 : 9 * dN (4 * j + 2 + 14) + 9 * 10 ^ (4 * (j + 1) + 11) + 9 * 10 ^ (4 * (j + 1) + 5) + 1 = 10 ^ (4 * (j + 1) + 12 + 1) := (q_v (j + 1)).2.2.1
    rw [show (10 : ℕ) ^ (4 * (j + 1) + 11) = 1000000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 5) = 1000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 12 + 1) = 100000000000000000 * 10 ^ (4 * j) by ring] at h14
    have h11 : 9 * dN (4 * j + 2 + 11) + 9 * 10 ^ (4 * j + 12) + 1 = 10 ^ (4 * j + 13 + 1) := (q_v j).2.2.2
    rw [show (10 : ℕ) ^ (4 * j + 12) = 1000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 13 + 1) = 100000000000000 * 10 ^ (4 * j) by ring] at h11
    have h10 : 9 * dN (4 * j + 2 + 10) + 9 * 10 ^ (4 * j + 11) + 9 * 10 ^ (4 * j + 5) + 1 = 10 ^ (4 * j + 12 + 1) := (q_v j).2.2.1
    rw [show (10 : ℕ) ^ (4 * j + 11) = 100000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 5) = 100000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 12 + 1) = 10000000000000 * 10 ^ (4 * j) by ring] at h10
    generalize (10 : ℕ) ^ (4 * j) = P at h15 h14 h11 h10
    generalize dN (4 * j + 2 + 15) = d15 at h15 ⊢
    generalize dN (4 * j + 2 + 14) = d14 at h14 ⊢
    generalize dN (4 * j + 2 + 11) = d11 at h11 ⊢
    generalize dN (4 * j + 2 + 10) = d10 at h10 ⊢
    linarith
  · have h15 : 9 * dN (4 * j + 3 + 15) + 9 * 10 ^ (4 * (j + 2) + 9) + 9 * 10 ^ (4 * (j + 2) + 7) + 1 = 10 ^ (4 * (j + 2) + 10 + 1) := (q_v (j + 2)).1
    rw [show (10 : ℕ) ^ (4 * (j + 2) + 9) = 100000000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 2) + 7) = 1000000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 2) + 10 + 1) = 10000000000000000000 * 10 ^ (4 * j) by ring] at h15
    have h14 : 9 * dN (4 * j + 3 + 14) + 9 * 10 ^ (4 * (j + 1) + 12) + 1 = 10 ^ (4 * (j + 1) + 13 + 1) := (q_v (j + 1)).2.2.2
    rw [show (10 : ℕ) ^ (4 * (j + 1) + 12) = 10000000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 13 + 1) = 1000000000000000000 * 10 ^ (4 * j) by ring] at h14
    have h11 : 9 * dN (4 * j + 3 + 11) + 9 * 10 ^ (4 * (j + 1) + 9) + 9 * 10 ^ (4 * (j + 1) + 7) + 1 = 10 ^ (4 * (j + 1) + 10 + 1) := (q_v (j + 1)).1
    rw [show (10 : ℕ) ^ (4 * (j + 1) + 9) = 10000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 7) = 100000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * (j + 1) + 10 + 1) = 1000000000000000 * 10 ^ (4 * j) by ring] at h11
    have h10 : 9 * dN (4 * j + 3 + 10) + 9 * 10 ^ (4 * j + 12) + 1 = 10 ^ (4 * j + 13 + 1) := (q_v j).2.2.2
    rw [show (10 : ℕ) ^ (4 * j + 12) = 1000000000000 * 10 ^ (4 * j) by ring, show (10 : ℕ) ^ (4 * j + 13 + 1) = 100000000000000 * 10 ^ (4 * j) by ring] at h10
    generalize (10 : ℕ) ^ (4 * j) = P at h15 h14 h11 h10
    generalize dN (4 * j + 3 + 15) = d15 at h15 ⊢
    generalize dN (4 * j + 3 + 14) = d14 at h14 ⊢
    generalize dN (4 * j + 3 + 11) = d11 at h11 ⊢
    generalize dN (4 * j + 3 + 10) = d10 at h10 ⊢
    linarith

lemma q_el (S : PowerSeries ℤ) : S * ((1 - X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2) : PowerSeries ℤ) =
    C (1 : ℤ) * (S * X ^ 0) + C (-1 : ℤ) * (S * X ^ 1) + C (-10000 : ℤ) * (S * X ^ 4) + C (10000 : ℤ) * (S * X ^ 5) := by
  simp only [map_neg, map_one, map_ofNat]
  ring

lemma q_er : (1 + 9 * X + 91 * X ^ 2 + 909 * X ^ 3 - 899 * X ^ 4 + 1000 * X ^ 5 - 1000 * X ^ 6 + 900 * X ^ 7 + 90 * X ^ 8 + 9 * X ^ 9 + X ^ 10 + 10000 * X ^ 13 - 10000 * X ^ 14 : PowerSeries ℤ) =
    C (1 : ℤ) * X ^ 0 + C (9 : ℤ) * X ^ 1 + C (91 : ℤ) * X ^ 2 + C (909 : ℤ) * X ^ 3 + C (-899 : ℤ) * X ^ 4 + C (1000 : ℤ) * X ^ 5 + C (-1000 : ℤ) * X ^ 6 + C (900 : ℤ) * X ^ 7 + C (90 : ℤ) * X ^ 8 + C (9 : ℤ) * X ^ 9 + C (1 : ℤ) * X ^ 10 + C (10000 : ℤ) * X ^ 13 + C (-10000 : ℤ) * X ^ 14 := by
  simp only [map_neg, map_one, map_ofNat]
  ring

lemma q_gf_lo0 (g : ℕ → ℤ) (a0 : g 0 = 1) (a1 : g 1 = 10) (a2 : g 2 = 101) (a3 : g 3 = 1010) (a4 : g 4 = 10111)
    (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 5) :
    coeff n (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 1) + C (-10000 : ℤ) * (PowerSeries.mk g * X ^ 4) + C (10000 : ℤ) * (PowerSeries.mk g * X ^ 5)) =
    coeff n (C (1 : ℤ) * X ^ 0 + C (9 : ℤ) * X ^ 1 + C (91 : ℤ) * X ^ 2 + C (909 : ℤ) * X ^ 3 + C (-899 : ℤ) * X ^ 4 + C (1000 : ℤ) * X ^ 5 + C (-1000 : ℤ) * X ^ 6 + C (900 : ℤ) * X ^ 7 + C (90 : ℤ) * X ^ 8 + C (9 : ℤ) * X ^ 9 + C (1 : ℤ) * X ^ 10 + C (10000 : ℤ) * X ^ 13 + C (-10000 : ℤ) * X ^ 14 : PowerSeries ℤ) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  interval_cases n <;> norm_num [a0, a1, a2, a3, a4]

lemma q_gf_lo1 (g : ℕ → ℤ) (a0 : g 0 = 1) (a1 : g 1 = 10) (a2 : g 2 = 101) (a3 : g 3 = 1010) (a4 : g 4 = 10111) (a5 : g 5 = 101111) (a6 : g 6 = 1010111) (a7 : g 7 = 10101011) (a8 : g 8 = 101111101) (a9 : g 9 = 1011111110)
    (n : ℕ) (h1 : 5 ≤ n) (h2 : n < 10) :
    coeff n (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 1) + C (-10000 : ℤ) * (PowerSeries.mk g * X ^ 4) + C (10000 : ℤ) * (PowerSeries.mk g * X ^ 5)) =
    coeff n (C (1 : ℤ) * X ^ 0 + C (9 : ℤ) * X ^ 1 + C (91 : ℤ) * X ^ 2 + C (909 : ℤ) * X ^ 3 + C (-899 : ℤ) * X ^ 4 + C (1000 : ℤ) * X ^ 5 + C (-1000 : ℤ) * X ^ 6 + C (900 : ℤ) * X ^ 7 + C (90 : ℤ) * X ^ 8 + C (9 : ℤ) * X ^ 9 + C (1 : ℤ) * X ^ 10 + C (10000 : ℤ) * X ^ 13 + C (-10000 : ℤ) * X ^ 14 : PowerSeries ℤ) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]

lemma q_gf_lo2 (g : ℕ → ℤ) (a5 : g 5 = 101111) (a6 : g 6 = 1010111) (a7 : g 7 = 10101011) (a8 : g 8 = 101111101) (a9 : g 9 = 1011111110) (a10 : g 10 = 10101111111) (a11 : g 11 = 101010111111) (a12 : g 12 = 1011111011111) (a13 : g 13 = 10111111111111) (a14 : g 14 = 101011111111111)
    (n : ℕ) (h1 : 10 ≤ n) (h2 : n < 15) :
    coeff n (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 1) + C (-10000 : ℤ) * (PowerSeries.mk g * X ^ 4) + C (10000 : ℤ) * (PowerSeries.mk g * X ^ 5)) =
    coeff n (C (1 : ℤ) * X ^ 0 + C (9 : ℤ) * X ^ 1 + C (91 : ℤ) * X ^ 2 + C (909 : ℤ) * X ^ 3 + C (-899 : ℤ) * X ^ 4 + C (1000 : ℤ) * X ^ 5 + C (-1000 : ℤ) * X ^ 6 + C (900 : ℤ) * X ^ 7 + C (90 : ℤ) * X ^ 8 + C (9 : ℤ) * X ^ 9 + C (1 : ℤ) * X ^ 10 + C (10000 : ℤ) * X ^ 13 + C (-10000 : ℤ) * X ^ 14 : PowerSeries ℤ) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  interval_cases n <;> norm_num [a5, a6, a7, a8, a9, a10, a11, a12, a13, a14]

lemma q_gf_hi (g : ℕ → ℤ)
    (hrec : ∀ m : ℕ, g (m + 15) = g (m + 14) + 10000 * g (m + 11) - 10000 * g (m + 10)) (m : ℕ) :
    coeff (m + 15) (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 1) + C (-10000 : ℤ) * (PowerSeries.mk g * X ^ 4) + C (10000 : ℤ) * (PowerSeries.mk g * X ^ 5)) =
    coeff (m + 15) (C (1 : ℤ) * X ^ 0 + C (9 : ℤ) * X ^ 1 + C (91 : ℤ) * X ^ 2 + C (909 : ℤ) * X ^ 3 + C (-899 : ℤ) * X ^ 4 + C (1000 : ℤ) * X ^ 5 + C (-1000 : ℤ) * X ^ 6 + C (900 : ℤ) * X ^ 7 + C (90 : ℤ) * X ^ 8 + C (9 : ℤ) * X ^ 9 + C (1 : ℤ) * X ^ 10 + C (10000 : ℤ) * X ^ 13 + C (-10000 : ℤ) * X ^ 14 : PowerSeries ℤ) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  have e1 : m + 15 - 1 = m + 14 := by omega
  have e2 : m + 15 - 2 = m + 13 := by omega
  have e3 : m + 15 - 3 = m + 12 := by omega
  have e4 : m + 15 - 4 = m + 11 := by omega
  have e5 : m + 15 - 5 = m + 10 := by omega
  have e6 : m + 15 - 6 = m + 9 := by omega
  have e7 : m + 15 - 7 = m + 8 := by omega
  have e8 : m + 15 - 8 = m + 7 := by omega
  have e9 : m + 15 - 9 = m + 6 := by omega
  have e10 : m + 15 - 10 = m + 5 := by omega
  have e13 : m + 15 - 13 = m + 2 := by omega
  have e14 : m + 15 - 14 = m + 1 := by omega
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e13, e14]
  have hr := hrec m
  norm_num [coeff_C]
  linarith

/-- The generating function of any integer sequence with these first values and this recurrence. -/
lemma q_gf (g : ℕ → ℤ) (a0 : g 0 = 1) (a1 : g 1 = 10) (a2 : g 2 = 101) (a3 : g 3 = 1010) (a4 : g 4 = 10111) (a5 : g 5 = 101111) (a6 : g 6 = 1010111) (a7 : g 7 = 10101011) (a8 : g 8 = 101111101) (a9 : g 9 = 1011111110) (a10 : g 10 = 10101111111) (a11 : g 11 = 101010111111) (a12 : g 12 = 1011111011111) (a13 : g 13 = 10111111111111) (a14 : g 14 = 101011111111111)
    (hrec : ∀ m : ℕ, g (m + 15) = g (m + 14) + 10000 * g (m + 11) - 10000 * g (m + 10)) :
    PowerSeries.mk g * ((1 - X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2)) =
      (1 + 9 * X + 91 * X ^ 2 + 909 * X ^ 3 - 899 * X ^ 4 + 1000 * X ^ 5 - 1000 * X ^ 6 + 900 * X ^ 7 + 90 * X ^ 8 + 9 * X ^ 9 + X ^ 10 + 10000 * X ^ 13 - 10000 * X ^ 14 : PowerSeries ℤ) := by
  rw [q_el, q_er]
  ext n
  rcases (by omega : n < 5 ∨ (5 ≤ n ∧ n < 10) ∨ (10 ≤ n ∧ n < 15) ∨ 15 ≤ n) with h | h | h | h
  · exact q_gf_lo0 g a0 a1 a2 a3 a4 n (by omega) (by omega)
  · exact q_gf_lo1 g a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 n (by omega) (by omega)
  · exact q_gf_lo2 g a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 n (by omega) (by omega)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 15 := ⟨n - 15, by omega⟩
    exact q_gf_hi g hrec m

lemma q_z0 : ((a 0 : ℕ) : ℤ) = 1 := (congrArg (Nat.cast : ℕ → ℤ) a0).trans (by norm_num)
lemma q_z1 : ((a 1 : ℕ) : ℤ) = 10 := (congrArg (Nat.cast : ℕ → ℤ) a1).trans (by norm_num)
lemma q_z2 : ((a 2 : ℕ) : ℤ) = 101 := (congrArg (Nat.cast : ℕ → ℤ) a2).trans (by norm_num)
lemma q_z3 : ((a 3 : ℕ) : ℤ) = 1010 := (congrArg (Nat.cast : ℕ → ℤ) a3).trans (by norm_num)
lemma q_z4 : ((a 4 : ℕ) : ℤ) = 10111 := (congrArg (Nat.cast : ℕ → ℤ) a4).trans (by norm_num)
lemma q_z5 : ((a 5 : ℕ) : ℤ) = 101111 := (congrArg (Nat.cast : ℕ → ℤ) a5).trans (by norm_num)
lemma q_z6 : ((a 6 : ℕ) : ℤ) = 1010111 := (congrArg (Nat.cast : ℕ → ℤ) a6).trans (by norm_num)
lemma q_z7 : ((a 7 : ℕ) : ℤ) = 10101011 := (congrArg (Nat.cast : ℕ → ℤ) a7).trans (by norm_num)
lemma q_z8 : ((a 8 : ℕ) : ℤ) = 101111101 := (congrArg (Nat.cast : ℕ → ℤ) a8).trans (by norm_num)
lemma q_z9 : ((a 9 : ℕ) : ℤ) = 1011111110 := (congrArg (Nat.cast : ℕ → ℤ) a9).trans (by norm_num)
lemma q_z10 : ((a 10 : ℕ) : ℤ) = 10101111111 := (congrArg (Nat.cast : ℕ → ℤ) a10).trans (by norm_num)
lemma q_z11 : ((a 11 : ℕ) : ℤ) = 101010111111 := (congrArg (Nat.cast : ℕ → ℤ) a11).trans (by norm_num)
lemma q_z12 : ((a 12 : ℕ) : ℤ) = 1011111011111 := (congrArg (Nat.cast : ℕ → ℤ) a12).trans (by norm_num)
lemma q_z13 : ((a 13 : ℕ) : ℤ) = 10111111111111 := (congrArg (Nat.cast : ℕ → ℤ) a13).trans (by norm_num)
lemma q_z14 : ((a 14 : ℕ) : ℤ) = 101011111111111 := (congrArg (Nat.cast : ℕ → ℤ) a14).trans (by norm_num)

end A284179Corrected

open OMA.S_oeis_a284179 A284179Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a284179.main := by
  refine ⟨?_, ?_⟩
  · exact q_gf (fun n => (a n : ℤ)) q_z0 q_z1 q_z2 q_z3 q_z4 q_z5 q_z6 q_z7 q_z8 q_z9 q_z10 q_z11 q_z12 q_z13 q_z14 q_rec
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 15 := ⟨n - 15, by omega⟩
    have e1 : m + 15 - 1 = m + 14 := by omega
    have e4 : m + 15 - 4 = m + 11 := by omega
    have e5 : m + 15 - 5 = m + 10 := by omega
    rw [e1, e4, e5]
    exact q_rec m

