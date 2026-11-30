import OMAStatements.S_oeis_a284481

import Mathlib

/-!
# OEIS A284481 (2D Rule 950, x-axis to the left, base 2): recurrence for n > 8 and g.f.

The whole plane is not described. A strip invariant (a table of cells at fixed offsets from the
tip `(t, 0)` in the rows `y = 0, 1, 2`, with period 4 in `t`) is shown to reproduce itself, using the
light cone and the reflection `y ↦ -y`; behind the tip the axis stays ON. So for `t ≥ 4` the axis
is ON on `[-t, t]` except one cell near the tip in three of the four residues of `t`, which gives
the digit sums, the generating function and the recurrence for `n > 8`.
-/

namespace A284481Corrected
open OMA.S_oeis_a284481 PowerSeries

/-- The local rule: bit `c + 2 s` of 950, where `s` is the number of ON neighbours. -/
def nx (c l r d u : Bool) : Bool :=
  Nat.testBit 950 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma q_succ (n : ℕ) (x y : ℤ) : state 950 (n + 1) x y =
    nx (state 950 n x y) (state 950 n (x - 1) y) (state 950 n (x + 1) y) (state 950 n x (y - 1))
      (state 950 n x (y + 1)) := rfl

lemma q_zero (x y : ℤ) : state 950 0 x y = decide (x = 0 ∧ y = 0) := rfl

/-- Light cone: outside the diamond `|x| + |y| ≤ n` every cell is OFF. -/
lemma q_far (n : ℕ) : ∀ x y : ℤ,
    ((n : ℤ) < x + y ∨ (n : ℤ) < x - y ∨ (n : ℤ) < y - x ∨ (n : ℤ) < -x - y) →
    state 950 n x y = false := by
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
lemma q_symY (n : ℕ) : ∀ x y : ℤ, state 950 n x (-y) = state 950 n x y := by
  induction n with
  | zero =>
    intro x y
    rw [q_zero, q_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    have h1 : state 950 n x (-y - 1) = state 950 n x (y + 1) := by
      rw [show -y - 1 = -(y + 1) by ring]
      exact ih x (y + 1)
    have h2 : state 950 n x (-y + 1) = state 950 n x (y - 1) := by
      rw [show -y + 1 = -(y - 1) by ring]
      exact ih x (y - 1)
    rw [q_succ, q_succ, ih x y, ih (x - 1) y, ih (x + 1) y, h1, h2]
    unfold nx
    congr 1
    omega

/-- The pattern is symmetric under the reflection `x ↦ -x`. -/
lemma q_symX (n : ℕ) : ∀ x y : ℤ, state 950 n (-x) y = state 950 n x y := by
  induction n with
  | zero =>
    intro x y
    rw [q_zero, q_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    have h1 : state 950 n (-x - 1) y = state 950 n (x + 1) y := by
      rw [show -x - 1 = -(x + 1) by ring]
      exact ih (x + 1) y
    have h2 : state 950 n (-x + 1) y = state 950 n (x - 1) y := by
      rw [show -x + 1 = -(x - 1) by ring]
      exact ih (x - 1) y
    rw [q_succ, q_succ, ih x y, ih x (y - 1), ih x (y + 1), h1, h2]
    unfold nx
    congr 1
    omega

/-- One step at an axis cell: the two vertical neighbours are equal. -/
lemma q_loc0 (t : ℕ) (x : ℤ) (c l r u : Bool) (hc : state 950 t x 0 = c)
    (hl : state 950 t (x - 1) 0 = l) (hr : state 950 t (x + 1) 0 = r) (hu : state 950 t x 1 = u) :
    state 950 (t + 1) x 0 = nx c l r u u := by
  have h : state 950 t x (0 - 1) = state 950 t x (0 + 1) := by
    rw [show (0 : ℤ) - 1 = -(0 + 1) by norm_num]
    exact q_symY t x (0 + 1)
  rw [q_succ, h, show (0 : ℤ) + 1 = 1 by norm_num, hc, hl, hr, hu]

/-- One step at a cell of the row `y = 1`. -/
lemma q_loc1 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state 950 t x 1 = c)
    (hl : state 950 t (x - 1) 1 = l) (hr : state 950 t (x + 1) 1 = r) (hd : state 950 t x 0 = d)
    (hu : state 950 t x 2 = u) : state 950 (t + 1) x 1 = nx c l r d u := by
  rw [q_succ, show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num, hc, hl, hr,
    hd, hu]

/-- One step at a cell of the row `y = 2`. -/
lemma q_loc2 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state 950 t x 2 = c)
    (hl : state 950 t (x - 1) 2 = l) (hr : state 950 t (x + 1) 2 = r) (hd : state 950 t x 1 = d)
    (hu : state 950 t x 3 = u) : state 950 (t + 1) x 2 = nx c l r d u := by
  rw [q_succ, show (2 : ℤ) - 1 = 1 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num, hc, hl, hr,
    hd, hu]

/-- The tip at times `t ≡ 0 (mod 4)`; `k:v` stands for the cell `(t - k, y)`. row 0: 5:ON, 4:ON, 3:ON, 2:ON, 1:OFF, 0:ON; row 1: 4:ON, 3:ON, 2:ON, 1:ON. -/
def Tip0 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 5 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state 950 t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state 950 t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state 950 t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state 950 t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state 950 t x 1 = true)

/-- The tip at times `t ≡ 1 (mod 4)`; `k:v` stands for the cell `(t - k, y)`. row 0: 5:ON, 4:ON, 3:ON, 2:ON, 1:ON, 0:ON; row 1: 4:ON, 3:ON, 2:OFF, 1:ON; row 2: 2:ON. -/
def Tip1 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 5 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state 950 t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state 950 t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state 950 t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state 950 t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state 950 t x 2 = true)

/-- The tip at times `t ≡ 2 (mod 4)`; `k:v` stands for the cell `(t - k, y)`. row 0: 5:ON, 4:ON, 3:ON, 2:ON, 1:OFF, 0:ON; row 1: 4:ON, 3:ON, 2:OFF, 1:ON; row 2: 2:ON. -/
def Tip2 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 5 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state 950 t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state 950 t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state 950 t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state 950 t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state 950 t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state 950 t x 2 = true)

/-- The tip at times `t ≡ 3 (mod 4)`; `k:v` stands for the cell `(t - k, y)`. row 0: 5:ON, 4:ON, 3:OFF, 2:ON, 1:ON, 0:ON; row 1: 4:ON, 3:ON, 2:ON. -/
def Tip3 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 5 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state 950 t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state 950 t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state 950 t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state 950 t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state 950 t x 1 = true)

/-- The axis behind the tip is ON. -/
def Inner (t : ℕ) : Prop := ∀ x : ℤ, 0 ≤ x → x + 6 ≤ (t : ℤ) → state 950 t x 0 = true

/-- The tip at `t ≡ 0` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip0 (t : ℕ) (H : Tip0 t) : Tip1 (t + 1) := by
  unfold Tip0 at H
  unfold Tip1
  obtain ⟨h05, h04, h03, h02, h01, h00, h14, h13, h12, h11⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h04 _ (by omega)) (h05 _ (by omega)) (h03 _ (by omega)) (h14 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h03 _ (by omega)) (h04 _ (by omega)) (h02 _ (by omega)) (h13 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h02 _ (by omega)) (h03 _ (by omega)) (h01 _ (by omega)) (h12 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h01 _ (by omega)) (h02 _ (by omega)) (h00 _ (by omega)) (h11 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h00 _ (by omega)) (h01 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t _ _ (by omega)) (h00 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h13 _ (by omega)) (h14 _ (by omega)) (h12 _ (by omega)) (h03 _ (by omega)) rfl]
    generalize state 950 t x 2 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h12 _ (by omega)) (h13 _ (by omega)) (h11 _ (by omega)) (h02 _ (by omega)) rfl]
    generalize state 950 t x 2 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h11 _ (by omega)) (h12 _ (by omega)) (q_far t _ _ (by omega)) (h01 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t _ _ (by omega)) (h11 _ (by omega)) (q_far t _ _ (by omega)) (h00 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t _ _ (by omega)) rfl (q_far t _ _ (by omega)) (h11 _ (by omega)) (q_far t _ _ (by omega))]
    generalize state 950 t (x - 1) 2 = u0
    cases u0 <;> decide

/-- The tip at `t ≡ 1` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip1 (t : ℕ) (H : Tip1 t) : Tip2 (t + 1) := by
  unfold Tip1 at H
  unfold Tip2
  obtain ⟨h05, h04, h03, h02, h01, h00, h14, h13, h12, h11, h22⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h04 _ (by omega)) (h05 _ (by omega)) (h03 _ (by omega)) (h14 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h03 _ (by omega)) (h04 _ (by omega)) (h02 _ (by omega)) (h13 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h02 _ (by omega)) (h03 _ (by omega)) (h01 _ (by omega)) (h12 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h01 _ (by omega)) (h02 _ (by omega)) (h00 _ (by omega)) (h11 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h00 _ (by omega)) (h01 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t _ _ (by omega)) (h00 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h13 _ (by omega)) (h14 _ (by omega)) (h12 _ (by omega)) (h03 _ (by omega)) rfl]
    generalize state 950 t x 2 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h12 _ (by omega)) (h13 _ (by omega)) (h11 _ (by omega)) (h02 _ (by omega)) (h22 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h11 _ (by omega)) (h12 _ (by omega)) (q_far t _ _ (by omega)) (h01 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t _ _ (by omega)) (h11 _ (by omega)) (q_far t _ _ (by omega)) (h00 _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t _ _ (by omega)) (h22 _ (by omega)) (q_far t _ _ (by omega)) (h11 _ (by omega)) (q_far t _ _ (by omega))]
    decide

/-- The tip at `t ≡ 2` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip2 (t : ℕ) (H : Tip2 t) : Tip3 (t + 1) := by
  unfold Tip2 at H
  unfold Tip3
  obtain ⟨h05, h04, h03, h02, h01, h00, h14, h13, h12, h11, h22⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h04 _ (by omega)) (h05 _ (by omega)) (h03 _ (by omega)) (h14 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h03 _ (by omega)) (h04 _ (by omega)) (h02 _ (by omega)) (h13 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h02 _ (by omega)) (h03 _ (by omega)) (h01 _ (by omega)) (h12 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h01 _ (by omega)) (h02 _ (by omega)) (h00 _ (by omega)) (h11 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h00 _ (by omega)) (h01 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t _ _ (by omega)) (h00 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h13 _ (by omega)) (h14 _ (by omega)) (h12 _ (by omega)) (h03 _ (by omega)) rfl]
    generalize state 950 t x 2 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h12 _ (by omega)) (h13 _ (by omega)) (h11 _ (by omega)) (h02 _ (by omega)) (h22 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h11 _ (by omega)) (h12 _ (by omega)) (q_far t _ _ (by omega)) (h01 _ (by omega)) (q_far t _ _ (by omega))]
    decide

/-- The tip at `t ≡ 3` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip3 (t : ℕ) (H : Tip3 t) : Tip0 (t + 1) := by
  unfold Tip3 at H
  unfold Tip0
  obtain ⟨h05, h04, h03, h02, h01, h00, h14, h13, h12⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h04 _ (by omega)) (h05 _ (by omega)) (h03 _ (by omega)) (h14 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h03 _ (by omega)) (h04 _ (by omega)) (h02 _ (by omega)) (h13 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h02 _ (by omega)) (h03 _ (by omega)) (h01 _ (by omega)) (h12 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h01 _ (by omega)) (h02 _ (by omega)) (h00 _ (by omega)) rfl]
    generalize state 950 t x 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h00 _ (by omega)) (h01 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t _ _ (by omega)) (h00 _ (by omega)) (q_far t _ _ (by omega)) (q_far t _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h13 _ (by omega)) (h14 _ (by omega)) (h12 _ (by omega)) (h03 _ (by omega)) rfl]
    generalize state 950 t x 2 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h12 _ (by omega)) (h13 _ (by omega)) rfl (h02 _ (by omega)) rfl]
    generalize state 950 t (x + 1) 1 = u0
    generalize state 950 t x 2 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ rfl (h12 _ (by omega)) (q_far t _ _ (by omega)) (h01 _ (by omega)) (q_far t _ _ (by omega))]
    generalize state 950 t x 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t _ _ (by omega)) rfl (q_far t _ _ (by omega)) (h00 _ (by omega)) (q_far t _ _ (by omega))]
    generalize state 950 t (x - 1) 1 = u0
    cases u0 <;> decide

/-- The axis behind the tip stays ON: an ON cell with two ON horizontal neighbours stays ON,
because its two vertical neighbours are equal. -/
lemma q_inner (t : ℕ) (h5 : ∀ x : ℤ, x = (t : ℤ) - 5 → state 950 t x 0 = true)
    (h4 : ∀ x : ℤ, x = (t : ℤ) - 4 → state 950 t x 0 = true) (hI : Inner t) : Inner (t + 1) := by
  intro x hx0 hx
  have A : ∀ z : ℤ, 0 ≤ z → z + 4 ≤ (t : ℤ) → state 950 t z 0 = true := by
    intro z hz0 hz
    rcases (by omega : z + 6 ≤ (t : ℤ) ∨ z = (t : ℤ) - 5 ∨ z = (t : ℤ) - 4) with h | h | h
    · exact hI z hz0 h
    · exact h5 z h
    · exact h4 z h
  have hc := A x hx0 (by omega)
  have hr := A (x + 1) (by omega) (by omega)
  have hl : state 950 t (x - 1) 0 = true := by
    rcases (by omega : x = 0 ∨ 1 ≤ x) with h | h
    · subst h
      have e : state 950 t (0 - 1) 0 = state 950 t 1 0 := by
        rw [show (0 : ℤ) - 1 = -1 by norm_num]
        exact q_symX t 1 0
      rw [e]
      exact A 1 (by omega) (by omega)
    · exact A (x - 1) (by omega) (by omega)
  rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
  generalize state 950 t x 1 = u
  cases u <;> decide

lemma q_full0 (t : ℕ) (H : Tip0 t ∧ Inner t) : Tip1 (t + 1) ∧ Inner (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip0 t H, ?_⟩
  unfold Tip0 at H
  obtain ⟨h05, h04, -, -, -, -, -, -, -, -⟩ := H
  exact q_inner t h05 h04 hI

lemma q_full1 (t : ℕ) (H : Tip1 t ∧ Inner t) : Tip2 (t + 1) ∧ Inner (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip1 t H, ?_⟩
  unfold Tip1 at H
  obtain ⟨h05, h04, -, -, -, -, -, -, -, -, -⟩ := H
  exact q_inner t h05 h04 hI

lemma q_full2 (t : ℕ) (H : Tip2 t ∧ Inner t) : Tip3 (t + 1) ∧ Inner (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip2 t H, ?_⟩
  unfold Tip2 at H
  obtain ⟨h05, h04, -, -, -, -, -, -, -, -, -⟩ := H
  exact q_inner t h05 h04 hI

lemma q_full3 (t : ℕ) (H : Tip3 t ∧ Inner t) : Tip0 (t + 1) ∧ Inner (t + 1) := by
  obtain ⟨H, hI⟩ := H
  refine ⟨q_tip3 t H, ?_⟩
  unfold Tip3 at H
  obtain ⟨h05, h04, -, -, -, -, -, -, -⟩ := H
  exact q_inner t h05 h04 hI

/-- The pattern at time 4 (computed from the definition). -/
lemma q_base : Tip0 4 ∧ Inner 4 := by
  unfold Tip0 Inner
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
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
lemma q_inv (j : ℕ) : (Tip0 (4 * j + 4) ∧ Inner (4 * j + 4)) ∧ (Tip1 (4 * j + 5) ∧ Inner (4 * j + 5)) ∧
    (Tip2 (4 * j + 6) ∧ Inner (4 * j + 6)) ∧ (Tip3 (4 * j + 7) ∧ Inner (4 * j + 7)) := by
  induction j with
  | zero =>
    have A0 : Tip0 4 ∧ Inner 4 := q_base
    have A1 : Tip1 5 ∧ Inner 5 := q_full0 4 A0
    have A2 : Tip2 6 ∧ Inner 6 := q_full1 5 A1
    have A3 : Tip3 7 ∧ Inner 7 := q_full2 6 A2
    exact ⟨A0, A1, A2, A3⟩
  | succ j ih =>
    have A0 := q_full3 _ ih.2.2.2
    have A1 := q_full0 _ A0
    have A2 := q_full1 _ A1
    have A3 := q_full2 _ A2
    have e0 : 4 * (j + 1) + 4 = 4 * j + 7 + 1 := by ring
    have e1 : 4 * (j + 1) + 5 = 4 * j + 7 + 1 + 1 := by ring
    have e2 : 4 * (j + 1) + 6 = 4 * j + 7 + 1 + 1 + 1 := by ring
    have e3 : 4 * (j + 1) + 7 = 4 * j + 7 + 1 + 1 + 1 + 1 := by ring
    rw [e0, e1, e2, e3]
    exact ⟨A0, A1, A2, A3⟩

/-- Times `t ≡ 0 (mod 4)`: the axis `[0, t]` is ON except for the cell `t - 1`. -/
lemma q_ax0 (t : ℕ) (H : Tip0 t ∧ Inner t) :
    (∀ x : ℤ, 0 ≤ x → x ≤ (t : ℤ) → x ≠ (t : ℤ) - 1 → state 950 t x 0 = true) ∧
    (∀ x : ℤ, x = (t : ℤ) - 1 → state 950 t x 0 = false) := by
  unfold Tip0 at H
  obtain ⟨⟨h05, h04, h03, h02, h01, h00, -, -, -, -⟩, hI⟩ := H
  refine ⟨?_, h01⟩
  intro x h0 h1 hne
  rcases (by omega : x + 6 ≤ (t : ℤ) ∨ x = (t : ℤ) - 5 ∨ x = (t : ℤ) - 4 ∨ x = (t : ℤ) - 3 ∨ x = (t : ℤ) - 2 ∨ x = (t : ℤ) - 0) with h | h | h | h | h | h
  · exact hI x h0 h
  · exact h05 x h
  · exact h04 x h
  · exact h03 x h
  · exact h02 x h
  · exact h00 x h

/-- Times `t ≡ 1 (mod 4)`: the whole axis `[0, t]` is ON. -/
lemma q_ax1 (t : ℕ) (H : Tip1 t ∧ Inner t) :
    ∀ x : ℤ, 0 ≤ x → x ≤ (t : ℤ) → state 950 t x 0 = true := by
  unfold Tip1 at H
  obtain ⟨⟨h05, h04, h03, h02, h01, h00, -, -, -, -, -⟩, hI⟩ := H
  intro x h0 h1
  rcases (by omega : x + 6 ≤ (t : ℤ) ∨ x = (t : ℤ) - 5 ∨ x = (t : ℤ) - 4 ∨ x = (t : ℤ) - 3 ∨ x = (t : ℤ) - 2 ∨ x = (t : ℤ) - 1 ∨ x = (t : ℤ) - 0) with h | h | h | h | h | h | h
  · exact hI x h0 h
  · exact h05 x h
  · exact h04 x h
  · exact h03 x h
  · exact h02 x h
  · exact h01 x h
  · exact h00 x h

/-- Times `t ≡ 2 (mod 4)`: the axis `[0, t]` is ON except for the cell `t - 1`. -/
lemma q_ax2 (t : ℕ) (H : Tip2 t ∧ Inner t) :
    (∀ x : ℤ, 0 ≤ x → x ≤ (t : ℤ) → x ≠ (t : ℤ) - 1 → state 950 t x 0 = true) ∧
    (∀ x : ℤ, x = (t : ℤ) - 1 → state 950 t x 0 = false) := by
  unfold Tip2 at H
  obtain ⟨⟨h05, h04, h03, h02, h01, h00, -, -, -, -, -⟩, hI⟩ := H
  refine ⟨?_, h01⟩
  intro x h0 h1 hne
  rcases (by omega : x + 6 ≤ (t : ℤ) ∨ x = (t : ℤ) - 5 ∨ x = (t : ℤ) - 4 ∨ x = (t : ℤ) - 3 ∨ x = (t : ℤ) - 2 ∨ x = (t : ℤ) - 0) with h | h | h | h | h | h
  · exact hI x h0 h
  · exact h05 x h
  · exact h04 x h
  · exact h03 x h
  · exact h02 x h
  · exact h00 x h

/-- Times `t ≡ 3 (mod 4)`: the axis `[0, t]` is ON except for the cell `t - 3`. -/
lemma q_ax3 (t : ℕ) (H : Tip3 t ∧ Inner t) :
    (∀ x : ℤ, 0 ≤ x → x ≤ (t : ℤ) → x ≠ (t : ℤ) - 3 → state 950 t x 0 = true) ∧
    (∀ x : ℤ, x = (t : ℤ) - 3 → state 950 t x 0 = false) := by
  unfold Tip3 at H
  obtain ⟨⟨h05, h04, h03, h02, h01, h00, -, -, -⟩, hI⟩ := H
  refine ⟨?_, h03⟩
  intro x h0 h1 hne
  rcases (by omega : x + 6 ≤ (t : ℤ) ∨ x = (t : ℤ) - 5 ∨ x = (t : ℤ) - 4 ∨ x = (t : ℤ) - 2 ∨ x = (t : ℤ) - 1 ∨ x = (t : ℤ) - 0) with h | h | h | h | h | h
  · exact hI x h0 h
  · exact h05 x h
  · exact h04 x h
  · exact h02 x h
  · exact h01 x h
  · exact h00 x h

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

lemma q_only_on (n c : ℕ) (hc : c ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (if i = c then 2 ^ (n - i) else 0) = 2 ^ (n - c) := by
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]

/-- A digit string of 1s with a single 0, at place `c`. -/
lemma q_all_but (n c : ℕ) (hc : c ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (if i = c then 0 else 2 ^ (n - i)) + 2 ^ (n - c) + 1 =
      2 ^ (n + 1) := by
  have h : ∑ i ∈ Finset.range (n + 1), (if i = c then 0 else 2 ^ (n - i)) +
      ∑ i ∈ Finset.range (n + 1), (if i = c then 2 ^ (n - i) else 0) =
      ∑ i ∈ Finset.range (n + 1), 2 ^ (n - i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [q_only_on n c hc] at h
  have h2 := q_geo_rev n
  omega

/-- The digit sum in the natural numbers. -/
def dN (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state 950 n ((i : ℤ) - (n : ℤ)) 0).toNat * 2 ^ (n - i)

lemma a_eq (n : ℕ) : a n = (dN n : ℤ) := by
  unfold a digits dN
  push_cast
  rfl

lemma q_d0 (t : ℕ) (ht : 4 ≤ t) (H : Tip0 t ∧ Inner t) :
    dN t + 2 ^ (t - 1) + 1 = 2 ^ (t + 1) := by
  unfold dN
  have e : ∀ i ∈ Finset.range (t + 1),
      (state 950 t ((i : ℤ) - (t : ℤ)) 0).toNat * 2 ^ (t - i) = (if i = 1 then 0 else 2 ^ (t - i)) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state 950 t ((i : ℤ) - (t : ℤ)) 0 = state 950 t ((t : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - (t : ℤ) = -((t : ℤ) - (i : ℤ)) by ring]
      exact q_symX t _ 0
    rw [hs]
    by_cases hc : i = 1
    · rw [if_pos hc, (q_ax0 t H).2 ((t : ℤ) - (i : ℤ)) (by omega)]
      simp
    · rw [if_neg hc, (q_ax0 t H).1 ((t : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega)]
      simp
  rw [Finset.sum_congr rfl e]
  exact q_all_but t 1 (by omega)

lemma q_d1 (t : ℕ) (_ht : 4 ≤ t) (H : Tip1 t ∧ Inner t) : dN t + 1 = 2 ^ (t + 1) := by
  unfold dN
  have e : ∀ i ∈ Finset.range (t + 1),
      (state 950 t ((i : ℤ) - (t : ℤ)) 0).toNat * 2 ^ (t - i) = 2 ^ (t - i) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state 950 t ((i : ℤ) - (t : ℤ)) 0 = state 950 t ((t : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - (t : ℤ) = -((t : ℤ) - (i : ℤ)) by ring]
      exact q_symX t _ 0
    rw [hs]
    rw [q_ax1 t H ((t : ℤ) - (i : ℤ)) (by omega) (by omega)]
    simp
  rw [Finset.sum_congr rfl e]
  exact q_geo_rev t

lemma q_d2 (t : ℕ) (ht : 4 ≤ t) (H : Tip2 t ∧ Inner t) :
    dN t + 2 ^ (t - 1) + 1 = 2 ^ (t + 1) := by
  unfold dN
  have e : ∀ i ∈ Finset.range (t + 1),
      (state 950 t ((i : ℤ) - (t : ℤ)) 0).toNat * 2 ^ (t - i) = (if i = 1 then 0 else 2 ^ (t - i)) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state 950 t ((i : ℤ) - (t : ℤ)) 0 = state 950 t ((t : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - (t : ℤ) = -((t : ℤ) - (i : ℤ)) by ring]
      exact q_symX t _ 0
    rw [hs]
    by_cases hc : i = 1
    · rw [if_pos hc, (q_ax2 t H).2 ((t : ℤ) - (i : ℤ)) (by omega)]
      simp
    · rw [if_neg hc, (q_ax2 t H).1 ((t : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega)]
      simp
  rw [Finset.sum_congr rfl e]
  exact q_all_but t 1 (by omega)

lemma q_d3 (t : ℕ) (ht : 4 ≤ t) (H : Tip3 t ∧ Inner t) :
    dN t + 2 ^ (t - 3) + 1 = 2 ^ (t + 1) := by
  unfold dN
  have e : ∀ i ∈ Finset.range (t + 1),
      (state 950 t ((i : ℤ) - (t : ℤ)) 0).toNat * 2 ^ (t - i) = (if i = 3 then 0 else 2 ^ (t - i)) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state 950 t ((i : ℤ) - (t : ℤ)) 0 = state 950 t ((t : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - (t : ℤ) = -((t : ℤ) - (i : ℤ)) by ring]
      exact q_symX t _ 0
    rw [hs]
    by_cases hc : i = 3
    · rw [if_pos hc, (q_ax3 t H).2 ((t : ℤ) - (i : ℤ)) (by omega)]
      simp
    · rw [if_neg hc, (q_ax3 t H).1 ((t : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega)]
      simp
  rw [Finset.sum_congr rfl e]
  exact q_all_but t 3 (by omega)

/-- The digit sums from time 4 on. -/
lemma q_v (j : ℕ) : (dN (4 * j + 4) + 2 ^ (4 * j + 3) + 1 = 2 ^ (4 * j + 4 + 1)) ∧
    (dN (4 * j + 5) + 1 = 2 ^ (4 * j + 5 + 1)) ∧
    (dN (4 * j + 6) + 2 ^ (4 * j + 5) + 1 = 2 ^ (4 * j + 6 + 1)) ∧
    (dN (4 * j + 7) + 2 ^ (4 * j + 4) + 1 = 2 ^ (4 * j + 7 + 1)) := by
  obtain ⟨A0, A1, A2, A3⟩ := q_inv j
  have h0 := q_d0 (4 * j + 4) (by omega) A0
  rw [show 4 * j + 4 - 1 = 4 * j + 3 by omega] at h0
  have h1 := q_d1 (4 * j + 5) (by omega) A1
  have h2 := q_d2 (4 * j + 6) (by omega) A2
  rw [show 4 * j + 6 - 1 = 4 * j + 5 by omega] at h2
  have h3 := q_d3 (4 * j + 7) (by omega) A3
  rw [show 4 * j + 7 - 3 = 4 * j + 4 by omega] at h3
  exact ⟨h0, h1, h2, h3⟩

lemma q_d_0 : dN 0 = 1 := by decide
lemma q_d_1 : dN 1 = 3 := by decide
lemma q_d_2 : dN 2 = 5 := by decide
lemma q_d_3 : dN 3 = 15 := by decide
lemma q_d_4 : dN 4 = 23 := by
  have key : ∀ j : ℕ, j = 0 → dN (4 * j + 4) = 23 := by
    intro j hj
    have h := (q_v j).1
    have e1 : (2 : ℕ) ^ (4 * j + 3) = 8 := by
      subst hj
      norm_num
    have e2 : (2 : ℕ) ^ (4 * j + 4 + 1) = 32 := by
      subst hj
      norm_num
    rw [e1, e2] at h
    generalize dN (4 * j + 4) = d at h ⊢
    omega
  exact key 0 rfl
lemma q_d_5 : dN 5 = 63 := by
  have key : ∀ j : ℕ, j = 0 → dN (4 * j + 5) = 63 := by
    intro j hj
    have h := (q_v j).2.1
    have e2 : (2 : ℕ) ^ (4 * j + 5 + 1) = 64 := by
      subst hj
      norm_num
    rw [e2] at h
    generalize dN (4 * j + 5) = d at h ⊢
    omega
  exact key 0 rfl
lemma q_d_6 : dN 6 = 95 := by
  have key : ∀ j : ℕ, j = 0 → dN (4 * j + 6) = 95 := by
    intro j hj
    have h := (q_v j).2.2.1
    have e1 : (2 : ℕ) ^ (4 * j + 5) = 32 := by
      subst hj
      norm_num
    have e2 : (2 : ℕ) ^ (4 * j + 6 + 1) = 128 := by
      subst hj
      norm_num
    rw [e1, e2] at h
    generalize dN (4 * j + 6) = d at h ⊢
    omega
  exact key 0 rfl
lemma q_d_7 : dN 7 = 239 := by
  have key : ∀ j : ℕ, j = 0 → dN (4 * j + 7) = 239 := by
    intro j hj
    have h := (q_v j).2.2.2
    have e1 : (2 : ℕ) ^ (4 * j + 4) = 16 := by
      subst hj
      norm_num
    have e2 : (2 : ℕ) ^ (4 * j + 7 + 1) = 256 := by
      subst hj
      norm_num
    rw [e1, e2] at h
    generalize dN (4 * j + 7) = d at h ⊢
    omega
  exact key 0 rfl
lemma q_d_8 : dN 8 = 383 := by
  have key : ∀ j : ℕ, j = 1 → dN (4 * j + 4) = 383 := by
    intro j hj
    have h := (q_v j).1
    have e1 : (2 : ℕ) ^ (4 * j + 3) = 128 := by
      subst hj
      norm_num
    have e2 : (2 : ℕ) ^ (4 * j + 4 + 1) = 512 := by
      subst hj
      norm_num
    rw [e1, e2] at h
    generalize dN (4 * j + 4) = d at h ⊢
    omega
  exact key 1 rfl
lemma a0 : a 0 = 1 := by
  have h := a_eq 0
  rw [q_d_0] at h
  exact_mod_cast h
lemma a1 : a 1 = 3 := by
  have h := a_eq 1
  rw [q_d_1] at h
  exact_mod_cast h
lemma a2 : a 2 = 5 := by
  have h := a_eq 2
  rw [q_d_2] at h
  exact_mod_cast h
lemma a3 : a 3 = 15 := by
  have h := a_eq 3
  rw [q_d_3] at h
  exact_mod_cast h
lemma a4 : a 4 = 23 := by
  have h := a_eq 4
  rw [q_d_4] at h
  exact_mod_cast h
lemma a5 : a 5 = 63 := by
  have h := a_eq 5
  rw [q_d_5] at h
  exact_mod_cast h
lemma a6 : a 6 = 95 := by
  have h := a_eq 6
  rw [q_d_6] at h
  exact_mod_cast h
lemma a7 : a 7 = 239 := by
  have h := a_eq 7
  rw [q_d_7] at h
  exact_mod_cast h
lemma a8 : a 8 = 383 := by
  have h := a_eq 8
  rw [q_d_8] at h
  exact_mod_cast h

/-- The recurrence, from index 9 on. -/
lemma q_rec (m : ℕ) : a (m + 9) = a (m + 8) + 16 * a (m + 5) - 16 * a (m + 4) := by
  rw [a_eq, a_eq, a_eq, a_eq]
  obtain ⟨j, hj⟩ : ∃ j, m = 4 * j ∨ m = 4 * j + 1 ∨ m = 4 * j + 2 ∨ m = 4 * j + 3 :=
    ⟨m / 4, by omega⟩
  rcases hj with rfl | rfl | rfl | rfl
  · have h9 : dN (4 * j + 9) + 1 = 2 ^ (4 * (j + 1) + 5 + 1) := (q_v (j + 1)).2.1
    rw [show (2 : ℕ) ^ (4 * (j + 1) + 5 + 1) = 1024 * 2 ^ (4 * j) by ring] at h9
    have h8 : dN (4 * j + 8) + 2 ^ (4 * (j + 1) + 3) + 1 = 2 ^ (4 * (j + 1) + 4 + 1) := (q_v (j + 1)).1
    rw [show (2 : ℕ) ^ (4 * (j + 1) + 4 + 1) = 512 * 2 ^ (4 * j) by ring, show (2 : ℕ) ^ (4 * (j + 1) + 3) = 128 * 2 ^ (4 * j) by ring] at h8
    have h5 : dN (4 * j + 5) + 1 = 2 ^ (4 * j + 5 + 1) := (q_v j).2.1
    rw [show (2 : ℕ) ^ (4 * j + 5 + 1) = 64 * 2 ^ (4 * j) by ring] at h5
    have h4 : dN (4 * j + 4) + 2 ^ (4 * j + 3) + 1 = 2 ^ (4 * j + 4 + 1) := (q_v j).1
    rw [show (2 : ℕ) ^ (4 * j + 4 + 1) = 32 * 2 ^ (4 * j) by ring, show (2 : ℕ) ^ (4 * j + 3) = 8 * 2 ^ (4 * j) by ring] at h4
    generalize (2 : ℕ) ^ (4 * j) = P at h9 h8 h5 h4
    generalize dN (4 * j + 9) = d9 at h9 ⊢
    generalize dN (4 * j + 8) = d8 at h8 ⊢
    generalize dN (4 * j + 5) = d5 at h5 ⊢
    generalize dN (4 * j + 4) = d4 at h4 ⊢
    omega
  · have h9 : dN (4 * j + 1 + 9) + 2 ^ (4 * (j + 1) + 5) + 1 = 2 ^ (4 * (j + 1) + 6 + 1) := (q_v (j + 1)).2.2.1
    rw [show (2 : ℕ) ^ (4 * (j + 1) + 6 + 1) = 2048 * 2 ^ (4 * j) by ring, show (2 : ℕ) ^ (4 * (j + 1) + 5) = 512 * 2 ^ (4 * j) by ring] at h9
    have h8 : dN (4 * j + 1 + 8) + 1 = 2 ^ (4 * (j + 1) + 5 + 1) := (q_v (j + 1)).2.1
    rw [show (2 : ℕ) ^ (4 * (j + 1) + 5 + 1) = 1024 * 2 ^ (4 * j) by ring] at h8
    have h5 : dN (4 * j + 1 + 5) + 2 ^ (4 * j + 5) + 1 = 2 ^ (4 * j + 6 + 1) := (q_v j).2.2.1
    rw [show (2 : ℕ) ^ (4 * j + 6 + 1) = 128 * 2 ^ (4 * j) by ring, show (2 : ℕ) ^ (4 * j + 5) = 32 * 2 ^ (4 * j) by ring] at h5
    have h4 : dN (4 * j + 1 + 4) + 1 = 2 ^ (4 * j + 5 + 1) := (q_v j).2.1
    rw [show (2 : ℕ) ^ (4 * j + 5 + 1) = 64 * 2 ^ (4 * j) by ring] at h4
    generalize (2 : ℕ) ^ (4 * j) = P at h9 h8 h5 h4
    generalize dN (4 * j + 1 + 9) = d9 at h9 ⊢
    generalize dN (4 * j + 1 + 8) = d8 at h8 ⊢
    generalize dN (4 * j + 1 + 5) = d5 at h5 ⊢
    generalize dN (4 * j + 1 + 4) = d4 at h4 ⊢
    omega
  · have h9 : dN (4 * j + 2 + 9) + 2 ^ (4 * (j + 1) + 4) + 1 = 2 ^ (4 * (j + 1) + 7 + 1) := (q_v (j + 1)).2.2.2
    rw [show (2 : ℕ) ^ (4 * (j + 1) + 7 + 1) = 4096 * 2 ^ (4 * j) by ring, show (2 : ℕ) ^ (4 * (j + 1) + 4) = 256 * 2 ^ (4 * j) by ring] at h9
    have h8 : dN (4 * j + 2 + 8) + 2 ^ (4 * (j + 1) + 5) + 1 = 2 ^ (4 * (j + 1) + 6 + 1) := (q_v (j + 1)).2.2.1
    rw [show (2 : ℕ) ^ (4 * (j + 1) + 6 + 1) = 2048 * 2 ^ (4 * j) by ring, show (2 : ℕ) ^ (4 * (j + 1) + 5) = 512 * 2 ^ (4 * j) by ring] at h8
    have h5 : dN (4 * j + 2 + 5) + 2 ^ (4 * j + 4) + 1 = 2 ^ (4 * j + 7 + 1) := (q_v j).2.2.2
    rw [show (2 : ℕ) ^ (4 * j + 7 + 1) = 256 * 2 ^ (4 * j) by ring, show (2 : ℕ) ^ (4 * j + 4) = 16 * 2 ^ (4 * j) by ring] at h5
    have h4 : dN (4 * j + 2 + 4) + 2 ^ (4 * j + 5) + 1 = 2 ^ (4 * j + 6 + 1) := (q_v j).2.2.1
    rw [show (2 : ℕ) ^ (4 * j + 6 + 1) = 128 * 2 ^ (4 * j) by ring, show (2 : ℕ) ^ (4 * j + 5) = 32 * 2 ^ (4 * j) by ring] at h4
    generalize (2 : ℕ) ^ (4 * j) = P at h9 h8 h5 h4
    generalize dN (4 * j + 2 + 9) = d9 at h9 ⊢
    generalize dN (4 * j + 2 + 8) = d8 at h8 ⊢
    generalize dN (4 * j + 2 + 5) = d5 at h5 ⊢
    generalize dN (4 * j + 2 + 4) = d4 at h4 ⊢
    omega
  · have h9 : dN (4 * j + 3 + 9) + 2 ^ (4 * (j + 2) + 3) + 1 = 2 ^ (4 * (j + 2) + 4 + 1) := (q_v (j + 2)).1
    rw [show (2 : ℕ) ^ (4 * (j + 2) + 4 + 1) = 8192 * 2 ^ (4 * j) by ring, show (2 : ℕ) ^ (4 * (j + 2) + 3) = 2048 * 2 ^ (4 * j) by ring] at h9
    have h8 : dN (4 * j + 3 + 8) + 2 ^ (4 * (j + 1) + 4) + 1 = 2 ^ (4 * (j + 1) + 7 + 1) := (q_v (j + 1)).2.2.2
    rw [show (2 : ℕ) ^ (4 * (j + 1) + 7 + 1) = 4096 * 2 ^ (4 * j) by ring, show (2 : ℕ) ^ (4 * (j + 1) + 4) = 256 * 2 ^ (4 * j) by ring] at h8
    have h5 : dN (4 * j + 3 + 5) + 2 ^ (4 * (j + 1) + 3) + 1 = 2 ^ (4 * (j + 1) + 4 + 1) := (q_v (j + 1)).1
    rw [show (2 : ℕ) ^ (4 * (j + 1) + 4 + 1) = 512 * 2 ^ (4 * j) by ring, show (2 : ℕ) ^ (4 * (j + 1) + 3) = 128 * 2 ^ (4 * j) by ring] at h5
    have h4 : dN (4 * j + 3 + 4) + 2 ^ (4 * j + 4) + 1 = 2 ^ (4 * j + 7 + 1) := (q_v j).2.2.2
    rw [show (2 : ℕ) ^ (4 * j + 7 + 1) = 256 * 2 ^ (4 * j) by ring, show (2 : ℕ) ^ (4 * j + 4) = 16 * 2 ^ (4 * j) by ring] at h4
    generalize (2 : ℕ) ^ (4 * j) = P at h9 h8 h5 h4
    generalize dN (4 * j + 3 + 9) = d9 at h9 ⊢
    generalize dN (4 * j + 3 + 8) = d8 at h8 ⊢
    generalize dN (4 * j + 3 + 5) = d5 at h5 ⊢
    generalize dN (4 * j + 3 + 4) = d4 at h4 ⊢
    omega

end A284481Corrected

open OMA.S_oeis_a284481 A284481Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a284481.main := by
  refine ⟨?_, ?_⟩
  · have el : ∀ S : PowerSeries ℤ, S * ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) : PowerSeries ℤ) =
        C (1 : ℤ) * (S * X ^ 0) + C (-1 : ℤ) * (S * X ^ 1) + C (-16 : ℤ) * (S * X ^ 4) + C (16 : ℤ) * (S * X ^ 5) := by
      intro S
      simp only [map_neg, map_one, map_ofNat]
      ring
    have er : (1 + 2 * X + 2 * X ^ 2 + 10 * X ^ 3 - 8 * X ^ 4 + 8 * X ^ 5 - 16 * X ^ 7 + 16 * X ^ 8 : PowerSeries ℤ) =
        C (1 : ℤ) * X ^ 0 + C (2 : ℤ) * X ^ 1 + C (2 : ℤ) * X ^ 2 + C (10 : ℤ) * X ^ 3 + C (-8 : ℤ) * X ^ 4 + C (8 : ℤ) * X ^ 5 + C (-16 : ℤ) * X ^ 7 + C (16 : ℤ) * X ^ 8 := by
      simp only [map_neg, map_one, map_ofNat]
      ring
    rw [el, er]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
    rcases Nat.lt_or_ge n 9 with h | h
    · interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
      have e1 : m + 9 - 1 = m + 8 := by omega
      have e2 : m + 9 - 2 = m + 7 := by omega
      have e3 : m + 9 - 3 = m + 6 := by omega
      have e4 : m + 9 - 4 = m + 5 := by omega
      have e5 : m + 9 - 5 = m + 4 := by omega
      have e7 : m + 9 - 7 = m + 2 := by omega
      have e8 : m + 9 - 8 = m + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e7, e8]
      have hr := q_rec m
      norm_num [coeff_C]
      linarith
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have e1 : m + 9 - 1 = m + 8 := by omega
    have e4 : m + 9 - 4 = m + 5 := by omega
    have e5 : m + 9 - 5 = m + 4 := by omega
    rw [e1, e4, e5]
    exact q_rec m

