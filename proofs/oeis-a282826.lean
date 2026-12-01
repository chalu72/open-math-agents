import OMAStatements.S_oeis_a282826

import Mathlib

/-!
# OEIS A282826 (2D Rule 521, x-axis): g.f. and recurrence for n > 17

Strip invariant along the x-axis: a static part of period 8 behind a tip of 11 cells with period 8 in time, started at
stage 12 after explicitly listed cells; the digit strings give the g.f. and the recurrence.
-/

namespace A282826Corrected
open OMA.S_oeis_a282826 PowerSeries

/-- The local rule: bit `c + 2 s` of 521, where `s` is the number of ON neighbours. -/
def nx (c l r d u : Bool) : Bool :=
  Nat.testBit 521 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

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

/-- One step at a cell of the row `y = 6`. -/
lemma q_loc6 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 6 = c)
    (hl : state t (x - 1) 6 = l) (hr : state t (x + 1) 6 = r) (hd : state t x 5 = d)
    (hu : state t x 7 = u) : state (t + 1) x 6 = nx c l r d u := by
  rw [q_succ, show (6 : ℤ) - 1 = 5 by norm_num, show (6 : ℤ) + 1 = 7 by norm_num, hc, hl, hr,
    hd, hu]

/-- One step at a cell of the row `y = 7`. -/
lemma q_loc7 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 7 = c)
    (hl : state t (x - 1) 7 = l) (hr : state t (x + 1) 7 = r) (hd : state t x 6 = d)
    (hu : state t x 8 = u) : state (t + 1) x 7 = nx c l r d u := by
  rw [q_succ, show (7 : ℤ) - 1 = 6 by norm_num, show (7 : ℤ) + 1 = 8 by norm_num, hc, hl, hr,
    hd, hu]

/-- Cells above the light-cone edge, in tip coordinates. -/
lemma q_farT (t : ℕ) (hp : 1 ≤ t) (k y : ℤ) (h : k < y) : state t ((t : ℤ) - k) y = true :=
  q_far t hp _ _ (by omega)

/-- One step at the axis cell `(t + 1 - b, 0)`, in tip coordinates (`a = b - 1`, `c = b - 2`). -/
lemma q_g0 (t : ℕ) (a b c : ℤ) (hb : b = a + 1) (hc : a = c + 1) (cc l r u : Bool)
    (h1 : state t ((t : ℤ) - a) 0 = cc) (h2 : state t ((t : ℤ) - b) 0 = l)
    (h3 : state t ((t : ℤ) - c) 0 = r) (h4 : state t ((t : ℤ) - a) 1 = u) :
    state (t + 1) (((t + 1 : ℕ) : ℤ) - b) 0 = nx cc l r u u := by
  have e1 : ((t + 1 : ℕ) : ℤ) - b = (t : ℤ) - a := by push_cast; omega
  have e2 : (t : ℤ) - a - 1 = (t : ℤ) - b := by omega
  have e3 : (t : ℤ) - a + 1 = (t : ℤ) - c := by omega
  rw [e1]
  exact q_loc0 t _ _ _ _ _ h1 (by rw [e2]; exact h2) (by rw [e3]; exact h3) h4

lemma q_g1 (t : ℕ) (a b c : ℤ) (hb : b = a + 1) (hc : a = c + 1) (cc l r d u : Bool)
    (h1 : state t ((t : ℤ) - a) 1 = cc) (h2 : state t ((t : ℤ) - b) 1 = l)
    (h3 : state t ((t : ℤ) - c) 1 = r) (h4 : state t ((t : ℤ) - a) 0 = d)
    (h5 : state t ((t : ℤ) - a) 2 = u) :
    state (t + 1) (((t + 1 : ℕ) : ℤ) - b) 1 = nx cc l r d u := by
  have e1 : ((t + 1 : ℕ) : ℤ) - b = (t : ℤ) - a := by push_cast; omega
  have e2 : (t : ℤ) - a - 1 = (t : ℤ) - b := by omega
  have e3 : (t : ℤ) - a + 1 = (t : ℤ) - c := by omega
  rw [e1]
  exact q_loc1 t _ _ _ _ _ _ h1 (by rw [e2]; exact h2) (by rw [e3]; exact h3) h4 h5

lemma q_g2 (t : ℕ) (a b c : ℤ) (hb : b = a + 1) (hc : a = c + 1) (cc l r d u : Bool)
    (h1 : state t ((t : ℤ) - a) 2 = cc) (h2 : state t ((t : ℤ) - b) 2 = l)
    (h3 : state t ((t : ℤ) - c) 2 = r) (h4 : state t ((t : ℤ) - a) 1 = d)
    (h5 : state t ((t : ℤ) - a) 3 = u) :
    state (t + 1) (((t + 1 : ℕ) : ℤ) - b) 2 = nx cc l r d u := by
  have e1 : ((t + 1 : ℕ) : ℤ) - b = (t : ℤ) - a := by push_cast; omega
  have e2 : (t : ℤ) - a - 1 = (t : ℤ) - b := by omega
  have e3 : (t : ℤ) - a + 1 = (t : ℤ) - c := by omega
  rw [e1]
  exact q_loc2 t _ _ _ _ _ _ h1 (by rw [e2]; exact h2) (by rw [e3]; exact h3) h4 h5

lemma q_g3 (t : ℕ) (a b c : ℤ) (hb : b = a + 1) (hc : a = c + 1) (cc l r d u : Bool)
    (h1 : state t ((t : ℤ) - a) 3 = cc) (h2 : state t ((t : ℤ) - b) 3 = l)
    (h3 : state t ((t : ℤ) - c) 3 = r) (h4 : state t ((t : ℤ) - a) 2 = d)
    (h5 : state t ((t : ℤ) - a) 4 = u) :
    state (t + 1) (((t + 1 : ℕ) : ℤ) - b) 3 = nx cc l r d u := by
  have e1 : ((t + 1 : ℕ) : ℤ) - b = (t : ℤ) - a := by push_cast; omega
  have e2 : (t : ℤ) - a - 1 = (t : ℤ) - b := by omega
  have e3 : (t : ℤ) - a + 1 = (t : ℤ) - c := by omega
  rw [e1]
  exact q_loc3 t _ _ _ _ _ _ h1 (by rw [e2]; exact h2) (by rw [e3]; exact h3) h4 h5

lemma q_g4 (t : ℕ) (a b c : ℤ) (hb : b = a + 1) (hc : a = c + 1) (cc l r d u : Bool)
    (h1 : state t ((t : ℤ) - a) 4 = cc) (h2 : state t ((t : ℤ) - b) 4 = l)
    (h3 : state t ((t : ℤ) - c) 4 = r) (h4 : state t ((t : ℤ) - a) 3 = d)
    (h5 : state t ((t : ℤ) - a) 5 = u) :
    state (t + 1) (((t + 1 : ℕ) : ℤ) - b) 4 = nx cc l r d u := by
  have e1 : ((t + 1 : ℕ) : ℤ) - b = (t : ℤ) - a := by push_cast; omega
  have e2 : (t : ℤ) - a - 1 = (t : ℤ) - b := by omega
  have e3 : (t : ℤ) - a + 1 = (t : ℤ) - c := by omega
  rw [e1]
  exact q_loc4 t _ _ _ _ _ _ h1 (by rw [e2]; exact h2) (by rw [e3]; exact h3) h4 h5

lemma q_g5 (t : ℕ) (a b c : ℤ) (hb : b = a + 1) (hc : a = c + 1) (cc l r d u : Bool)
    (h1 : state t ((t : ℤ) - a) 5 = cc) (h2 : state t ((t : ℤ) - b) 5 = l)
    (h3 : state t ((t : ℤ) - c) 5 = r) (h4 : state t ((t : ℤ) - a) 4 = d)
    (h5 : state t ((t : ℤ) - a) 6 = u) :
    state (t + 1) (((t + 1 : ℕ) : ℤ) - b) 5 = nx cc l r d u := by
  have e1 : ((t + 1 : ℕ) : ℤ) - b = (t : ℤ) - a := by push_cast; omega
  have e2 : (t : ℤ) - a - 1 = (t : ℤ) - b := by omega
  have e3 : (t : ℤ) - a + 1 = (t : ℤ) - c := by omega
  rw [e1]
  exact q_loc5 t _ _ _ _ _ _ h1 (by rw [e2]; exact h2) (by rw [e3]; exact h3) h4 h5

lemma q_g6 (t : ℕ) (a b c : ℤ) (hb : b = a + 1) (hc : a = c + 1) (cc l r d u : Bool)
    (h1 : state t ((t : ℤ) - a) 6 = cc) (h2 : state t ((t : ℤ) - b) 6 = l)
    (h3 : state t ((t : ℤ) - c) 6 = r) (h4 : state t ((t : ℤ) - a) 5 = d)
    (h5 : state t ((t : ℤ) - a) 7 = u) :
    state (t + 1) (((t + 1 : ℕ) : ℤ) - b) 6 = nx cc l r d u := by
  have e1 : ((t + 1 : ℕ) : ℤ) - b = (t : ℤ) - a := by push_cast; omega
  have e2 : (t : ℤ) - a - 1 = (t : ℤ) - b := by omega
  have e3 : (t : ℤ) - a + 1 = (t : ℤ) - c := by omega
  rw [e1]
  exact q_loc6 t _ _ _ _ _ _ h1 (by rw [e2]; exact h2) (by rw [e3]; exact h3) h4 h5

lemma q_g7 (t : ℕ) (a b c : ℤ) (hb : b = a + 1) (hc : a = c + 1) (cc l r d u : Bool)
    (h1 : state t ((t : ℤ) - a) 7 = cc) (h2 : state t ((t : ℤ) - b) 7 = l)
    (h3 : state t ((t : ℤ) - c) 7 = r) (h4 : state t ((t : ℤ) - a) 6 = d)
    (h5 : state t ((t : ℤ) - a) 8 = u) :
    state (t + 1) (((t + 1 : ℕ) : ℤ) - b) 7 = nx cc l r d u := by
  have e1 : ((t + 1 : ℕ) : ℤ) - b = (t : ℤ) - a := by push_cast; omega
  have e2 : (t : ℤ) - a - 1 = (t : ℤ) - b := by omega
  have e3 : (t : ℤ) - a + 1 = (t : ℤ) - c := by omega
  rw [e1]
  exact q_loc7 t _ _ _ _ _ _ h1 (by rw [e2]; exact h2) (by rw [e3]; exact h3) h4 h5

/-- The tip at times `t ≡ 0 (mod 8)`, `t ≥ 12`; `k:v` stands for the cell `(t - k, y)`. row 0: 12:OFF, 11:OFF, 10:OFF, 9:ON, 8:ON, 7:OFF, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:OFF, 0:OFF; row 1: 12:ON, 11:ON, 10:OFF, 9:OFF, 8:OFF, 7:OFF, 6:OFF, 5:ON, 4:ON, 3:ON, 2:OFF, 1:OFF; row 2: 12:OFF, 11:OFF, 7:OFF, 6:ON, 5:ON, 4:ON, 3:OFF, 2:OFF; row 3: 7:ON, 6:ON, 5:ON, 4:OFF, 3:OFF; row 4: 7:ON, 6:ON, 5:OFF, 4:OFF; row 5: 6:OFF, 5:OFF. -/
def Tip0 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 5 = false)

/-- The tip at times `t ≡ 1 (mod 8)`, `t ≥ 12`; `k:v` stands for the cell `(t - k, y)`. row 0: 12:OFF, 11:OFF, 10:ON, 9:ON, 8:OFF, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:OFF, 1:OFF, 0:OFF; row 1: 12:ON, 11:OFF, 10:OFF, 9:OFF, 8:ON, 7:OFF, 6:OFF, 5:ON, 4:OFF, 3:OFF, 2:OFF, 1:OFF; row 2: 12:OFF, 8:OFF, 7:OFF, 6:ON, 5:OFF, 4:OFF, 3:OFF, 2:OFF; row 3: 8:OFF, 7:ON, 6:OFF, 5:OFF, 4:OFF, 3:OFF; row 4: 7:OFF, 6:OFF, 5:OFF, 4:OFF; row 5: 7:OFF, 6:OFF, 5:OFF; row 6: 6:OFF. -/
def Tip1 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 6 = false)

/-- The tip at times `t ≡ 2 (mod 8)`, `t ≥ 12`; `k:v` stands for the cell `(t - k, y)`. row 0: 12:OFF, 11:ON, 10:ON, 9:OFF, 8:ON, 7:OFF, 6:ON, 5:OFF, 4:ON, 3:OFF, 2:ON, 1:OFF, 0:OFF; row 1: 12:OFF, 11:OFF, 10:OFF, 8:OFF, 7:OFF, 6:ON, 5:OFF, 4:OFF, 3:ON, 2:OFF; row 2: 9:OFF, 8:OFF, 7:OFF, 6:OFF, 5:ON, 4:ON, 3:OFF, 2:OFF; row 3: 9:OFF, 8:OFF, 7:OFF, 6:ON, 5:ON, 4:OFF; row 4: 8:OFF, 7:ON, 6:ON, 5:OFF, 4:OFF; row 5: 7:ON, 6:OFF, 5:OFF. -/
def Tip2 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 5 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 5 = false)

/-- The tip at times `t ≡ 3 (mod 8)`, `t ≥ 12`; `k:v` stands for the cell `(t - k, y)`. row 0: 12:ON, 11:ON, 10:OFF, 9:OFF, 8:OFF, 7:OFF, 6:OFF, 5:OFF, 4:OFF, 3:OFF, 2:OFF, 1:OFF, 0:OFF; row 1: 12:OFF, 11:OFF, 9:OFF, 8:OFF, 7:ON, 6:OFF, 5:OFF, 4:OFF, 3:OFF, 2:OFF, 1:OFF; row 2: 9:ON, 8:ON, 7:OFF, 6:OFF, 5:ON, 4:OFF, 3:OFF, 2:OFF; row 3: 9:ON, 8:OFF, 7:OFF, 6:OFF, 5:OFF, 3:OFF; row 4: 8:OFF, 7:OFF, 6:OFF, 5:OFF, 4:OFF; row 5: 7:OFF, 6:OFF, 5:OFF; row 6: 6:OFF. -/
def Tip3 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 6 = false)

/-- The tip at times `t ≡ 4 (mod 8)`, `t ≥ 12`; `k:v` stands for the cell `(t - k, y)`. row 0: 12:ON, 11:OFF, 10:ON, 9:ON, 8:OFF, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:OFF, 0:OFF; row 1: 12:OFF, 10:OFF, 9:OFF, 8:OFF, 7:OFF, 6:OFF, 5:ON, 4:ON, 3:ON, 2:OFF, 1:OFF; row 2: 10:OFF, 9:ON, 8:OFF, 7:OFF, 6:OFF, 5:OFF, 4:ON, 3:OFF; row 3: 9:OFF, 8:ON, 7:ON, 6:OFF, 4:OFF, 3:OFF; row 4: 8:ON, 7:ON, 6:ON, 5:OFF, 4:OFF; row 5: 7:ON, 6:OFF. -/
def Tip4 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 5 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 5 = false)

/-- The tip at times `t ≡ 5 (mod 8)`, `t ≥ 12`; `k:v` stands for the cell `(t - k, y)`. row 0: 12:OFF, 11:ON, 10:ON, 9:OFF, 8:ON, 7:OFF, 6:ON, 5:ON, 4:ON, 3:ON, 2:OFF, 1:OFF, 0:OFF; row 1: 11:OFF, 10:OFF, 9:ON, 8:OFF, 7:OFF, 6:OFF, 5:ON, 4:OFF, 3:OFF, 2:OFF, 1:OFF; row 2: 11:OFF, 10:OFF, 9:OFF, 8:OFF, 7:ON, 6:OFF, 5:ON, 4:OFF, 3:OFF, 2:OFF; row 3: 10:OFF, 8:OFF, 7:OFF, 5:OFF, 4:OFF, 3:OFF; row 4: 8:ON, 7:ON, 6:OFF, 5:OFF, 4:OFF; row 5: 5:OFF. -/
def Tip5 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 5 = false)

/-- The tip at times `t ≡ 6 (mod 8)`, `t ≥ 12`; `k:v` stands for the cell `(t - k, y)`. row 0: 12:ON, 11:ON, 10:OFF, 9:OFF, 8:OFF, 7:ON, 6:ON, 5:OFF, 4:ON, 3:OFF, 2:ON, 1:OFF, 0:OFF; row 1: 12:OFF, 11:OFF, 10:OFF, 9:OFF, 8:OFF, 7:OFF, 6:OFF, 5:OFF, 4:OFF, 3:ON, 2:OFF, 1:OFF; row 2: 11:ON, 10:OFF, 9:OFF, 8:OFF, 7:OFF, 5:OFF, 4:ON, 3:OFF; row 3: 9:OFF, 8:OFF, 6:OFF, 5:ON, 4:OFF, 3:OFF; row 4: 7:OFF, 6:ON, 5:OFF, 4:OFF; row 5: 6:OFF. -/
def Tip6 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 5 = false)

/-- The tip at times `t ≡ 7 (mod 8)`, `t ≥ 12`; `k:v` stands for the cell `(t - k, y)`. row 0: 12:ON, 11:OFF, 10:ON, 9:OFF, 8:ON, 7:ON, 6:OFF, 5:OFF, 4:OFF, 3:OFF, 2:OFF, 1:OFF, 0:OFF; row 1: 12:OFF, 11:ON, 10:ON, 9:ON, 8:OFF, 7:OFF, 6:ON, 5:OFF, 4:OFF, 3:OFF, 2:OFF, 1:OFF; row 2: 11:OFF, 10:ON, 9:ON, 6:OFF, 5:OFF, 4:OFF, 3:OFF, 2:OFF; row 3: 7:OFF, 6:OFF, 5:OFF, 4:OFF, 3:OFF; row 4: 7:OFF, 6:OFF, 5:OFF, 4:OFF; row 5: 6:OFF, 5:OFF. -/
def Tip7 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 5 = false)

/-- The tip at `t ≡ 0` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip0 (t : ℕ) (hp : 1 ≤ t) (H : Tip0 t) : Tip1 (t + 1) := by
  unfold Tip0 at H
  unfold Tip1
  obtain ⟨h0_12, h0_11, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_12, h1_11, h1_10, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_12, h2_11, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_7, h3_6, h3_5, h3_4, h3_3, h4_7, h4_6, h4_5, h4_4, h5_6, h5_5⟩ := H
  have g0_12 := h0_12 _ rfl
  have g0_11 := h0_11 _ rfl
  have g0_10 := h0_10 _ rfl
  have g0_9 := h0_9 _ rfl
  have g0_8 := h0_8 _ rfl
  have g0_7 := h0_7 _ rfl
  have g0_6 := h0_6 _ rfl
  have g0_5 := h0_5 _ rfl
  have g0_4 := h0_4 _ rfl
  have g0_3 := h0_3 _ rfl
  have g0_2 := h0_2 _ rfl
  have g0_1 := h0_1 _ rfl
  have g0_0 := h0_0 _ rfl
  have g1_12 := h1_12 _ rfl
  have g1_11 := h1_11 _ rfl
  have g1_10 := h1_10 _ rfl
  have g1_9 := h1_9 _ rfl
  have g1_8 := h1_8 _ rfl
  have g1_7 := h1_7 _ rfl
  have g1_6 := h1_6 _ rfl
  have g1_5 := h1_5 _ rfl
  have g1_4 := h1_4 _ rfl
  have g1_3 := h1_3 _ rfl
  have g1_2 := h1_2 _ rfl
  have g1_1 := h1_1 _ rfl
  have g2_12 := h2_12 _ rfl
  have g2_11 := h2_11 _ rfl
  have g2_7 := h2_7 _ rfl
  have g2_6 := h2_6 _ rfl
  have g2_5 := h2_5 _ rfl
  have g2_4 := h2_4 _ rfl
  have g2_3 := h2_3 _ rfl
  have g2_2 := h2_2 _ rfl
  have g3_7 := h3_7 _ rfl
  have g3_6 := h3_6 _ rfl
  have g3_5 := h3_5 _ rfl
  have g3_4 := h3_4 _ rfl
  have g3_3 := h3_3 _ rfl
  have g4_7 := h4_7 _ rfl
  have g4_6 := h4_6 _ rfl
  have g4_5 := h4_5 _ rfl
  have g4_4 := h4_4 _ rfl
  have g5_6 := h5_6 _ rfl
  have g5_5 := h5_5 _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    subst hx
    exact (q_g0 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ g0_11 g0_12 g0_10 g1_11).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ g0_10 g0_11 g0_9 g1_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ g0_9 g0_10 g0_8 g1_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ g0_8 g0_9 g0_7 g1_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ g0_7 g0_8 g0_6 g1_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ g0_6 g0_7 g0_5 g1_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ g0_5 g0_6 g0_4 g1_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ g0_4 g0_5 g0_3 g1_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ g0_3 g0_4 g0_2 g1_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ g0_2 g0_3 g0_1 g1_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ g0_1 g0_2 g0_0 g1_1).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ g0_0 g0_1 (q_farT t hp (-1) 0 (by norm_num)) (q_farT t hp 0 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t (-1) 0 (-2) (by norm_num) (by norm_num) _ _ _ _ (q_farT t hp (-1) 0 (by norm_num)) g0_0 (q_farT t hp (-2) 0 (by norm_num)) (q_farT t hp (-1) 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ _ g1_11 g1_12 g1_10 g0_11 g2_11).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g1 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g1_10 g1_11 g1_9 g0_10 rfl]
    generalize state t ((t : ℤ) - 10) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g1_9 g1_10 g1_8 g0_9 rfl]
    generalize state t ((t : ℤ) - 9) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g1_8 g1_9 g1_7 g0_8 rfl]
    generalize state t ((t : ℤ) - 8) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g1 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g1_7 g1_8 g1_6 g0_7 g2_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g1_6 g1_7 g1_5 g0_6 g2_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g1_5 g1_6 g1_4 g0_5 g2_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g1_4 g1_5 g1_3 g0_4 g2_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g1_3 g1_4 g1_2 g0_3 g2_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g1_2 g1_3 g1_1 g0_2 g2_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ g1_1 g1_2 (q_farT t hp 0 1 (by norm_num)) g0_1 (q_farT t hp 1 2 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 0 1 (by norm_num)) g1_1 (q_farT t hp (-1) 1 (by norm_num)) g0_0 (q_farT t hp 0 2 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ _ g2_11 g2_12 rfl g1_11 rfl]
    generalize state t ((t : ℤ) - 10) 2 = u0
    generalize state t ((t : ℤ) - 11) 3 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    rw [q_g2 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g2_7 rfl g2_6 g1_7 g3_7]
    generalize state t ((t : ℤ) - 8) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g2_6 g2_7 g2_5 g1_6 g3_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g2_5 g2_6 g2_4 g1_5 g3_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g2_4 g2_5 g2_3 g1_4 g3_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g2_3 g2_4 g2_2 g1_3 g3_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g2_2 g2_3 (q_farT t hp 1 2 (by norm_num)) g1_2 (q_farT t hp 2 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 1 2 (by norm_num)) g2_2 (q_farT t hp 0 2 (by norm_num)) g1_1 (q_farT t hp 1 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g3 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g3_7 rfl g3_6 g2_7 g4_7]
    generalize state t ((t : ℤ) - 8) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g3 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g3_6 g3_7 g3_5 g2_6 g4_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g3_5 g3_6 g3_4 g2_5 g4_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g3_4 g3_5 g3_3 g2_4 g4_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g3_3 g3_4 (q_farT t hp 2 3 (by norm_num)) g2_3 (q_farT t hp 3 4 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 2 3 (by norm_num)) g3_3 (q_farT t hp 1 3 (by norm_num)) g2_2 (q_farT t hp 2 4 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g4_6 g4_7 g4_5 g3_6 g5_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g4_5 g4_6 g4_4 g3_5 g5_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g4_4 g4_5 (q_farT t hp 3 4 (by norm_num)) g3_4 (q_farT t hp 4 5 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 3 4 (by norm_num)) g4_4 (q_farT t hp 2 4 (by norm_num)) g3_3 (q_farT t hp 3 5 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g5 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g5_6 rfl g5_5 g4_6 rfl]
    generalize state t ((t : ℤ) - 7) 5 = u0
    generalize state t ((t : ℤ) - 6) 6 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    exact (q_g5 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g5_5 g5_6 (q_farT t hp 4 5 (by norm_num)) g4_5 (q_farT t hp 5 6 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g5 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 4 5 (by norm_num)) g5_5 (q_farT t hp 3 5 (by norm_num)) g4_4 (q_farT t hp 4 6 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g6 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 5 6 (by norm_num)) rfl (q_farT t hp 4 6 (by norm_num)) g5_5 (q_farT t hp 5 7 (by norm_num))]
    generalize state t ((t : ℤ) - 6) 6 = u0
    cases u0 <;> decide

/-- The tip at `t ≡ 1` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip1 (t : ℕ) (hp : 1 ≤ t) (H : Tip1 t) : Tip2 (t + 1) := by
  unfold Tip1 at H
  unfold Tip2
  obtain ⟨h0_12, h0_11, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_12, h1_11, h1_10, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, -, h2_8, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_8, h3_7, h3_6, h3_5, h3_4, h3_3, h4_7, h4_6, h4_5, h4_4, h5_7, h5_6, h5_5, h6_6⟩ := H
  have g0_12 := h0_12 _ rfl
  have g0_11 := h0_11 _ rfl
  have g0_10 := h0_10 _ rfl
  have g0_9 := h0_9 _ rfl
  have g0_8 := h0_8 _ rfl
  have g0_7 := h0_7 _ rfl
  have g0_6 := h0_6 _ rfl
  have g0_5 := h0_5 _ rfl
  have g0_4 := h0_4 _ rfl
  have g0_3 := h0_3 _ rfl
  have g0_2 := h0_2 _ rfl
  have g0_1 := h0_1 _ rfl
  have g0_0 := h0_0 _ rfl
  have g1_12 := h1_12 _ rfl
  have g1_11 := h1_11 _ rfl
  have g1_10 := h1_10 _ rfl
  have g1_9 := h1_9 _ rfl
  have g1_8 := h1_8 _ rfl
  have g1_7 := h1_7 _ rfl
  have g1_6 := h1_6 _ rfl
  have g1_5 := h1_5 _ rfl
  have g1_4 := h1_4 _ rfl
  have g1_3 := h1_3 _ rfl
  have g1_2 := h1_2 _ rfl
  have g1_1 := h1_1 _ rfl
  have g2_8 := h2_8 _ rfl
  have g2_7 := h2_7 _ rfl
  have g2_6 := h2_6 _ rfl
  have g2_5 := h2_5 _ rfl
  have g2_4 := h2_4 _ rfl
  have g2_3 := h2_3 _ rfl
  have g2_2 := h2_2 _ rfl
  have g3_8 := h3_8 _ rfl
  have g3_7 := h3_7 _ rfl
  have g3_6 := h3_6 _ rfl
  have g3_5 := h3_5 _ rfl
  have g3_4 := h3_4 _ rfl
  have g3_3 := h3_3 _ rfl
  have g4_7 := h4_7 _ rfl
  have g4_6 := h4_6 _ rfl
  have g4_5 := h4_5 _ rfl
  have g4_4 := h4_4 _ rfl
  have g5_7 := h5_7 _ rfl
  have g5_6 := h5_6 _ rfl
  have g5_5 := h5_5 _ rfl
  have g6_6 := h6_6 _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    subst hx
    exact (q_g0 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ g0_11 g0_12 g0_10 g1_11).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ g0_10 g0_11 g0_9 g1_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ g0_9 g0_10 g0_8 g1_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ g0_8 g0_9 g0_7 g1_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ g0_7 g0_8 g0_6 g1_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ g0_6 g0_7 g0_5 g1_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ g0_5 g0_6 g0_4 g1_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ g0_4 g0_5 g0_3 g1_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ g0_3 g0_4 g0_2 g1_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ g0_2 g0_3 g0_1 g1_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ g0_1 g0_2 g0_0 g1_1).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ g0_0 g0_1 (q_farT t hp (-1) 0 (by norm_num)) (q_farT t hp 0 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t (-1) 0 (-2) (by norm_num) (by norm_num) _ _ _ _ (q_farT t hp (-1) 0 (by norm_num)) g0_0 (q_farT t hp (-2) 0 (by norm_num)) (q_farT t hp (-1) 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g1 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ _ g1_11 g1_12 g1_10 g0_11 rfl]
    generalize state t ((t : ℤ) - 11) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g1_10 g1_11 g1_9 g0_10 rfl]
    generalize state t ((t : ℤ) - 10) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g1_9 g1_10 g1_8 g0_9 rfl]
    generalize state t ((t : ℤ) - 9) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g1 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g1_7 g1_8 g1_6 g0_7 g2_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g1_6 g1_7 g1_5 g0_6 g2_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g1_5 g1_6 g1_4 g0_5 g2_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g1_4 g1_5 g1_3 g0_4 g2_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g1_3 g1_4 g1_2 g0_3 g2_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g1_2 g1_3 g1_1 g0_2 g2_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ g1_1 g1_2 (q_farT t hp 0 1 (by norm_num)) g0_1 (q_farT t hp 1 2 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g2_8 rfl g2_7 g1_8 g3_8]
    generalize state t ((t : ℤ) - 9) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g2_7 g2_8 g2_6 g1_7 g3_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g2_6 g2_7 g2_5 g1_6 g3_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g2_5 g2_6 g2_4 g1_5 g3_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g2_4 g2_5 g2_3 g1_4 g3_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g2_3 g2_4 g2_2 g1_3 g3_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g2_2 g2_3 (q_farT t hp 1 2 (by norm_num)) g1_2 (q_farT t hp 2 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 1 2 (by norm_num)) g2_2 (q_farT t hp 0 2 (by norm_num)) g1_1 (q_farT t hp 1 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g3 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g3_8 rfl g3_7 g2_8 rfl]
    generalize state t ((t : ℤ) - 9) 3 = u0
    generalize state t ((t : ℤ) - 8) 4 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    exact (q_g3 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g3_7 g3_8 g3_6 g2_7 g4_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g3_6 g3_7 g3_5 g2_6 g4_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g3_5 g3_6 g3_4 g2_5 g4_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g3_4 g3_5 g3_3 g2_4 g4_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g3_3 g3_4 (q_farT t hp 2 3 (by norm_num)) g2_3 (q_farT t hp 3 4 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g4 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g4_7 rfl g4_6 g3_7 g5_7]
    generalize state t ((t : ℤ) - 8) 4 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g4 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g4_6 g4_7 g4_5 g3_6 g5_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g4_5 g4_6 g4_4 g3_5 g5_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g4_4 g4_5 (q_farT t hp 3 4 (by norm_num)) g3_4 (q_farT t hp 4 5 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 3 4 (by norm_num)) g4_4 (q_farT t hp 2 4 (by norm_num)) g3_3 (q_farT t hp 3 5 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g5 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g5_6 g5_7 g5_5 g4_6 g6_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g5 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g5_5 g5_6 (q_farT t hp 4 5 (by norm_num)) g4_5 (q_farT t hp 5 6 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g5 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 4 5 (by norm_num)) g5_5 (q_farT t hp 3 5 (by norm_num)) g4_4 (q_farT t hp 4 6 (by norm_num))).trans (by decide)

/-- The tip at `t ≡ 2` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip2 (t : ℕ) (hp : 1 ≤ t) (H : Tip2 t) : Tip3 (t + 1) := by
  unfold Tip2 at H
  unfold Tip3
  obtain ⟨h0_12, h0_11, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_12, h1_11, h1_10, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h2_9, h2_8, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_9, h3_8, h3_7, h3_6, h3_5, h3_4, h4_8, h4_7, h4_6, h4_5, h4_4, h5_7, h5_6, h5_5⟩ := H
  have g0_12 := h0_12 _ rfl
  have g0_11 := h0_11 _ rfl
  have g0_10 := h0_10 _ rfl
  have g0_9 := h0_9 _ rfl
  have g0_8 := h0_8 _ rfl
  have g0_7 := h0_7 _ rfl
  have g0_6 := h0_6 _ rfl
  have g0_5 := h0_5 _ rfl
  have g0_4 := h0_4 _ rfl
  have g0_3 := h0_3 _ rfl
  have g0_2 := h0_2 _ rfl
  have g0_1 := h0_1 _ rfl
  have g0_0 := h0_0 _ rfl
  have g1_12 := h1_12 _ rfl
  have g1_11 := h1_11 _ rfl
  have g1_10 := h1_10 _ rfl
  have g1_8 := h1_8 _ rfl
  have g1_7 := h1_7 _ rfl
  have g1_6 := h1_6 _ rfl
  have g1_5 := h1_5 _ rfl
  have g1_4 := h1_4 _ rfl
  have g1_3 := h1_3 _ rfl
  have g1_2 := h1_2 _ rfl
  have g2_9 := h2_9 _ rfl
  have g2_8 := h2_8 _ rfl
  have g2_7 := h2_7 _ rfl
  have g2_6 := h2_6 _ rfl
  have g2_5 := h2_5 _ rfl
  have g2_4 := h2_4 _ rfl
  have g2_3 := h2_3 _ rfl
  have g2_2 := h2_2 _ rfl
  have g3_9 := h3_9 _ rfl
  have g3_8 := h3_8 _ rfl
  have g3_7 := h3_7 _ rfl
  have g3_6 := h3_6 _ rfl
  have g3_5 := h3_5 _ rfl
  have g3_4 := h3_4 _ rfl
  have g4_8 := h4_8 _ rfl
  have g4_7 := h4_7 _ rfl
  have g4_6 := h4_6 _ rfl
  have g4_5 := h4_5 _ rfl
  have g4_4 := h4_4 _ rfl
  have g5_7 := h5_7 _ rfl
  have g5_6 := h5_6 _ rfl
  have g5_5 := h5_5 _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    subst hx
    exact (q_g0 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ g0_11 g0_12 g0_10 g1_11).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ g0_10 g0_11 g0_9 g1_10).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g0 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ g0_9 g0_10 g0_8 rfl]
    generalize state t ((t : ℤ) - 9) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g0 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ g0_8 g0_9 g0_7 g1_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ g0_7 g0_8 g0_6 g1_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ g0_6 g0_7 g0_5 g1_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ g0_5 g0_6 g0_4 g1_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ g0_4 g0_5 g0_3 g1_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ g0_3 g0_4 g0_2 g1_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ g0_2 g0_3 g0_1 g1_2).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g0 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ g0_1 g0_2 g0_0 rfl]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g0 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ g0_0 g0_1 (q_farT t hp (-1) 0 (by norm_num)) (q_farT t hp 0 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t (-1) 0 (-2) (by norm_num) (by norm_num) _ _ _ _ (q_farT t hp (-1) 0 (by norm_num)) g0_0 (q_farT t hp (-2) 0 (by norm_num)) (q_farT t hp (-1) 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g1 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ _ g1_11 g1_12 g1_10 g0_11 rfl]
    generalize state t ((t : ℤ) - 11) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g1_10 g1_11 rfl g0_10 rfl]
    generalize state t ((t : ℤ) - 9) 1 = u0
    generalize state t ((t : ℤ) - 10) 2 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g1_8 rfl g1_7 g0_8 g2_8]
    generalize state t ((t : ℤ) - 9) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g1 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g1_7 g1_8 g1_6 g0_7 g2_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g1_6 g1_7 g1_5 g0_6 g2_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g1_5 g1_6 g1_4 g0_5 g2_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g1_4 g1_5 g1_3 g0_4 g2_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g1_3 g1_4 g1_2 g0_3 g2_3).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g1 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g1_2 g1_3 rfl g0_2 g2_2]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ rfl g1_2 (q_farT t hp 0 1 (by norm_num)) g0_1 (q_farT t hp 1 2 (by norm_num))]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 0 1 (by norm_num)) rfl (q_farT t hp (-1) 1 (by norm_num)) g0_0 (q_farT t hp 0 2 (by norm_num))]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g2_8 g2_9 g2_7 g1_8 g3_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g2_7 g2_8 g2_6 g1_7 g3_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g2_6 g2_7 g2_5 g1_6 g3_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g2_5 g2_6 g2_4 g1_5 g3_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g2_4 g2_5 g2_3 g1_4 g3_4).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g2_3 g2_4 g2_2 g1_3 rfl]
    generalize state t ((t : ℤ) - 3) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g2_2 g2_3 (q_farT t hp 1 2 (by norm_num)) g1_2 (q_farT t hp 2 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 1 2 (by norm_num)) g2_2 (q_farT t hp 0 2 (by norm_num)) rfl (q_farT t hp 1 3 (by norm_num))]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g3 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g3_8 g3_9 g3_7 g2_8 g4_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g3_7 g3_8 g3_6 g2_7 g4_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g3_6 g3_7 g3_5 g2_6 g4_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g3_5 g3_6 g3_4 g2_5 g4_5).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g3 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g3_4 g3_5 rfl g2_4 g4_4]
    generalize state t ((t : ℤ) - 3) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 2 3 (by norm_num)) rfl (q_farT t hp 1 3 (by norm_num)) g2_2 (q_farT t hp 2 4 (by norm_num))]
    generalize state t ((t : ℤ) - 3) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g4 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g4_7 g4_8 g4_6 g3_7 g5_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g4_6 g4_7 g4_5 g3_6 g5_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g4_5 g4_6 g4_4 g3_5 g5_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g4_4 g4_5 (q_farT t hp 3 4 (by norm_num)) g3_4 (q_farT t hp 4 5 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g4 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 3 4 (by norm_num)) g4_4 (q_farT t hp 2 4 (by norm_num)) rfl (q_farT t hp 3 5 (by norm_num))]
    generalize state t ((t : ℤ) - 3) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g5 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g5_6 g5_7 g5_5 g4_6 rfl]
    generalize state t ((t : ℤ) - 6) 6 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g5 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g5_5 g5_6 (q_farT t hp 4 5 (by norm_num)) g4_5 (q_farT t hp 5 6 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g5 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 4 5 (by norm_num)) g5_5 (q_farT t hp 3 5 (by norm_num)) g4_4 (q_farT t hp 4 6 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g6 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 5 6 (by norm_num)) rfl (q_farT t hp 4 6 (by norm_num)) g5_5 (q_farT t hp 5 7 (by norm_num))]
    generalize state t ((t : ℤ) - 6) 6 = u0
    cases u0 <;> decide

/-- The tip at `t ≡ 3` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip3 (t : ℕ) (hp : 1 ≤ t) (H : Tip3 t) : Tip4 (t + 1) := by
  unfold Tip3 at H
  unfold Tip4
  obtain ⟨h0_12, h0_11, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_12, h1_11, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_9, h2_8, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_9, h3_8, h3_7, h3_6, h3_5, h3_3, h4_8, h4_7, h4_6, h4_5, h4_4, h5_7, h5_6, h5_5, h6_6⟩ := H
  have g0_12 := h0_12 _ rfl
  have g0_11 := h0_11 _ rfl
  have g0_10 := h0_10 _ rfl
  have g0_9 := h0_9 _ rfl
  have g0_8 := h0_8 _ rfl
  have g0_7 := h0_7 _ rfl
  have g0_6 := h0_6 _ rfl
  have g0_5 := h0_5 _ rfl
  have g0_4 := h0_4 _ rfl
  have g0_3 := h0_3 _ rfl
  have g0_2 := h0_2 _ rfl
  have g0_1 := h0_1 _ rfl
  have g0_0 := h0_0 _ rfl
  have g1_12 := h1_12 _ rfl
  have g1_11 := h1_11 _ rfl
  have g1_9 := h1_9 _ rfl
  have g1_8 := h1_8 _ rfl
  have g1_7 := h1_7 _ rfl
  have g1_6 := h1_6 _ rfl
  have g1_5 := h1_5 _ rfl
  have g1_4 := h1_4 _ rfl
  have g1_3 := h1_3 _ rfl
  have g1_2 := h1_2 _ rfl
  have g1_1 := h1_1 _ rfl
  have g2_9 := h2_9 _ rfl
  have g2_8 := h2_8 _ rfl
  have g2_7 := h2_7 _ rfl
  have g2_6 := h2_6 _ rfl
  have g2_5 := h2_5 _ rfl
  have g2_4 := h2_4 _ rfl
  have g2_3 := h2_3 _ rfl
  have g2_2 := h2_2 _ rfl
  have g3_9 := h3_9 _ rfl
  have g3_8 := h3_8 _ rfl
  have g3_7 := h3_7 _ rfl
  have g3_6 := h3_6 _ rfl
  have g3_5 := h3_5 _ rfl
  have g3_3 := h3_3 _ rfl
  have g4_8 := h4_8 _ rfl
  have g4_7 := h4_7 _ rfl
  have g4_6 := h4_6 _ rfl
  have g4_5 := h4_5 _ rfl
  have g4_4 := h4_4 _ rfl
  have g5_7 := h5_7 _ rfl
  have g5_6 := h5_6 _ rfl
  have g5_5 := h5_5 _ rfl
  have g6_6 := h6_6 _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    subst hx
    exact (q_g0 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ g0_11 g0_12 g0_10 g1_11).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g0 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ g0_10 g0_11 g0_9 rfl]
    generalize state t ((t : ℤ) - 10) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g0 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ g0_9 g0_10 g0_8 g1_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ g0_8 g0_9 g0_7 g1_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ g0_7 g0_8 g0_6 g1_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ g0_6 g0_7 g0_5 g1_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ g0_5 g0_6 g0_4 g1_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ g0_4 g0_5 g0_3 g1_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ g0_3 g0_4 g0_2 g1_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ g0_2 g0_3 g0_1 g1_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ g0_1 g0_2 g0_0 g1_1).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ g0_0 g0_1 (q_farT t hp (-1) 0 (by norm_num)) (q_farT t hp 0 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t (-1) 0 (-2) (by norm_num) (by norm_num) _ _ _ _ (q_farT t hp (-1) 0 (by norm_num)) g0_0 (q_farT t hp (-2) 0 (by norm_num)) (q_farT t hp (-1) 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g1 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ _ g1_11 g1_12 rfl g0_11 rfl]
    generalize state t ((t : ℤ) - 10) 1 = u0
    generalize state t ((t : ℤ) - 11) 2 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g1_9 rfl g1_8 g0_9 g2_9]
    generalize state t ((t : ℤ) - 10) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g1 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g1_8 g1_9 g1_7 g0_8 g2_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g1_7 g1_8 g1_6 g0_7 g2_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g1_6 g1_7 g1_5 g0_6 g2_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g1_5 g1_6 g1_4 g0_5 g2_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g1_4 g1_5 g1_3 g0_4 g2_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g1_3 g1_4 g1_2 g0_3 g2_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g1_2 g1_3 g1_1 g0_2 g2_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ g1_1 g1_2 (q_farT t hp 0 1 (by norm_num)) g0_1 (q_farT t hp 1 2 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 0 1 (by norm_num)) g1_1 (q_farT t hp (-1) 1 (by norm_num)) g0_0 (q_farT t hp 0 2 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g2_9 rfl g2_8 g1_9 g3_9]
    generalize state t ((t : ℤ) - 10) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g2_8 g2_9 g2_7 g1_8 g3_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g2_7 g2_8 g2_6 g1_7 g3_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g2_6 g2_7 g2_5 g1_6 g3_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g2_5 g2_6 g2_4 g1_5 g3_5).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g2_4 g2_5 g2_3 g1_4 rfl]
    generalize state t ((t : ℤ) - 4) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g2_3 g2_4 g2_2 g1_3 g3_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g2_2 g2_3 (q_farT t hp 1 2 (by norm_num)) g1_2 (q_farT t hp 2 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g3_8 g3_9 g3_7 g2_8 g4_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g3_7 g3_8 g3_6 g2_7 g4_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g3_6 g3_7 g3_5 g2_6 g4_6).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g3 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g3_5 g3_6 rfl g2_5 g4_5]
    generalize state t ((t : ℤ) - 4) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g3_3 rfl (q_farT t hp 2 3 (by norm_num)) g2_3 (q_farT t hp 3 4 (by norm_num))]
    generalize state t ((t : ℤ) - 4) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g3 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 2 3 (by norm_num)) g3_3 (q_farT t hp 1 3 (by norm_num)) g2_2 (q_farT t hp 2 4 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g4_7 g4_8 g4_6 g3_7 g5_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g4_6 g4_7 g4_5 g3_6 g5_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g4_5 g4_6 g4_4 g3_5 g5_5).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g4 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g4_4 g4_5 (q_farT t hp 3 4 (by norm_num)) rfl (q_farT t hp 4 5 (by norm_num))]
    generalize state t ((t : ℤ) - 4) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g4 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 3 4 (by norm_num)) g4_4 (q_farT t hp 2 4 (by norm_num)) g3_3 (q_farT t hp 3 5 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g5 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g5_6 g5_7 g5_5 g4_6 g6_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g5 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g5_5 g5_6 (q_farT t hp 4 5 (by norm_num)) g4_5 (q_farT t hp 5 6 (by norm_num))).trans (by decide)

/-- The tip at `t ≡ 4` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip4 (t : ℕ) (hp : 1 ≤ t) (H : Tip4 t) : Tip5 (t + 1) := by
  unfold Tip4 at H
  unfold Tip5
  obtain ⟨h0_12, h0_11, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, h1_10, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_10, h2_9, h2_8, h2_7, h2_6, h2_5, h2_4, h2_3, h3_9, h3_8, h3_7, h3_6, h3_4, h3_3, h4_8, h4_7, h4_6, h4_5, h4_4, h5_7, h5_6⟩ := H
  have g0_12 := h0_12 _ rfl
  have g0_11 := h0_11 _ rfl
  have g0_10 := h0_10 _ rfl
  have g0_9 := h0_9 _ rfl
  have g0_8 := h0_8 _ rfl
  have g0_7 := h0_7 _ rfl
  have g0_6 := h0_6 _ rfl
  have g0_5 := h0_5 _ rfl
  have g0_4 := h0_4 _ rfl
  have g0_3 := h0_3 _ rfl
  have g0_2 := h0_2 _ rfl
  have g0_1 := h0_1 _ rfl
  have g0_0 := h0_0 _ rfl
  have g1_10 := h1_10 _ rfl
  have g1_9 := h1_9 _ rfl
  have g1_8 := h1_8 _ rfl
  have g1_7 := h1_7 _ rfl
  have g1_6 := h1_6 _ rfl
  have g1_5 := h1_5 _ rfl
  have g1_4 := h1_4 _ rfl
  have g1_3 := h1_3 _ rfl
  have g1_2 := h1_2 _ rfl
  have g1_1 := h1_1 _ rfl
  have g2_10 := h2_10 _ rfl
  have g2_9 := h2_9 _ rfl
  have g2_8 := h2_8 _ rfl
  have g2_7 := h2_7 _ rfl
  have g2_6 := h2_6 _ rfl
  have g2_5 := h2_5 _ rfl
  have g2_4 := h2_4 _ rfl
  have g2_3 := h2_3 _ rfl
  have g3_9 := h3_9 _ rfl
  have g3_8 := h3_8 _ rfl
  have g3_7 := h3_7 _ rfl
  have g3_6 := h3_6 _ rfl
  have g3_4 := h3_4 _ rfl
  have g3_3 := h3_3 _ rfl
  have g4_8 := h4_8 _ rfl
  have g4_7 := h4_7 _ rfl
  have g4_6 := h4_6 _ rfl
  have g4_5 := h4_5 _ rfl
  have g4_4 := h4_4 _ rfl
  have g5_7 := h5_7 _ rfl
  have g5_6 := h5_6 _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    subst hx
    rw [q_g0 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ g0_11 g0_12 g0_10 rfl]
    generalize state t ((t : ℤ) - 11) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g0 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ g0_10 g0_11 g0_9 g1_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ g0_9 g0_10 g0_8 g1_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ g0_8 g0_9 g0_7 g1_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ g0_7 g0_8 g0_6 g1_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ g0_6 g0_7 g0_5 g1_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ g0_5 g0_6 g0_4 g1_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ g0_4 g0_5 g0_3 g1_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ g0_3 g0_4 g0_2 g1_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ g0_2 g0_3 g0_1 g1_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ g0_1 g0_2 g0_0 g1_1).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ g0_0 g0_1 (q_farT t hp (-1) 0 (by norm_num)) (q_farT t hp 0 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t (-1) 0 (-2) (by norm_num) (by norm_num) _ _ _ _ (q_farT t hp (-1) 0 (by norm_num)) g0_0 (q_farT t hp (-2) 0 (by norm_num)) (q_farT t hp (-1) 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g1 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g1_10 rfl g1_9 g0_10 g2_10]
    generalize state t ((t : ℤ) - 11) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g1 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g1_9 g1_10 g1_8 g0_9 g2_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g1_8 g1_9 g1_7 g0_8 g2_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g1_7 g1_8 g1_6 g0_7 g2_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g1_6 g1_7 g1_5 g0_6 g2_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g1_5 g1_6 g1_4 g0_5 g2_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g1_4 g1_5 g1_3 g0_4 g2_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g1_3 g1_4 g1_2 g0_3 g2_3).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g1 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g1_2 g1_3 g1_1 g0_2 rfl]
    generalize state t ((t : ℤ) - 2) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g1 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ g1_1 g1_2 (q_farT t hp 0 1 (by norm_num)) g0_1 (q_farT t hp 1 2 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 0 1 (by norm_num)) g1_1 (q_farT t hp (-1) 1 (by norm_num)) g0_0 (q_farT t hp 0 2 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g2_10 rfl g2_9 g1_10 rfl]
    generalize state t ((t : ℤ) - 11) 2 = u0
    generalize state t ((t : ℤ) - 10) 3 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g2_9 g2_10 g2_8 g1_9 g3_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g2_8 g2_9 g2_7 g1_8 g3_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g2_7 g2_8 g2_6 g1_7 g3_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g2_6 g2_7 g2_5 g1_6 g3_6).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g2_5 g2_6 g2_4 g1_5 rfl]
    generalize state t ((t : ℤ) - 5) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g2_4 g2_5 g2_3 g1_4 g3_4).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g2_3 g2_4 rfl g1_3 g3_3]
    generalize state t ((t : ℤ) - 2) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g2 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ rfl g2_3 (q_farT t hp 1 2 (by norm_num)) g1_2 (q_farT t hp 2 3 (by norm_num))]
    generalize state t ((t : ℤ) - 2) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g2 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 1 2 (by norm_num)) rfl (q_farT t hp 0 2 (by norm_num)) g1_1 (q_farT t hp 1 3 (by norm_num))]
    generalize state t ((t : ℤ) - 2) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g3_9 rfl g3_8 g2_9 rfl]
    generalize state t ((t : ℤ) - 10) 3 = u0
    generalize state t ((t : ℤ) - 9) 4 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    exact (q_g3 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g3_7 g3_8 g3_6 g2_7 g4_7).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g3 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g3_6 g3_7 rfl g2_6 g4_6]
    generalize state t ((t : ℤ) - 5) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g3_4 rfl g3_3 g2_4 g4_4]
    generalize state t ((t : ℤ) - 5) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g3 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g3_3 g3_4 (q_farT t hp 2 3 (by norm_num)) g2_3 (q_farT t hp 3 4 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g3 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 2 3 (by norm_num)) g3_3 (q_farT t hp 1 3 (by norm_num)) rfl (q_farT t hp 2 4 (by norm_num))]
    generalize state t ((t : ℤ) - 2) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g4 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g4_7 g4_8 g4_6 g3_7 g5_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g4_6 g4_7 g4_5 g3_6 g5_6).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g4 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g4_5 g4_6 g4_4 rfl rfl]
    generalize state t ((t : ℤ) - 5) 3 = u0
    generalize state t ((t : ℤ) - 5) 5 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    exact (q_g4 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g4_4 g4_5 (q_farT t hp 3 4 (by norm_num)) g3_4 (q_farT t hp 4 5 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 3 4 (by norm_num)) g4_4 (q_farT t hp 2 4 (by norm_num)) g3_3 (q_farT t hp 3 5 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g5 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 4 5 (by norm_num)) rfl (q_farT t hp 3 5 (by norm_num)) g4_4 (q_farT t hp 4 6 (by norm_num))]
    generalize state t ((t : ℤ) - 5) 5 = u0
    cases u0 <;> decide

/-- The tip at `t ≡ 5` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip5 (t : ℕ) (hp : 1 ≤ t) (H : Tip5 t) : Tip6 (t + 1) := by
  unfold Tip5 at H
  unfold Tip6
  obtain ⟨h0_12, h0_11, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_11, h1_10, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_11, h2_10, h2_9, h2_8, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_10, h3_8, h3_7, h3_5, h3_4, h3_3, h4_8, h4_7, h4_6, h4_5, h4_4, h5_5⟩ := H
  have g0_12 := h0_12 _ rfl
  have g0_11 := h0_11 _ rfl
  have g0_10 := h0_10 _ rfl
  have g0_9 := h0_9 _ rfl
  have g0_8 := h0_8 _ rfl
  have g0_7 := h0_7 _ rfl
  have g0_6 := h0_6 _ rfl
  have g0_5 := h0_5 _ rfl
  have g0_4 := h0_4 _ rfl
  have g0_3 := h0_3 _ rfl
  have g0_2 := h0_2 _ rfl
  have g0_1 := h0_1 _ rfl
  have g0_0 := h0_0 _ rfl
  have g1_11 := h1_11 _ rfl
  have g1_10 := h1_10 _ rfl
  have g1_9 := h1_9 _ rfl
  have g1_8 := h1_8 _ rfl
  have g1_7 := h1_7 _ rfl
  have g1_6 := h1_6 _ rfl
  have g1_5 := h1_5 _ rfl
  have g1_4 := h1_4 _ rfl
  have g1_3 := h1_3 _ rfl
  have g1_2 := h1_2 _ rfl
  have g1_1 := h1_1 _ rfl
  have g2_11 := h2_11 _ rfl
  have g2_10 := h2_10 _ rfl
  have g2_9 := h2_9 _ rfl
  have g2_8 := h2_8 _ rfl
  have g2_7 := h2_7 _ rfl
  have g2_6 := h2_6 _ rfl
  have g2_5 := h2_5 _ rfl
  have g2_4 := h2_4 _ rfl
  have g2_3 := h2_3 _ rfl
  have g2_2 := h2_2 _ rfl
  have g3_10 := h3_10 _ rfl
  have g3_8 := h3_8 _ rfl
  have g3_7 := h3_7 _ rfl
  have g3_5 := h3_5 _ rfl
  have g3_4 := h3_4 _ rfl
  have g3_3 := h3_3 _ rfl
  have g4_8 := h4_8 _ rfl
  have g4_7 := h4_7 _ rfl
  have g4_6 := h4_6 _ rfl
  have g4_5 := h4_5 _ rfl
  have g4_4 := h4_4 _ rfl
  have g5_5 := h5_5 _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    subst hx
    exact (q_g0 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ g0_11 g0_12 g0_10 g1_11).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ g0_10 g0_11 g0_9 g1_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ g0_9 g0_10 g0_8 g1_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ g0_8 g0_9 g0_7 g1_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ g0_7 g0_8 g0_6 g1_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ g0_6 g0_7 g0_5 g1_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ g0_5 g0_6 g0_4 g1_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ g0_4 g0_5 g0_3 g1_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ g0_3 g0_4 g0_2 g1_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ g0_2 g0_3 g0_1 g1_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ g0_1 g0_2 g0_0 g1_1).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ g0_0 g0_1 (q_farT t hp (-1) 0 (by norm_num)) (q_farT t hp 0 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t (-1) 0 (-2) (by norm_num) (by norm_num) _ _ _ _ (q_farT t hp (-1) 0 (by norm_num)) g0_0 (q_farT t hp (-2) 0 (by norm_num)) (q_farT t hp (-1) 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g1 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ _ g1_11 rfl g1_10 g0_11 g2_11]
    generalize state t ((t : ℤ) - 12) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g1 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g1_10 g1_11 g1_9 g0_10 g2_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g1_9 g1_10 g1_8 g0_9 g2_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g1_8 g1_9 g1_7 g0_8 g2_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g1_7 g1_8 g1_6 g0_7 g2_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g1_6 g1_7 g1_5 g0_6 g2_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g1_5 g1_6 g1_4 g0_5 g2_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g1_4 g1_5 g1_3 g0_4 g2_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g1_3 g1_4 g1_2 g0_3 g2_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g1_2 g1_3 g1_1 g0_2 g2_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ g1_1 g1_2 (q_farT t hp 0 1 (by norm_num)) g0_1 (q_farT t hp 1 2 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 0 1 (by norm_num)) g1_1 (q_farT t hp (-1) 1 (by norm_num)) g0_0 (q_farT t hp 0 2 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g2_10 g2_11 g2_9 g1_10 g3_10).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g2_9 g2_10 g2_8 g1_9 rfl]
    generalize state t ((t : ℤ) - 9) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g2_8 g2_9 g2_7 g1_8 g3_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g2_7 g2_8 g2_6 g1_7 g3_7).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g2_6 g2_7 g2_5 g1_6 rfl]
    generalize state t ((t : ℤ) - 6) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g2_4 g2_5 g2_3 g1_4 g3_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g2_3 g2_4 g2_2 g1_3 g3_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g2_2 g2_3 (q_farT t hp 1 2 (by norm_num)) g1_2 (q_farT t hp 2 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g3 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g3_8 rfl g3_7 g2_8 g4_8]
    generalize state t ((t : ℤ) - 9) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g3_7 g3_8 rfl g2_7 g4_7]
    generalize state t ((t : ℤ) - 6) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g3_5 rfl g3_4 g2_5 g4_5]
    generalize state t ((t : ℤ) - 6) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g3 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g3_4 g3_5 g3_3 g2_4 g4_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g3_3 g3_4 (q_farT t hp 2 3 (by norm_num)) g2_3 (q_farT t hp 3 4 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 2 3 (by norm_num)) g3_3 (q_farT t hp 1 3 (by norm_num)) g2_2 (q_farT t hp 2 4 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g4 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g4_6 g4_7 g4_5 rfl rfl]
    generalize state t ((t : ℤ) - 6) 3 = u0
    generalize state t ((t : ℤ) - 6) 5 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    exact (q_g4 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g4_5 g4_6 g4_4 g3_5 g5_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g4_4 g4_5 (q_farT t hp 3 4 (by norm_num)) g3_4 (q_farT t hp 4 5 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 3 4 (by norm_num)) g4_4 (q_farT t hp 2 4 (by norm_num)) g3_3 (q_farT t hp 3 5 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g5 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g5_5 rfl (q_farT t hp 4 5 (by norm_num)) g4_5 (q_farT t hp 5 6 (by norm_num))]
    generalize state t ((t : ℤ) - 6) 5 = u0
    cases u0 <;> decide

/-- The tip at `t ≡ 6` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip6 (t : ℕ) (hp : 1 ≤ t) (H : Tip6 t) : Tip7 (t + 1) := by
  unfold Tip6 at H
  unfold Tip7
  obtain ⟨h0_12, h0_11, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_12, h1_11, h1_10, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_11, h2_10, h2_9, h2_8, h2_7, h2_5, h2_4, h2_3, h3_9, h3_8, h3_6, h3_5, h3_4, h3_3, h4_7, h4_6, h4_5, h4_4, h5_6⟩ := H
  have g0_12 := h0_12 _ rfl
  have g0_11 := h0_11 _ rfl
  have g0_10 := h0_10 _ rfl
  have g0_9 := h0_9 _ rfl
  have g0_8 := h0_8 _ rfl
  have g0_7 := h0_7 _ rfl
  have g0_6 := h0_6 _ rfl
  have g0_5 := h0_5 _ rfl
  have g0_4 := h0_4 _ rfl
  have g0_3 := h0_3 _ rfl
  have g0_2 := h0_2 _ rfl
  have g0_1 := h0_1 _ rfl
  have g0_0 := h0_0 _ rfl
  have g1_12 := h1_12 _ rfl
  have g1_11 := h1_11 _ rfl
  have g1_10 := h1_10 _ rfl
  have g1_9 := h1_9 _ rfl
  have g1_8 := h1_8 _ rfl
  have g1_7 := h1_7 _ rfl
  have g1_6 := h1_6 _ rfl
  have g1_5 := h1_5 _ rfl
  have g1_4 := h1_4 _ rfl
  have g1_3 := h1_3 _ rfl
  have g1_2 := h1_2 _ rfl
  have g1_1 := h1_1 _ rfl
  have g2_11 := h2_11 _ rfl
  have g2_10 := h2_10 _ rfl
  have g2_9 := h2_9 _ rfl
  have g2_8 := h2_8 _ rfl
  have g2_7 := h2_7 _ rfl
  have g2_5 := h2_5 _ rfl
  have g2_4 := h2_4 _ rfl
  have g2_3 := h2_3 _ rfl
  have g3_9 := h3_9 _ rfl
  have g3_8 := h3_8 _ rfl
  have g3_6 := h3_6 _ rfl
  have g3_5 := h3_5 _ rfl
  have g3_4 := h3_4 _ rfl
  have g3_3 := h3_3 _ rfl
  have g4_7 := h4_7 _ rfl
  have g4_6 := h4_6 _ rfl
  have g4_5 := h4_5 _ rfl
  have g4_4 := h4_4 _ rfl
  have g5_6 := h5_6 _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    subst hx
    exact (q_g0 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ g0_11 g0_12 g0_10 g1_11).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ g0_10 g0_11 g0_9 g1_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ g0_9 g0_10 g0_8 g1_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ g0_8 g0_9 g0_7 g1_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ g0_7 g0_8 g0_6 g1_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ g0_6 g0_7 g0_5 g1_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ g0_5 g0_6 g0_4 g1_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ g0_4 g0_5 g0_3 g1_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ g0_3 g0_4 g0_2 g1_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ g0_2 g0_3 g0_1 g1_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ g0_1 g0_2 g0_0 g1_1).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ g0_0 g0_1 (q_farT t hp (-1) 0 (by norm_num)) (q_farT t hp 0 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t (-1) 0 (-2) (by norm_num) (by norm_num) _ _ _ _ (q_farT t hp (-1) 0 (by norm_num)) g0_0 (q_farT t hp (-2) 0 (by norm_num)) (q_farT t hp (-1) 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ _ g1_11 g1_12 g1_10 g0_11 g2_11).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g1_10 g1_11 g1_9 g0_10 g2_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g1_9 g1_10 g1_8 g0_9 g2_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g1_8 g1_9 g1_7 g0_8 g2_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g1_7 g1_8 g1_6 g0_7 g2_7).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g1 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g1_6 g1_7 g1_5 g0_6 rfl]
    generalize state t ((t : ℤ) - 6) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g1 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g1_5 g1_6 g1_4 g0_5 g2_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g1_4 g1_5 g1_3 g0_4 g2_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g1_3 g1_4 g1_2 g0_3 g2_3).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g1 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g1_2 g1_3 g1_1 g0_2 rfl]
    generalize state t ((t : ℤ) - 2) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g1 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ g1_1 g1_2 (q_farT t hp 0 1 (by norm_num)) g0_1 (q_farT t hp 1 2 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 0 1 (by norm_num)) g1_1 (q_farT t hp (-1) 1 (by norm_num)) g0_0 (q_farT t hp 0 2 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g2_10 g2_11 g2_9 g1_10 rfl]
    generalize state t ((t : ℤ) - 10) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g2_9 g2_10 g2_8 g1_9 g3_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g2_8 g2_9 g2_7 g1_8 g3_8).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g2_5 rfl g2_4 g1_5 g3_5]
    generalize state t ((t : ℤ) - 6) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g2_4 g2_5 g2_3 g1_4 g3_4).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g2_3 g2_4 rfl g1_3 g3_3]
    generalize state t ((t : ℤ) - 2) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g2 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ rfl g2_3 (q_farT t hp 1 2 (by norm_num)) g1_2 (q_farT t hp 2 3 (by norm_num))]
    generalize state t ((t : ℤ) - 2) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g2 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 1 2 (by norm_num)) rfl (q_farT t hp 0 2 (by norm_num)) g1_1 (q_farT t hp 1 3 (by norm_num))]
    generalize state t ((t : ℤ) - 2) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g3_6 rfl g3_5 rfl g4_6]
    generalize state t ((t : ℤ) - 7) 3 = u0
    generalize state t ((t : ℤ) - 6) 2 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    exact (q_g3 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g3_5 g3_6 g3_4 g2_5 g4_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g3_4 g3_5 g3_3 g2_4 g4_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g3_3 g3_4 (q_farT t hp 2 3 (by norm_num)) g2_3 (q_farT t hp 3 4 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g3 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 2 3 (by norm_num)) g3_3 (q_farT t hp 1 3 (by norm_num)) rfl (q_farT t hp 2 4 (by norm_num))]
    generalize state t ((t : ℤ) - 2) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g4 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g4_6 g4_7 g4_5 g3_6 g5_6).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g4 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g4_5 g4_6 g4_4 g3_5 rfl]
    generalize state t ((t : ℤ) - 5) 5 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g4 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g4_4 g4_5 (q_farT t hp 3 4 (by norm_num)) g3_4 (q_farT t hp 4 5 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 3 4 (by norm_num)) g4_4 (q_farT t hp 2 4 (by norm_num)) g3_3 (q_farT t hp 3 5 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g5 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ rfl g5_6 (q_farT t hp 4 5 (by norm_num)) g4_5 (q_farT t hp 5 6 (by norm_num))]
    generalize state t ((t : ℤ) - 5) 5 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g5 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 4 5 (by norm_num)) rfl (q_farT t hp 3 5 (by norm_num)) g4_4 (q_farT t hp 4 6 (by norm_num))]
    generalize state t ((t : ℤ) - 5) 5 = u0
    cases u0 <;> decide

/-- The tip at `t ≡ 7` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip7 (t : ℕ) (hp : 1 ≤ t) (H : Tip7 t) : Tip0 (t + 1) := by
  unfold Tip7 at H
  unfold Tip0
  obtain ⟨h0_12, h0_11, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_12, h1_11, h1_10, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_11, h2_10, h2_9, h2_6, h2_5, h2_4, h2_3, h2_2, h3_7, h3_6, h3_5, h3_4, h3_3, h4_7, h4_6, h4_5, h4_4, h5_6, h5_5⟩ := H
  have g0_12 := h0_12 _ rfl
  have g0_11 := h0_11 _ rfl
  have g0_10 := h0_10 _ rfl
  have g0_9 := h0_9 _ rfl
  have g0_8 := h0_8 _ rfl
  have g0_7 := h0_7 _ rfl
  have g0_6 := h0_6 _ rfl
  have g0_5 := h0_5 _ rfl
  have g0_4 := h0_4 _ rfl
  have g0_3 := h0_3 _ rfl
  have g0_2 := h0_2 _ rfl
  have g0_1 := h0_1 _ rfl
  have g0_0 := h0_0 _ rfl
  have g1_12 := h1_12 _ rfl
  have g1_11 := h1_11 _ rfl
  have g1_10 := h1_10 _ rfl
  have g1_9 := h1_9 _ rfl
  have g1_8 := h1_8 _ rfl
  have g1_7 := h1_7 _ rfl
  have g1_6 := h1_6 _ rfl
  have g1_5 := h1_5 _ rfl
  have g1_4 := h1_4 _ rfl
  have g1_3 := h1_3 _ rfl
  have g1_2 := h1_2 _ rfl
  have g1_1 := h1_1 _ rfl
  have g2_11 := h2_11 _ rfl
  have g2_10 := h2_10 _ rfl
  have g2_9 := h2_9 _ rfl
  have g2_6 := h2_6 _ rfl
  have g2_5 := h2_5 _ rfl
  have g2_4 := h2_4 _ rfl
  have g2_3 := h2_3 _ rfl
  have g2_2 := h2_2 _ rfl
  have g3_7 := h3_7 _ rfl
  have g3_6 := h3_6 _ rfl
  have g3_5 := h3_5 _ rfl
  have g3_4 := h3_4 _ rfl
  have g3_3 := h3_3 _ rfl
  have g4_7 := h4_7 _ rfl
  have g4_6 := h4_6 _ rfl
  have g4_5 := h4_5 _ rfl
  have g4_4 := h4_4 _ rfl
  have g5_6 := h5_6 _ rfl
  have g5_5 := h5_5 _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    subst hx
    exact (q_g0 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ g0_11 g0_12 g0_10 g1_11).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ g0_10 g0_11 g0_9 g1_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ g0_9 g0_10 g0_8 g1_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ g0_8 g0_9 g0_7 g1_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ g0_7 g0_8 g0_6 g1_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ g0_6 g0_7 g0_5 g1_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ g0_5 g0_6 g0_4 g1_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ g0_4 g0_5 g0_3 g1_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ g0_3 g0_4 g0_2 g1_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ g0_2 g0_3 g0_1 g1_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ g0_1 g0_2 g0_0 g1_1).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ g0_0 g0_1 (q_farT t hp (-1) 0 (by norm_num)) (q_farT t hp 0 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t (-1) 0 (-2) (by norm_num) (by norm_num) _ _ _ _ (q_farT t hp (-1) 0 (by norm_num)) g0_0 (q_farT t hp (-2) 0 (by norm_num)) (q_farT t hp (-1) 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ _ g1_11 g1_12 g1_10 g0_11 g2_11).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g1_10 g1_11 g1_9 g0_10 g2_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g1_9 g1_10 g1_8 g0_9 g2_9).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g1 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g1_8 g1_9 g1_7 g0_8 rfl]
    generalize state t ((t : ℤ) - 8) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g1_7 g1_8 g1_6 g0_7 rfl]
    generalize state t ((t : ℤ) - 7) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g1 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g1_6 g1_7 g1_5 g0_6 g2_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g1_5 g1_6 g1_4 g0_5 g2_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g1_4 g1_5 g1_3 g0_4 g2_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g1_3 g1_4 g1_2 g0_3 g2_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g1_2 g1_3 g1_1 g0_2 g2_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ g1_1 g1_2 (q_farT t hp 0 1 (by norm_num)) g0_1 (q_farT t hp 1 2 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 0 1 (by norm_num)) g1_1 (q_farT t hp (-1) 1 (by norm_num)) g0_0 (q_farT t hp 0 2 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ _ g2_11 rfl g2_10 g1_11 rfl]
    generalize state t ((t : ℤ) - 12) 2 = u0
    generalize state t ((t : ℤ) - 11) 3 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    rw [q_g2 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g2_10 g2_11 g2_9 g1_10 rfl]
    generalize state t ((t : ℤ) - 10) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g2 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g2_6 rfl g2_5 g1_6 g3_6]
    generalize state t ((t : ℤ) - 7) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g2_5 g2_6 g2_4 g1_5 g3_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g2_4 g2_5 g2_3 g1_4 g3_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g2_3 g2_4 g2_2 g1_3 g3_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g2_2 g2_3 (q_farT t hp 1 2 (by norm_num)) g1_2 (q_farT t hp 2 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 1 2 (by norm_num)) g2_2 (q_farT t hp 0 2 (by norm_num)) g1_1 (q_farT t hp 1 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g3_6 g3_7 g3_5 g2_6 g4_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g3_5 g3_6 g3_4 g2_5 g4_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g3_4 g3_5 g3_3 g2_4 g4_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g3_3 g3_4 (q_farT t hp 2 3 (by norm_num)) g2_3 (q_farT t hp 3 4 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 2 3 (by norm_num)) g3_3 (q_farT t hp 1 3 (by norm_num)) g2_2 (q_farT t hp 2 4 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g4_6 g4_7 g4_5 g3_6 g5_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g4_5 g4_6 g4_4 g3_5 g5_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g4_4 g4_5 (q_farT t hp 3 4 (by norm_num)) g3_4 (q_farT t hp 4 5 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 3 4 (by norm_num)) g4_4 (q_farT t hp 2 4 (by norm_num)) g3_3 (q_farT t hp 3 5 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g5 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g5_5 g5_6 (q_farT t hp 4 5 (by norm_num)) g4_5 (q_farT t hp 5 6 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g5 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t hp 4 5 (by norm_num)) g5_5 (q_farT t hp 3 5 (by norm_num)) g4_4 (q_farT t hp 4 6 (by norm_num))).trans (by decide)

/-- The rows `y = 0, 1, 2` behind the tip at even times: the cell `(x, y)` with `x + w ≤ t` has a value that depends only on `x mod 8` (only the classes that force themselves are listed). -/
def InE (t : ℕ) (w : ℤ) : Prop :=
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 0 → state t x 0 = true) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 1 → state t x 0 = false) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 2 → state t x 0 = true) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 3 → state t x 0 = true) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 4 → state t x 0 = false) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 5 → state t x 0 = false) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 6 → state t x 0 = false) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 7 → state t x 0 = true) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 0 → state t x 1 = false) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 2 → state t x 1 = false) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 3 → state t x 1 = false) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 4 → state t x 1 = true) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 5 → state t x 1 = true) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 6 → state t x 1 = false) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 7 → state t x 1 = false) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 4 → state t x 2 = false) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 5 → state t x 2 = false)

/-- The cells at the origin at even times. -/
def OrE (t : ℕ) : Prop :=
  state t 0 0 = true ∧
  state t 0 1 = false ∧
  state t 0 2 = true ∧
  state t 1 2 = false ∧
  state t 0 3 = true ∧
  state t 1 3 = false ∧
  state t 0 4 = false

/-- The rows `y = 0, 1, 2` behind the tip at odd times: the cell `(x, y)` with `x + w ≤ t` has a value that depends only on `x mod 8` (only the classes that force themselves are listed). -/
def InO (t : ℕ) (w : ℤ) : Prop :=
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 0 → state t x 0 = true) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 1 → state t x 0 = false) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 2 → state t x 0 = true) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 3 → state t x 0 = true) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 4 → state t x 0 = false) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 5 → state t x 0 = false) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 6 → state t x 0 = false) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 7 → state t x 0 = true) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 0 → state t x 1 = false) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 2 → state t x 1 = false) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 3 → state t x 1 = false) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 4 → state t x 1 = true) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 5 → state t x 1 = true) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 6 → state t x 1 = false) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 7 → state t x 1 = false) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 4 → state t x 2 = false) ∧
  (∀ x : ℤ, 1 ≤ x → x + w ≤ (t : ℤ) → x % 8 = 5 → state t x 2 = false)

/-- The cells at the origin at odd times. -/
def OrO (t : ℕ) : Prop :=
  state t 0 0 = false ∧
  state t 0 1 = false ∧
  state t 0 2 = true ∧
  state t 1 2 = false ∧
  state t 0 3 = true ∧
  state t 1 3 = false ∧
  state t 0 4 = false

/-- Times `t ≡ 0 (mod 8)`: with the tip table the periodic rows reach up to `x = t - 11`. -/
lemma q_A0 (t : ℕ) (ht : t % 8 = 0) (H : Tip0 t) (hI : InE t 13) : InE t 11 := by
  unfold Tip0 at H
  obtain ⟨h0_12, h0_11, -, -, -, -, -, -, -, -, -, -, -, h1_12, h1_11, -, -, -, -, -, -, -, -, -, -, h2_12, h2_11, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold InE at hI ⊢
  obtain ⟨a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, a1_0, a1_2, a1_3, a1_4, a1_5, a1_6, a1_7, a2_4, a2_5⟩ := hI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_4 x hlo h hm
    · exact h0_12 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exact h0_11 x h
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_4 x hlo h hm
    · exact h1_12 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exact h1_11 x h
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a2_4 x hlo h hm
    · exact h2_12 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a2_5 x hlo h hm
    · exfalso
      omega
    · exact h2_11 x h

/-- Times `t ≡ 1 (mod 8)`: with the tip table the periodic rows reach up to `x = t - 11`. -/
lemma q_A1 (t : ℕ) (ht : t % 8 = 1) (H : Tip1 t) (hI : InO t 13) : InO t 11 := by
  unfold Tip1 at H
  obtain ⟨h0_12, h0_11, -, -, -, -, -, -, -, -, -, -, -, h1_12, h1_11, -, -, -, -, -, -, -, -, -, -, h2_12, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold InO at hI ⊢
  obtain ⟨a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, a1_0, a1_2, a1_3, a1_4, a1_5, a1_6, a1_7, a2_4, a2_5⟩ := hI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_5 x hlo h hm
    · exact h0_12 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exact h0_11 x h
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_5 x hlo h hm
    · exact h1_12 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exact h1_11 x h
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a2_5 x hlo h hm
    · exact h2_12 x h
    · exfalso
      omega

/-- Times `t ≡ 2 (mod 8)`: with the tip table the periodic rows reach up to `x = t - 11`. -/
lemma q_A2 (t : ℕ) (ht : t % 8 = 2) (H : Tip2 t) (hI : InE t 13) : InE t 11 := by
  unfold Tip2 at H
  obtain ⟨h0_12, h0_11, -, -, -, -, -, -, -, -, -, -, -, h1_12, h1_11, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold InE at hI ⊢
  obtain ⟨a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, a1_0, a1_2, a1_3, a1_4, a1_5, a1_6, a1_7, a2_4, a2_5⟩ := hI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_6 x hlo h hm
    · exact h0_12 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exact h0_11 x h
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_6 x hlo h hm
    · exact h1_12 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exact h1_11 x h
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a2_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega

/-- Times `t ≡ 3 (mod 8)`: with the tip table the periodic rows reach up to `x = t - 11`. -/
lemma q_A3 (t : ℕ) (ht : t % 8 = 3) (H : Tip3 t) (hI : InO t 13) : InO t 11 := by
  unfold Tip3 at H
  obtain ⟨h0_12, h0_11, -, -, -, -, -, -, -, -, -, -, -, h1_12, h1_11, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold InO at hI ⊢
  obtain ⟨a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, a1_0, a1_2, a1_3, a1_4, a1_5, a1_6, a1_7, a2_4, a2_5⟩ := hI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exact h0_11 x h
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_7 x hlo h hm
    · exact h0_12 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exact h1_11 x h
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_7 x hlo h hm
    · exact h1_12 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a2_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega

/-- Times `t ≡ 4 (mod 8)`: with the tip table the periodic rows reach up to `x = t - 11`. -/
lemma q_A4 (t : ℕ) (ht : t % 8 = 4) (H : Tip4 t) (hI : InE t 13) : InE t 11 := by
  unfold Tip4 at H
  obtain ⟨h0_12, h0_11, -, -, -, -, -, -, -, -, -, -, -, h1_12, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold InE at hI ⊢
  obtain ⟨a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, a1_0, a1_2, a1_3, a1_4, a1_5, a1_6, a1_7, a2_4, a2_5⟩ := hI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_0 x hlo h hm
    · exact h0_12 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exact h0_11 x h
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_0 x hlo h hm
    · exact h1_12 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a2_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega

/-- Times `t ≡ 5 (mod 8)`: with the tip table the periodic rows reach up to `x = t - 11`. -/
lemma q_A5 (t : ℕ) (ht : t % 8 = 5) (H : Tip5 t) (hI : InO t 13) : InO t 11 := by
  unfold Tip5 at H
  obtain ⟨h0_12, h0_11, -, -, -, -, -, -, -, -, -, -, -, h1_11, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold InO at hI ⊢
  obtain ⟨a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, a1_0, a1_2, a1_3, a1_4, a1_5, a1_6, a1_7, a2_4, a2_5⟩ := hI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_1 x hlo h hm
    · exact h0_12 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exact h0_11 x h
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exact h1_11 x h
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a2_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega

/-- Times `t ≡ 6 (mod 8)`: with the tip table the periodic rows reach up to `x = t - 11`. -/
lemma q_A6 (t : ℕ) (ht : t % 8 = 6) (H : Tip6 t) (hI : InE t 13) : InE t 11 := by
  unfold Tip6 at H
  obtain ⟨h0_12, h0_11, -, -, -, -, -, -, -, -, -, -, -, h1_12, h1_11, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold InE at hI ⊢
  obtain ⟨a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, a1_0, a1_2, a1_3, a1_4, a1_5, a1_6, a1_7, a2_4, a2_5⟩ := hI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_2 x hlo h hm
    · exact h0_12 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_3 x hlo h hm
    · exfalso
      omega
    · exact h0_11 x h
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_2 x hlo h hm
    · exact h1_12 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_3 x hlo h hm
    · exfalso
      omega
    · exact h1_11 x h
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a2_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega

/-- Times `t ≡ 7 (mod 8)`: with the tip table the periodic rows reach up to `x = t - 11`. -/
lemma q_A7 (t : ℕ) (ht : t % 8 = 7) (H : Tip7 t) (hI : InO t 13) : InO t 11 := by
  unfold Tip7 at H
  obtain ⟨h0_12, h0_11, -, -, -, -, -, -, -, -, -, -, -, h1_12, h1_11, -, -, -, -, -, -, -, -, -, -, h2_11, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold InO at hI ⊢
  obtain ⟨a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, a1_0, a1_2, a1_3, a1_4, a1_5, a1_6, a1_7, a2_4, a2_5⟩ := hI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_1 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_3 x hlo h hm
    · exact h0_12 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_4 x hlo h hm
    · exfalso
      omega
    · exact h0_11 x h
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a0_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_0 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_2 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_3 x hlo h hm
    · exact h1_12 x h
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_4 x hlo h hm
    · exfalso
      omega
    · exact h1_11 x h
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_6 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a1_7 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a2_4 x hlo h hm
    · exfalso
      omega
    · exact h2_11 x h
  · intro x hlo hx hm
    rcases (by omega : x + 13 ≤ (t : ℤ) ∨ x = (t : ℤ) - 12 ∨ x = (t : ℤ) - 11) with h | h | h
    · exact a2_5 x hlo h hm
    · exfalso
      omega
    · exfalso
      omega

/-- The periodic rows and the origin force themselves (even time `t`). -/
lemma q_inE (t : ℕ) (hT : 12 ≤ t) (A : InE t 11) (O : OrE t) :
    InO (t + 1) 13 ∧ OrO (t + 1) := by
  unfold InE at A
  unfold OrE at O
  unfold InO OrO
  obtain ⟨a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, a1_0, a1_2, a1_3, a1_4, a1_5, a1_6, a1_7, a2_4, a2_5⟩ := A
  obtain ⟨o0_0, o1_0, o2_0, o2_1, o3_0, o3_1, o4_0⟩ := O
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_0 x (by omega) (by omega) (by omega)) (a0_7 (x - 1) (by omega) (by omega) (by omega)) (a0_1 (x + 1) (by omega) (by omega) (by omega)) (a1_0 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_1 x (by omega) (by omega) (by omega)) rfl (a0_2 (x + 1) (by omega) (by omega) (by omega)) rfl]
    generalize state t (x - 1) 0 = u0
    generalize state t x 1 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_2 x (by omega) (by omega) (by omega)) (a0_1 (x - 1) (by omega) (by omega) (by omega)) (a0_3 (x + 1) (by omega) (by omega) (by omega)) (a1_2 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_3 x (by omega) (by omega) (by omega)) (a0_2 (x - 1) (by omega) (by omega) (by omega)) (a0_4 (x + 1) (by omega) (by omega) (by omega)) (a1_3 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_4 x (by omega) (by omega) (by omega)) (a0_3 (x - 1) (by omega) (by omega) (by omega)) (a0_5 (x + 1) (by omega) (by omega) (by omega)) (a1_4 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_5 x (by omega) (by omega) (by omega)) (a0_4 (x - 1) (by omega) (by omega) (by omega)) (a0_6 (x + 1) (by omega) (by omega) (by omega)) (a1_5 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_6 x (by omega) (by omega) (by omega)) (a0_5 (x - 1) (by omega) (by omega) (by omega)) (a0_7 (x + 1) (by omega) (by omega) (by omega)) (a1_6 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_7 x (by omega) (by omega) (by omega)) (a0_6 (x - 1) (by omega) (by omega) (by omega)) (a0_0 (x + 1) (by omega) (by omega) (by omega)) (a1_7 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_0 x (by omega) (by omega) (by omega)) (a1_7 (x - 1) (by omega) (by omega) (by omega)) rfl (a0_0 x (by omega) (by omega) (by omega)) rfl]
    generalize state t (x + 1) 1 = u0
    generalize state t x 2 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_2 x (by omega) (by omega) (by omega)) rfl (a1_3 (x + 1) (by omega) (by omega) (by omega)) (a0_2 x (by omega) (by omega) (by omega)) rfl]
    generalize state t (x - 1) 1 = u0
    generalize state t x 2 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_3 x (by omega) (by omega) (by omega)) (a1_2 (x - 1) (by omega) (by omega) (by omega)) (a1_4 (x + 1) (by omega) (by omega) (by omega)) (a0_3 x (by omega) (by omega) (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_4 x (by omega) (by omega) (by omega)) (a1_3 (x - 1) (by omega) (by omega) (by omega)) (a1_5 (x + 1) (by omega) (by omega) (by omega)) (a0_4 x (by omega) (by omega) (by omega)) (a2_4 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_5 x (by omega) (by omega) (by omega)) (a1_4 (x - 1) (by omega) (by omega) (by omega)) (a1_6 (x + 1) (by omega) (by omega) (by omega)) (a0_5 x (by omega) (by omega) (by omega)) (a2_5 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_6 x (by omega) (by omega) (by omega)) (a1_5 (x - 1) (by omega) (by omega) (by omega)) (a1_7 (x + 1) (by omega) (by omega) (by omega)) (a0_6 x (by omega) (by omega) (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_7 x (by omega) (by omega) (by omega)) (a1_6 (x - 1) (by omega) (by omega) (by omega)) (a1_0 (x + 1) (by omega) (by omega) (by omega)) (a0_7 x (by omega) (by omega) (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hlo hx hm
    rw [q_loc2 t x _ _ _ _ _ (a2_4 x (by omega) (by omega) (by omega)) rfl (a2_5 (x + 1) (by omega) (by omega) (by omega)) (a1_4 x (by omega) (by omega) (by omega)) rfl]
    generalize state t (x - 1) 2 = u0
    generalize state t x 3 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hlo hx hm
    rw [q_loc2 t x _ _ _ _ _ (a2_5 x (by omega) (by omega) (by omega)) (a2_4 (x - 1) (by omega) (by omega) (by omega)) rfl (a1_5 x (by omega) (by omega) (by omega)) rfl]
    generalize state t (x + 1) 2 = u0
    generalize state t x 3 = u1
    cases u0 <;> cases u1 <;> decide
  · have hc : state t 0 0 = true := o0_0
    have hl : state t (0 - 1) 0 = false := by
      rw [show ((0 : ℤ) - 1) = -1 by norm_num]
      rw [q_symX t 1 0]
      exact a0_1 1 (by omega) (by omega) (by omega)
    have hr : state t (0 + 1) 0 = false := by
      rw [show ((0 : ℤ) + 1) = 1 by norm_num]
      exact a0_1 1 (by omega) (by omega) (by omega)
    have hu : state t 0 1 = false := o1_0
    rw [q_loc0 t 0 _ _ _ _ hc hl hr hu]
    decide
  · have hc : state t 0 1 = false := o1_0
    have hd : state t 0 0 = true := o0_0
    have hu : state t 0 2 = true := o2_0
    rw [q_loc1 t 0 _ _ _ _ _ hc rfl rfl hd hu]
    generalize state t (0 - 1) 1 = u0
    generalize state t (0 + 1) 1 = u1
    cases u0 <;> cases u1 <;> decide
  · have hc : state t 0 2 = true := o2_0
    have hl : state t (0 - 1) 2 = false := by
      rw [show ((0 : ℤ) - 1) = -1 by norm_num]
      rw [q_symX t 1 2]
      exact o2_1
    have hr : state t (0 + 1) 2 = false := by
      rw [show ((0 : ℤ) + 1) = 1 by norm_num]
      exact o2_1
    have hd : state t 0 1 = false := o1_0
    have hu : state t 0 3 = true := o3_0
    rw [q_loc2 t 0 _ _ _ _ _ hc hl hr hd hu]
    decide
  · have hc : state t 1 2 = false := o2_1
    have hl : state t (1 - 1) 2 = true := by
      rw [show ((1 : ℤ) - 1) = 0 by norm_num]
      exact o2_0
    have hu : state t 1 3 = false := o3_1
    rw [q_loc2 t 1 _ _ _ _ _ hc hl rfl rfl hu]
    generalize state t (1 + 1) 2 = u0
    generalize state t 1 1 = u1
    cases u0 <;> cases u1 <;> decide
  · have hc : state t 0 3 = true := o3_0
    have hl : state t (0 - 1) 3 = false := by
      rw [show ((0 : ℤ) - 1) = -1 by norm_num]
      rw [q_symX t 1 3]
      exact o3_1
    have hr : state t (0 + 1) 3 = false := by
      rw [show ((0 : ℤ) + 1) = 1 by norm_num]
      exact o3_1
    have hd : state t 0 2 = true := o2_0
    have hu : state t 0 4 = false := o4_0
    rw [q_loc3 t 0 _ _ _ _ _ hc hl hr hd hu]
    decide
  · have hc : state t 1 3 = false := o3_1
    have hl : state t (1 - 1) 3 = true := by
      rw [show ((1 : ℤ) - 1) = 0 by norm_num]
      exact o3_0
    have hd : state t 1 2 = false := o2_1
    rw [q_loc3 t 1 _ _ _ _ _ hc hl rfl hd rfl]
    generalize state t (1 + 1) 3 = u0
    generalize state t 1 4 = u1
    cases u0 <;> cases u1 <;> decide
  · have hc : state t 0 4 = false := o4_0
    have hd : state t 0 3 = true := o3_0
    rw [q_loc4 t 0 _ _ _ _ _ hc rfl rfl hd rfl]
    generalize state t (0 - 1) 4 = u0
    generalize state t (0 + 1) 4 = u1
    generalize state t 0 5 = u2
    cases u0 <;> cases u1 <;> cases u2 <;> decide

/-- The periodic rows and the origin force themselves (odd time `t`). -/
lemma q_inO (t : ℕ) (hT : 12 ≤ t) (A : InO t 11) (O : OrO t) :
    InE (t + 1) 13 ∧ OrE (t + 1) := by
  unfold InO at A
  unfold OrO at O
  unfold InE OrE
  obtain ⟨a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, a1_0, a1_2, a1_3, a1_4, a1_5, a1_6, a1_7, a2_4, a2_5⟩ := A
  obtain ⟨o0_0, o1_0, o2_0, o2_1, o3_0, o3_1, o4_0⟩ := O
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_0 x (by omega) (by omega) (by omega)) (a0_7 (x - 1) (by omega) (by omega) (by omega)) (a0_1 (x + 1) (by omega) (by omega) (by omega)) (a1_0 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_1 x (by omega) (by omega) (by omega)) rfl (a0_2 (x + 1) (by omega) (by omega) (by omega)) rfl]
    generalize state t (x - 1) 0 = u0
    generalize state t x 1 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_2 x (by omega) (by omega) (by omega)) (a0_1 (x - 1) (by omega) (by omega) (by omega)) (a0_3 (x + 1) (by omega) (by omega) (by omega)) (a1_2 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_3 x (by omega) (by omega) (by omega)) (a0_2 (x - 1) (by omega) (by omega) (by omega)) (a0_4 (x + 1) (by omega) (by omega) (by omega)) (a1_3 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_4 x (by omega) (by omega) (by omega)) (a0_3 (x - 1) (by omega) (by omega) (by omega)) (a0_5 (x + 1) (by omega) (by omega) (by omega)) (a1_4 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_5 x (by omega) (by omega) (by omega)) (a0_4 (x - 1) (by omega) (by omega) (by omega)) (a0_6 (x + 1) (by omega) (by omega) (by omega)) (a1_5 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_6 x (by omega) (by omega) (by omega)) (a0_5 (x - 1) (by omega) (by omega) (by omega)) (a0_7 (x + 1) (by omega) (by omega) (by omega)) (a1_6 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc0 t x _ _ _ _ (a0_7 x (by omega) (by omega) (by omega)) (a0_6 (x - 1) (by omega) (by omega) (by omega)) (a0_0 (x + 1) (by omega) (by omega) (by omega)) (a1_7 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_0 x (by omega) (by omega) (by omega)) (a1_7 (x - 1) (by omega) (by omega) (by omega)) rfl (a0_0 x (by omega) (by omega) (by omega)) rfl]
    generalize state t (x + 1) 1 = u0
    generalize state t x 2 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_2 x (by omega) (by omega) (by omega)) rfl (a1_3 (x + 1) (by omega) (by omega) (by omega)) (a0_2 x (by omega) (by omega) (by omega)) rfl]
    generalize state t (x - 1) 1 = u0
    generalize state t x 2 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_3 x (by omega) (by omega) (by omega)) (a1_2 (x - 1) (by omega) (by omega) (by omega)) (a1_4 (x + 1) (by omega) (by omega) (by omega)) (a0_3 x (by omega) (by omega) (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_4 x (by omega) (by omega) (by omega)) (a1_3 (x - 1) (by omega) (by omega) (by omega)) (a1_5 (x + 1) (by omega) (by omega) (by omega)) (a0_4 x (by omega) (by omega) (by omega)) (a2_4 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_5 x (by omega) (by omega) (by omega)) (a1_4 (x - 1) (by omega) (by omega) (by omega)) (a1_6 (x + 1) (by omega) (by omega) (by omega)) (a0_5 x (by omega) (by omega) (by omega)) (a2_5 x (by omega) (by omega) (by omega))]
    decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_6 x (by omega) (by omega) (by omega)) (a1_5 (x - 1) (by omega) (by omega) (by omega)) (a1_7 (x + 1) (by omega) (by omega) (by omega)) (a0_6 x (by omega) (by omega) (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hlo hx hm
    rw [q_loc1 t x _ _ _ _ _ (a1_7 x (by omega) (by omega) (by omega)) (a1_6 (x - 1) (by omega) (by omega) (by omega)) (a1_0 (x + 1) (by omega) (by omega) (by omega)) (a0_7 x (by omega) (by omega) (by omega)) rfl]
    generalize state t x 2 = u0
    cases u0 <;> decide
  · intro x hlo hx hm
    rw [q_loc2 t x _ _ _ _ _ (a2_4 x (by omega) (by omega) (by omega)) rfl (a2_5 (x + 1) (by omega) (by omega) (by omega)) (a1_4 x (by omega) (by omega) (by omega)) rfl]
    generalize state t (x - 1) 2 = u0
    generalize state t x 3 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hlo hx hm
    rw [q_loc2 t x _ _ _ _ _ (a2_5 x (by omega) (by omega) (by omega)) (a2_4 (x - 1) (by omega) (by omega) (by omega)) rfl (a1_5 x (by omega) (by omega) (by omega)) rfl]
    generalize state t (x + 1) 2 = u0
    generalize state t x 3 = u1
    cases u0 <;> cases u1 <;> decide
  · have hc : state t 0 0 = false := o0_0
    have hl : state t (0 - 1) 0 = false := by
      rw [show ((0 : ℤ) - 1) = -1 by norm_num]
      rw [q_symX t 1 0]
      exact a0_1 1 (by omega) (by omega) (by omega)
    have hr : state t (0 + 1) 0 = false := by
      rw [show ((0 : ℤ) + 1) = 1 by norm_num]
      exact a0_1 1 (by omega) (by omega) (by omega)
    have hu : state t 0 1 = false := o1_0
    rw [q_loc0 t 0 _ _ _ _ hc hl hr hu]
    decide
  · have hc : state t 0 1 = false := o1_0
    have hd : state t 0 0 = false := o0_0
    have hu : state t 0 2 = true := o2_0
    rw [q_loc1 t 0 _ _ _ _ _ hc rfl rfl hd hu]
    generalize state t (0 - 1) 1 = u0
    generalize state t (0 + 1) 1 = u1
    cases u0 <;> cases u1 <;> decide
  · have hc : state t 0 2 = true := o2_0
    have hl : state t (0 - 1) 2 = false := by
      rw [show ((0 : ℤ) - 1) = -1 by norm_num]
      rw [q_symX t 1 2]
      exact o2_1
    have hr : state t (0 + 1) 2 = false := by
      rw [show ((0 : ℤ) + 1) = 1 by norm_num]
      exact o2_1
    have hd : state t 0 1 = false := o1_0
    have hu : state t 0 3 = true := o3_0
    rw [q_loc2 t 0 _ _ _ _ _ hc hl hr hd hu]
    decide
  · have hc : state t 1 2 = false := o2_1
    have hl : state t (1 - 1) 2 = true := by
      rw [show ((1 : ℤ) - 1) = 0 by norm_num]
      exact o2_0
    have hu : state t 1 3 = false := o3_1
    rw [q_loc2 t 1 _ _ _ _ _ hc hl rfl rfl hu]
    generalize state t (1 + 1) 2 = u0
    generalize state t 1 1 = u1
    cases u0 <;> cases u1 <;> decide
  · have hc : state t 0 3 = true := o3_0
    have hl : state t (0 - 1) 3 = false := by
      rw [show ((0 : ℤ) - 1) = -1 by norm_num]
      rw [q_symX t 1 3]
      exact o3_1
    have hr : state t (0 + 1) 3 = false := by
      rw [show ((0 : ℤ) + 1) = 1 by norm_num]
      exact o3_1
    have hd : state t 0 2 = true := o2_0
    have hu : state t 0 4 = false := o4_0
    rw [q_loc3 t 0 _ _ _ _ _ hc hl hr hd hu]
    decide
  · have hc : state t 1 3 = false := o3_1
    have hl : state t (1 - 1) 3 = true := by
      rw [show ((1 : ℤ) - 1) = 0 by norm_num]
      exact o3_0
    have hd : state t 1 2 = false := o2_1
    rw [q_loc3 t 1 _ _ _ _ _ hc hl rfl hd rfl]
    generalize state t (1 + 1) 3 = u0
    generalize state t 1 4 = u1
    cases u0 <;> cases u1 <;> decide
  · have hc : state t 0 4 = false := o4_0
    have hd : state t 0 3 = true := o3_0
    rw [q_loc4 t 0 _ _ _ _ _ hc rfl rfl hd rfl]
    generalize state t (0 - 1) 4 = u0
    generalize state t (0 + 1) 4 = u1
    generalize state t 0 5 = u2
    cases u0 <;> cases u1 <;> cases u2 <;> decide

lemma q_full0 (t : ℕ) (hT : 12 ≤ t) (ht : t % 8 = 0) (H : (Tip0 t ∧ InE t 13 ∧ OrE t)) :
    (Tip1 (t + 1) ∧ InO (t + 1) 13 ∧ OrO (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip0 t (by omega) H, q_inE t hT (q_A0 t ht H hI) hO⟩

lemma q_full1 (t : ℕ) (hT : 12 ≤ t) (ht : t % 8 = 1) (H : (Tip1 t ∧ InO t 13 ∧ OrO t)) :
    (Tip2 (t + 1) ∧ InE (t + 1) 13 ∧ OrE (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip1 t (by omega) H, q_inO t hT (q_A1 t ht H hI) hO⟩

lemma q_full2 (t : ℕ) (hT : 12 ≤ t) (ht : t % 8 = 2) (H : (Tip2 t ∧ InE t 13 ∧ OrE t)) :
    (Tip3 (t + 1) ∧ InO (t + 1) 13 ∧ OrO (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip2 t (by omega) H, q_inE t hT (q_A2 t ht H hI) hO⟩

lemma q_full3 (t : ℕ) (hT : 12 ≤ t) (ht : t % 8 = 3) (H : (Tip3 t ∧ InO t 13 ∧ OrO t)) :
    (Tip4 (t + 1) ∧ InE (t + 1) 13 ∧ OrE (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip3 t (by omega) H, q_inO t hT (q_A3 t ht H hI) hO⟩

lemma q_full4 (t : ℕ) (hT : 12 ≤ t) (ht : t % 8 = 4) (H : (Tip4 t ∧ InE t 13 ∧ OrE t)) :
    (Tip5 (t + 1) ∧ InO (t + 1) 13 ∧ OrO (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip4 t (by omega) H, q_inE t hT (q_A4 t ht H hI) hO⟩

lemma q_full5 (t : ℕ) (hT : 12 ≤ t) (ht : t % 8 = 5) (H : (Tip5 t ∧ InO t 13 ∧ OrO t)) :
    (Tip6 (t + 1) ∧ InE (t + 1) 13 ∧ OrE (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip5 t (by omega) H, q_inO t hT (q_A5 t ht H hI) hO⟩

lemma q_full6 (t : ℕ) (hT : 12 ≤ t) (ht : t % 8 = 6) (H : (Tip6 t ∧ InE t 13 ∧ OrE t)) :
    (Tip7 (t + 1) ∧ InO (t + 1) 13 ∧ OrO (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip6 t (by omega) H, q_inE t hT (q_A6 t ht H hI) hO⟩

lemma q_full7 (t : ℕ) (hT : 12 ≤ t) (ht : t % 8 = 7) (H : (Tip7 t ∧ InO t 13 ∧ OrO t)) :
    (Tip0 (t + 1) ∧ InE (t + 1) 13 ∧ OrE (t + 1)) := by
  obtain ⟨H, hI, hO⟩ := H
  exact ⟨q_tip7 t (by omega) H, q_inO t hT (q_A7 t ht H hI) hO⟩

/-- Cells known at time 2; `k:v` stands for the cell `(t - k, y)`. row 0: 4:OFF, 3:OFF, 2:ON, 1:OFF, 0:OFF; row 1: 2:OFF; row 2: 2:OFF. -/
def E2 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false)

/-- Cells known at time 3; `k:v` stands for the cell `(t - k, y)`. row 0: 6:OFF, 5:OFF, 4:OFF, 3:OFF, 2:OFF, 1:OFF, 0:OFF; row 1: 5:OFF, 4:OFF, 3:OFF, 2:OFF, 1:OFF; row 2: 4:OFF, 3:OFF, 2:OFF; row 3: 3:OFF. -/
def E3 (t : ℕ) : Prop :=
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
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false)

/-- Cells known at time 4; `k:v` stands for the cell `(t - k, y)`. row 0: 8:OFF, 7:OFF, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:OFF, 0:OFF; row 1: 6:OFF, 5:ON, 4:ON, 3:ON, 2:OFF; row 2: 6:OFF, 5:OFF, 4:ON, 3:OFF, 2:OFF; row 3: 4:OFF; row 4: 4:OFF. -/
def E4 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false)

/-- Cells known at time 5; `k:v` stands for the cell `(t - k, y)`. row 0: 10:OFF, 9:OFF, 8:OFF, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:OFF, 1:OFF, 0:OFF; row 1: 9:OFF, 8:OFF, 7:OFF, 6:OFF, 5:ON, 4:OFF, 3:OFF, 2:OFF, 1:OFF; row 2: 8:OFF, 7:OFF, 6:OFF, 5:ON, 4:OFF, 3:OFF, 2:OFF; row 3: 7:OFF, 6:OFF, 5:OFF, 4:OFF, 3:OFF; row 4: 6:OFF, 5:OFF, 4:OFF; row 5: 5:OFF. -/
def E5 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 5 = false)

/-- Cells known at time 6; `k:v` stands for the cell `(t - k, y)`. row 0: 11:OFF, 10:ON, 9:OFF, 8:ON, 7:OFF, 6:ON, 5:OFF, 4:ON, 3:OFF, 2:ON, 1:OFF, 0:OFF; row 1: 10:OFF, 9:ON, 8:OFF, 7:OFF, 6:OFF, 5:OFF, 4:OFF, 3:ON, 2:OFF; row 2: 9:OFF, 8:ON, 7:OFF, 6:ON, 5:OFF, 4:ON, 3:OFF, 2:OFF; row 3: 8:OFF, 7:ON, 6:OFF, 5:ON, 4:OFF; row 4: 8:OFF, 7:OFF, 6:ON, 5:OFF, 4:OFF; row 5: 6:OFF; row 6: 6:OFF. -/
def E6 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 6 = false)

/-- Cells known at time 7; `k:v` stands for the cell `(t - k, y)`. row 0: 12:OFF, 11:OFF, 10:OFF, 9:OFF, 8:OFF, 7:OFF, 6:OFF, 5:OFF, 4:OFF, 3:OFF, 2:OFF, 1:OFF, 0:OFF; row 1: 11:OFF, 10:OFF, 9:OFF, 8:ON, 7:OFF, 6:ON, 5:OFF, 4:OFF, 3:OFF, 2:OFF, 1:OFF; row 2: 10:OFF, 9:OFF, 8:OFF, 7:OFF, 6:OFF, 5:OFF, 4:OFF, 3:OFF, 2:OFF; row 3: 10:OFF, 9:OFF, 8:OFF, 7:OFF, 6:OFF, 5:OFF, 4:OFF, 3:OFF; row 4: 10:OFF, 9:OFF, 8:OFF, 7:OFF, 6:OFF, 5:OFF, 4:OFF; row 5: 9:OFF, 8:OFF, 7:OFF, 6:OFF, 5:OFF; row 6: 8:OFF, 7:OFF, 6:OFF; row 7: 7:OFF. -/
def E7 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 6 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 6 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 6 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 7 = false)

/-- Cells known at time 8; `k:v` stands for the cell `(t - k, y)`. row 0: 12:ON, 11:ON, 10:ON, 9:OFF, 8:ON, 7:OFF, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:OFF, 0:OFF; row 1: 11:ON, 10:OFF, 9:OFF, 8:OFF, 7:OFF, 6:OFF, 5:ON, 4:ON, 3:ON, 2:OFF; row 2: 9:OFF, 8:ON, 7:OFF, 6:ON, 5:ON, 4:ON, 2:OFF; row 3: 10:ON, 9:ON, 8:ON, 7:ON, 6:ON, 5:ON, 4:OFF, 3:OFF; row 4: 10:ON, 9:ON, 8:ON, 7:ON, 6:ON; row 5: 10:OFF, 9:ON, 8:ON, 7:ON, 6:OFF, 5:OFF; row 6: 8:ON. -/
def E8 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 0 = true) ∧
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
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 5 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 5 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 5 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 6 = true)

/-- Cells known at time 9; `k:v` stands for the cell `(t - k, y)`. row 0: 12:ON, 11:ON, 10:OFF, 9:OFF, 8:OFF, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:OFF, 1:OFF, 0:OFF; row 1: 11:OFF, 10:ON, 9:OFF, 8:ON, 7:OFF, 6:OFF, 5:ON, 4:OFF, 3:OFF, 2:OFF, 1:OFF; row 2: 10:OFF, 9:ON, 8:OFF, 7:OFF, 6:ON, 5:OFF, 4:OFF, 3:OFF, 2:OFF; row 3: 10:OFF, 9:ON, 8:OFF, 7:ON, 6:OFF, 5:OFF, 4:OFF, 3:OFF; row 4: 11:OFF, 10:ON, 9:ON, 8:ON, 7:OFF, 6:OFF, 5:OFF, 4:OFF; row 5: 10:OFF, 9:ON, 8:OFF, 7:OFF, 6:OFF, 5:OFF; row 6: 6:OFF. -/
def E9 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 5 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 6 = false)

/-- Cells known at time 10; `k:v` stands for the cell `(t - k, y)`. row 0: 12:ON, 11:OFF, 10:ON, 9:OFF, 8:ON, 7:OFF, 6:ON, 5:OFF, 4:ON, 3:OFF, 2:ON, 1:OFF, 0:OFF; row 1: 11:OFF, 10:OFF, 9:OFF, 8:OFF, 7:OFF, 6:ON, 5:OFF, 4:OFF, 3:ON, 2:OFF; row 2: 11:OFF, 10:ON, 9:OFF, 8:OFF, 7:OFF, 6:OFF, 5:ON, 4:ON, 3:OFF, 2:OFF; row 3: 11:OFF, 10:OFF, 9:OFF, 8:OFF, 7:OFF, 6:ON, 5:ON, 4:OFF; row 4: 12:OFF, 11:ON, 10:ON, 9:ON, 8:OFF, 7:ON, 6:ON, 4:OFF; row 5: 11:OFF, 7:ON, 6:OFF, 5:OFF. -/
def E10 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 5 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 5 = false)

/-- Cells known at time 11; `k:v` stands for the cell `(t - k, y)`. row 0: 12:OFF, 11:OFF, 10:OFF, 9:OFF, 8:OFF, 7:OFF, 6:OFF, 5:OFF, 4:OFF, 3:OFF, 2:OFF, 1:OFF, 0:OFF; row 1: 11:OFF, 10:ON, 9:OFF, 8:OFF, 7:ON, 6:OFF, 5:OFF, 4:OFF, 3:OFF, 2:OFF, 1:OFF; row 2: 12:OFF, 11:OFF, 10:OFF, 9:ON, 8:ON, 7:OFF, 6:OFF, 5:ON, 4:OFF, 3:OFF, 2:OFF; row 3: 12:OFF, 11:OFF, 10:OFF, 9:ON, 8:OFF, 7:OFF, 6:OFF, 5:OFF, 3:OFF; row 4: 12:ON, 11:OFF, 8:OFF, 7:OFF, 6:OFF, 5:OFF, 4:OFF; row 5: 7:OFF, 6:OFF, 5:OFF; row 6: 6:OFF. -/
def E11 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 5 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 6 = false)

/-- Cells known at time 12; `k:v` stands for the cell `(t - k, y)`. row 0: 12:ON, 11:OFF, 10:ON, 9:ON, 8:OFF, 7:ON, 6:ON, 5:ON, 4:ON, 3:ON, 2:ON, 1:OFF, 0:OFF; row 1: 12:OFF, 10:OFF, 9:OFF, 8:OFF, 7:OFF, 6:OFF, 5:ON, 4:ON, 3:ON, 2:OFF, 1:OFF; row 2: 12:ON, 11:OFF, 10:OFF, 9:ON, 8:OFF, 7:OFF, 6:OFF, 5:OFF, 4:ON, 3:OFF; row 3: 12:ON, 11:OFF, 9:OFF, 8:ON, 7:ON, 6:OFF, 4:OFF, 3:OFF; row 4: 12:OFF, 8:ON, 7:ON, 6:ON, 5:OFF, 4:OFF; row 5: 7:ON, 6:OFF. -/
def E12 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 10 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 11 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 9 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 12 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 8 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 4 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 4 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 5 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 5 = false)

/-- The cells at time 2, computed from the definition. -/
lemma q_b4_h0_4 : ∀ x : ℤ, x = ((2 : ℕ) : ℤ) - 4 → state 2 x 0 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_3 : ∀ x : ℤ, x = ((2 : ℕ) : ℤ) - 3 → state 2 x 0 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_2 : ∀ x : ℤ, x = ((2 : ℕ) : ℤ) - 2 → state 2 x 0 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_1 : ∀ x : ℤ, x = ((2 : ℕ) : ℤ) - 1 → state 2 x 0 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_0 : ∀ x : ℤ, x = ((2 : ℕ) : ℤ) - 0 → state 2 x 0 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h1_2 : ∀ x : ℤ, x = ((2 : ℕ) : ℤ) - 2 → state 2 x 1 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h2_2 : ∀ x : ℤ, x = ((2 : ℕ) : ℤ) - 2 → state 2 x 2 = false := by
  intro x hx
  subst hx
  decide

lemma q_E2 : E2 2 := by
  unfold E2
  exact ⟨q_b4_h0_4, q_b4_h0_3, q_b4_h0_2, q_b4_h0_1, q_b4_h0_0, q_b4_h1_2, q_b4_h2_2⟩

lemma q_e2 (t : ℕ) (ht : t = 2) (H : E2 t) : E3 (t + 1) := by
  unfold E2 at H
  unfold E3
  obtain ⟨h0_4, h0_3, h0_2, h0_1, h0_0, h1_2, h2_2⟩ := H
  have g0_4 := h0_4 _ rfl
  have g0_3 := h0_3 _ rfl
  have g0_2 := h0_2 _ rfl
  have g0_1 := h0_1 _ rfl
  have g0_0 := h0_0 _ rfl
  have g1_2 := h1_2 _ rfl
  have g2_2 := h2_2 _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    subst hx
    exact (q_g0 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) g0_4 (q_far t (by omega) _ _ (by omega))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ g0_4 (q_far t (by omega) _ _ (by omega)) g0_3 (q_far t (by omega) _ _ (by omega))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g0 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ g0_3 g0_4 g0_2 rfl]
    generalize state t ((t : ℤ) - 3) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g0 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ g0_2 g0_3 g0_1 g1_2).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g0 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ g0_1 g0_2 g0_0 rfl]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g0 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ g0_0 g0_1 (q_farT t (by omega) (-1) 0 (by norm_num)) (q_farT t (by omega) 0 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t (-1) 0 (-2) (by norm_num) (by norm_num) _ _ _ _ (q_farT t (by omega) (-1) 0 (by norm_num)) g0_0 (q_farT t (by omega) (-2) 0 (by norm_num)) (q_farT t (by omega) (-1) 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g1 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) rfl g0_4 (q_far t (by omega) _ _ (by omega))]
    generalize state t ((t : ℤ) - 3) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ rfl (q_far t (by omega) _ _ (by omega)) g1_2 g0_3 (q_far t (by omega) _ _ (by omega))]
    generalize state t ((t : ℤ) - 3) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g1_2 rfl rfl g0_2 g2_2]
    generalize state t ((t : ℤ) - 3) 1 = u0
    generalize state t ((t : ℤ) - 1) 1 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ rfl g1_2 (q_farT t (by omega) 0 1 (by norm_num)) g0_1 (q_farT t (by omega) 1 2 (by norm_num))]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 0 1 (by norm_num)) rfl (q_farT t (by omega) (-1) 1 (by norm_num)) g0_0 (q_farT t (by omega) 0 2 (by norm_num))]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g2 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) g2_2 rfl (q_far t (by omega) _ _ (by omega))]
    generalize state t ((t : ℤ) - 3) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g2_2 (q_far t (by omega) _ _ (by omega)) (q_farT t (by omega) 1 2 (by norm_num)) g1_2 (q_farT t (by omega) 2 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 1 2 (by norm_num)) g2_2 (q_farT t (by omega) 0 2 (by norm_num)) rfl (q_farT t (by omega) 1 3 (by norm_num))]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g3 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 2 3 (by norm_num)) (q_far t (by omega) _ _ (by omega)) (q_farT t (by omega) 1 3 (by norm_num)) g2_2 (q_farT t (by omega) 2 4 (by norm_num))).trans (by decide)

lemma q_E3 : E3 3 := q_e2 2 rfl q_E2

lemma q_e3 (t : ℕ) (ht : t = 3) (H : E3 t) : E4 (t + 1) := by
  unfold E3 at H
  unfold E4
  obtain ⟨h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_5, h1_4, h1_3, h1_2, h1_1, h2_4, h2_3, h2_2, h3_3⟩ := H
  have g0_6 := h0_6 _ rfl
  have g0_5 := h0_5 _ rfl
  have g0_4 := h0_4 _ rfl
  have g0_3 := h0_3 _ rfl
  have g0_2 := h0_2 _ rfl
  have g0_1 := h0_1 _ rfl
  have g0_0 := h0_0 _ rfl
  have g1_5 := h1_5 _ rfl
  have g1_4 := h1_4 _ rfl
  have g1_3 := h1_3 _ rfl
  have g1_2 := h1_2 _ rfl
  have g1_1 := h1_1 _ rfl
  have g2_4 := h2_4 _ rfl
  have g2_3 := h2_3 _ rfl
  have g2_2 := h2_2 _ rfl
  have g3_3 := h3_3 _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    subst hx
    exact (q_g0 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) g0_6 (q_far t (by omega) _ _ (by omega))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ g0_6 (q_far t (by omega) _ _ (by omega)) g0_5 (q_far t (by omega) _ _ (by omega))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ g0_5 g0_6 g0_4 g1_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ g0_4 g0_5 g0_3 g1_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ g0_3 g0_4 g0_2 g1_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ g0_2 g0_3 g0_1 g1_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ g0_1 g0_2 g0_0 g1_1).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ g0_0 g0_1 (q_farT t (by omega) (-1) 0 (by norm_num)) (q_farT t (by omega) 0 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t (-1) 0 (-2) (by norm_num) (by norm_num) _ _ _ _ (q_farT t (by omega) (-1) 0 (by norm_num)) g0_0 (q_farT t (by omega) (-2) 0 (by norm_num)) (q_farT t (by omega) (-1) 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g1_5 (q_far t (by omega) _ _ (by omega)) g1_4 g0_5 (q_far t (by omega) _ _ (by omega))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g1_4 g1_5 g1_3 g0_4 g2_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g1_3 g1_4 g1_2 g0_3 g2_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g1_2 g1_3 g1_1 g0_2 g2_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ g1_1 g1_2 (q_farT t (by omega) 0 1 (by norm_num)) g0_1 (q_farT t (by omega) 1 2 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) g2_4 g1_5 (q_far t (by omega) _ _ (by omega))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g2_4 (q_far t (by omega) _ _ (by omega)) g2_3 g1_4 (q_far t (by omega) _ _ (by omega))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g2_3 g2_4 g2_2 g1_3 g3_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g2_2 g2_3 (q_farT t (by omega) 1 2 (by norm_num)) g1_2 (q_farT t (by omega) 2 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 1 2 (by norm_num)) g2_2 (q_farT t (by omega) 0 2 (by norm_num)) g1_1 (q_farT t (by omega) 1 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g3_3 (q_far t (by omega) _ _ (by omega)) (q_farT t (by omega) 2 3 (by norm_num)) g2_3 (q_farT t (by omega) 3 4 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 3 4 (by norm_num)) (q_far t (by omega) _ _ (by omega)) (q_farT t (by omega) 2 4 (by norm_num)) g3_3 (q_farT t (by omega) 3 5 (by norm_num))).trans (by decide)

lemma q_E4 : E4 4 := q_e3 3 rfl q_E3

lemma q_e4 (t : ℕ) (ht : t = 4) (H : E4 t) : E5 (t + 1) := by
  unfold E4 at H
  unfold E5
  obtain ⟨h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_6, h1_5, h1_4, h1_3, h1_2, h2_6, h2_5, h2_4, h2_3, h2_2, h3_4, h4_4⟩ := H
  have g0_8 := h0_8 _ rfl
  have g0_7 := h0_7 _ rfl
  have g0_6 := h0_6 _ rfl
  have g0_5 := h0_5 _ rfl
  have g0_4 := h0_4 _ rfl
  have g0_3 := h0_3 _ rfl
  have g0_2 := h0_2 _ rfl
  have g0_1 := h0_1 _ rfl
  have g0_0 := h0_0 _ rfl
  have g1_6 := h1_6 _ rfl
  have g1_5 := h1_5 _ rfl
  have g1_4 := h1_4 _ rfl
  have g1_3 := h1_3 _ rfl
  have g1_2 := h1_2 _ rfl
  have g2_6 := h2_6 _ rfl
  have g2_5 := h2_5 _ rfl
  have g2_4 := h2_4 _ rfl
  have g2_3 := h2_3 _ rfl
  have g2_2 := h2_2 _ rfl
  have g3_4 := h3_4 _ rfl
  have g4_4 := h4_4 _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    subst hx
    exact (q_g0 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) g0_8 (q_far t (by omega) _ _ (by omega))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ g0_8 (q_far t (by omega) _ _ (by omega)) g0_7 (q_far t (by omega) _ _ (by omega))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g0 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ g0_7 g0_8 g0_6 rfl]
    generalize state t ((t : ℤ) - 7) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g0 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ g0_6 g0_7 g0_5 g1_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ g0_5 g0_6 g0_4 g1_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ g0_4 g0_5 g0_3 g1_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ g0_3 g0_4 g0_2 g1_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ g0_2 g0_3 g0_1 g1_2).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g0 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ g0_1 g0_2 g0_0 rfl]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g0 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ g0_0 g0_1 (q_farT t (by omega) (-1) 0 (by norm_num)) (q_farT t (by omega) 0 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t (-1) 0 (-2) (by norm_num) (by norm_num) _ _ _ _ (q_farT t (by omega) (-1) 0 (by norm_num)) g0_0 (q_farT t (by omega) (-2) 0 (by norm_num)) (q_farT t (by omega) (-1) 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g1 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) rfl g0_8 (q_far t (by omega) _ _ (by omega))]
    generalize state t ((t : ℤ) - 7) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ rfl (q_far t (by omega) _ _ (by omega)) g1_6 g0_7 (q_far t (by omega) _ _ (by omega))]
    generalize state t ((t : ℤ) - 7) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g1_6 rfl g1_5 g0_6 g2_6]
    generalize state t ((t : ℤ) - 7) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g1 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g1_5 g1_6 g1_4 g0_5 g2_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g1_4 g1_5 g1_3 g0_4 g2_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g1_3 g1_4 g1_2 g0_3 g2_3).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g1 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g1_2 g1_3 rfl g0_2 g2_2]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ rfl g1_2 (q_farT t (by omega) 0 1 (by norm_num)) g0_1 (q_farT t (by omega) 1 2 (by norm_num))]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 0 1 (by norm_num)) rfl (q_farT t (by omega) (-1) 1 (by norm_num)) g0_0 (q_farT t (by omega) 0 2 (by norm_num))]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g2 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) g2_6 rfl (q_far t (by omega) _ _ (by omega))]
    generalize state t ((t : ℤ) - 7) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g2_6 (q_far t (by omega) _ _ (by omega)) g2_5 g1_6 (q_far t (by omega) _ _ (by omega))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g2_5 g2_6 g2_4 g1_5 rfl]
    generalize state t ((t : ℤ) - 5) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g2_4 g2_5 g2_3 g1_4 g3_4).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g2_3 g2_4 g2_2 g1_3 rfl]
    generalize state t ((t : ℤ) - 3) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g2_2 g2_3 (q_farT t (by omega) 1 2 (by norm_num)) g1_2 (q_farT t (by omega) 2 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 1 2 (by norm_num)) g2_2 (q_farT t (by omega) 0 2 (by norm_num)) rfl (q_farT t (by omega) 1 3 (by norm_num))]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) rfl g2_6 (q_far t (by omega) _ _ (by omega))]
    generalize state t ((t : ℤ) - 5) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ rfl (q_far t (by omega) _ _ (by omega)) g3_4 g2_5 (q_far t (by omega) _ _ (by omega))]
    generalize state t ((t : ℤ) - 5) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g3_4 rfl rfl g2_4 g4_4]
    generalize state t ((t : ℤ) - 5) 3 = u0
    generalize state t ((t : ℤ) - 3) 3 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ rfl g3_4 (q_farT t (by omega) 2 3 (by norm_num)) g2_3 (q_farT t (by omega) 3 4 (by norm_num))]
    generalize state t ((t : ℤ) - 3) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 2 3 (by norm_num)) rfl (q_farT t (by omega) 1 3 (by norm_num)) g2_2 (q_farT t (by omega) 2 4 (by norm_num))]
    generalize state t ((t : ℤ) - 3) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g4 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) g4_4 rfl (q_far t (by omega) _ _ (by omega))]
    generalize state t ((t : ℤ) - 5) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g4 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g4_4 (q_far t (by omega) _ _ (by omega)) (q_farT t (by omega) 3 4 (by norm_num)) g3_4 (q_farT t (by omega) 4 5 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g4 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 3 4 (by norm_num)) g4_4 (q_farT t (by omega) 2 4 (by norm_num)) rfl (q_farT t (by omega) 3 5 (by norm_num))]
    generalize state t ((t : ℤ) - 3) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g5 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 4 5 (by norm_num)) (q_far t (by omega) _ _ (by omega)) (q_farT t (by omega) 3 5 (by norm_num)) g4_4 (q_farT t (by omega) 4 6 (by norm_num))).trans (by decide)

lemma q_E5 : E5 5 := q_e4 4 rfl q_E4

lemma q_e5 (t : ℕ) (ht : t = 5) (H : E5 t) : E6 (t + 1) := by
  unfold E5 at H
  unfold E6
  obtain ⟨h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_8, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_7, h3_6, h3_5, h3_4, h3_3, h4_6, h4_5, h4_4, h5_5⟩ := H
  have g0_10 := h0_10 _ rfl
  have g0_9 := h0_9 _ rfl
  have g0_8 := h0_8 _ rfl
  have g0_7 := h0_7 _ rfl
  have g0_6 := h0_6 _ rfl
  have g0_5 := h0_5 _ rfl
  have g0_4 := h0_4 _ rfl
  have g0_3 := h0_3 _ rfl
  have g0_2 := h0_2 _ rfl
  have g0_1 := h0_1 _ rfl
  have g0_0 := h0_0 _ rfl
  have g1_9 := h1_9 _ rfl
  have g1_8 := h1_8 _ rfl
  have g1_7 := h1_7 _ rfl
  have g1_6 := h1_6 _ rfl
  have g1_5 := h1_5 _ rfl
  have g1_4 := h1_4 _ rfl
  have g1_3 := h1_3 _ rfl
  have g1_2 := h1_2 _ rfl
  have g1_1 := h1_1 _ rfl
  have g2_8 := h2_8 _ rfl
  have g2_7 := h2_7 _ rfl
  have g2_6 := h2_6 _ rfl
  have g2_5 := h2_5 _ rfl
  have g2_4 := h2_4 _ rfl
  have g2_3 := h2_3 _ rfl
  have g2_2 := h2_2 _ rfl
  have g3_7 := h3_7 _ rfl
  have g3_6 := h3_6 _ rfl
  have g3_5 := h3_5 _ rfl
  have g3_4 := h3_4 _ rfl
  have g3_3 := h3_3 _ rfl
  have g4_6 := h4_6 _ rfl
  have g4_5 := h4_5 _ rfl
  have g4_4 := h4_4 _ rfl
  have g5_5 := h5_5 _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    subst hx
    exact (q_g0 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ g0_10 (q_far t (by omega) _ _ (by omega)) g0_9 (q_far t (by omega) _ _ (by omega))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ g0_9 g0_10 g0_8 g1_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ g0_8 g0_9 g0_7 g1_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ g0_7 g0_8 g0_6 g1_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ g0_6 g0_7 g0_5 g1_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ g0_5 g0_6 g0_4 g1_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ g0_4 g0_5 g0_3 g1_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ g0_3 g0_4 g0_2 g1_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ g0_2 g0_3 g0_1 g1_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ g0_1 g0_2 g0_0 g1_1).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ g0_0 g0_1 (q_farT t (by omega) (-1) 0 (by norm_num)) (q_farT t (by omega) 0 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t (-1) 0 (-2) (by norm_num) (by norm_num) _ _ _ _ (q_farT t (by omega) (-1) 0 (by norm_num)) g0_0 (q_farT t (by omega) (-2) 0 (by norm_num)) (q_farT t (by omega) (-1) 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g1_9 (q_far t (by omega) _ _ (by omega)) g1_8 g0_9 (q_far t (by omega) _ _ (by omega))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g1_8 g1_9 g1_7 g0_8 g2_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g1_7 g1_8 g1_6 g0_7 g2_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g1_6 g1_7 g1_5 g0_6 g2_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g1_5 g1_6 g1_4 g0_5 g2_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g1_4 g1_5 g1_3 g0_4 g2_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g1_3 g1_4 g1_2 g0_3 g2_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g1_2 g1_3 g1_1 g0_2 g2_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ g1_1 g1_2 (q_farT t (by omega) 0 1 (by norm_num)) g0_1 (q_farT t (by omega) 1 2 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g2_8 (q_far t (by omega) _ _ (by omega)) g2_7 g1_8 (q_far t (by omega) _ _ (by omega))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g2_7 g2_8 g2_6 g1_7 g3_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g2_6 g2_7 g2_5 g1_6 g3_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g2_5 g2_6 g2_4 g1_5 g3_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g2_4 g2_5 g2_3 g1_4 g3_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g2_3 g2_4 g2_2 g1_3 g3_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g2_2 g2_3 (q_farT t (by omega) 1 2 (by norm_num)) g1_2 (q_farT t (by omega) 2 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 1 2 (by norm_num)) g2_2 (q_farT t (by omega) 0 2 (by norm_num)) g1_1 (q_farT t (by omega) 1 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g3_7 (q_far t (by omega) _ _ (by omega)) g3_6 g2_7 (q_far t (by omega) _ _ (by omega))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g3_6 g3_7 g3_5 g2_6 g4_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g3_5 g3_6 g3_4 g2_5 g4_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g3_4 g3_5 g3_3 g2_4 g4_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g3_3 g3_4 (q_farT t (by omega) 2 3 (by norm_num)) g2_3 (q_farT t (by omega) 3 4 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) g4_6 g3_7 (q_far t (by omega) _ _ (by omega))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g4_6 (q_far t (by omega) _ _ (by omega)) g4_5 g3_6 (q_far t (by omega) _ _ (by omega))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g4_5 g4_6 g4_4 g3_5 g5_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g4_4 g4_5 (q_farT t (by omega) 3 4 (by norm_num)) g3_4 (q_farT t (by omega) 4 5 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 3 4 (by norm_num)) g4_4 (q_farT t (by omega) 2 4 (by norm_num)) g3_3 (q_farT t (by omega) 3 5 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g5 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g5_5 (q_far t (by omega) _ _ (by omega)) (q_farT t (by omega) 4 5 (by norm_num)) g4_5 (q_farT t (by omega) 5 6 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g6 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 5 6 (by norm_num)) (q_far t (by omega) _ _ (by omega)) (q_farT t (by omega) 4 6 (by norm_num)) g5_5 (q_farT t (by omega) 5 7 (by norm_num))).trans (by decide)

lemma q_E6 : E6 6 := q_e5 5 rfl q_E5

lemma q_e6 (t : ℕ) (ht : t = 6) (H : E6 t) : E7 (t + 1) := by
  unfold E6 at H
  unfold E7
  obtain ⟨h0_11, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_10, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h2_9, h2_8, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_8, h3_7, h3_6, h3_5, h3_4, h4_8, h4_7, h4_6, h4_5, h4_4, h5_6, h6_6⟩ := H
  have g0_11 := h0_11 _ rfl
  have g0_10 := h0_10 _ rfl
  have g0_9 := h0_9 _ rfl
  have g0_8 := h0_8 _ rfl
  have g0_7 := h0_7 _ rfl
  have g0_6 := h0_6 _ rfl
  have g0_5 := h0_5 _ rfl
  have g0_4 := h0_4 _ rfl
  have g0_3 := h0_3 _ rfl
  have g0_2 := h0_2 _ rfl
  have g0_1 := h0_1 _ rfl
  have g0_0 := h0_0 _ rfl
  have g1_10 := h1_10 _ rfl
  have g1_9 := h1_9 _ rfl
  have g1_8 := h1_8 _ rfl
  have g1_7 := h1_7 _ rfl
  have g1_6 := h1_6 _ rfl
  have g1_5 := h1_5 _ rfl
  have g1_4 := h1_4 _ rfl
  have g1_3 := h1_3 _ rfl
  have g1_2 := h1_2 _ rfl
  have g2_9 := h2_9 _ rfl
  have g2_8 := h2_8 _ rfl
  have g2_7 := h2_7 _ rfl
  have g2_6 := h2_6 _ rfl
  have g2_5 := h2_5 _ rfl
  have g2_4 := h2_4 _ rfl
  have g2_3 := h2_3 _ rfl
  have g2_2 := h2_2 _ rfl
  have g3_8 := h3_8 _ rfl
  have g3_7 := h3_7 _ rfl
  have g3_6 := h3_6 _ rfl
  have g3_5 := h3_5 _ rfl
  have g3_4 := h3_4 _ rfl
  have g4_8 := h4_8 _ rfl
  have g4_7 := h4_7 _ rfl
  have g4_6 := h4_6 _ rfl
  have g4_5 := h4_5 _ rfl
  have g4_4 := h4_4 _ rfl
  have g5_6 := h5_6 _ rfl
  have g6_6 := h6_6 _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    subst hx
    rw [q_g0 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ g0_11 rfl g0_10 rfl]
    generalize state t ((t : ℤ) - 12) 0 = u0
    generalize state t ((t : ℤ) - 11) 1 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    exact (q_g0 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ g0_10 g0_11 g0_9 g1_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ g0_9 g0_10 g0_8 g1_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ g0_8 g0_9 g0_7 g1_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ g0_7 g0_8 g0_6 g1_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ g0_6 g0_7 g0_5 g1_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ g0_5 g0_6 g0_4 g1_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ g0_4 g0_5 g0_3 g1_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ g0_3 g0_4 g0_2 g1_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ g0_2 g0_3 g0_1 g1_2).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g0 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ g0_1 g0_2 g0_0 rfl]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g0 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ g0_0 g0_1 (q_farT t (by omega) (-1) 0 (by norm_num)) (q_farT t (by omega) 0 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t (-1) 0 (-2) (by norm_num) (by norm_num) _ _ _ _ (q_farT t (by omega) (-1) 0 (by norm_num)) g0_0 (q_farT t (by omega) (-2) 0 (by norm_num)) (q_farT t (by omega) (-1) 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g1 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g1_10 rfl g1_9 g0_10 rfl]
    generalize state t ((t : ℤ) - 11) 1 = u0
    generalize state t ((t : ℤ) - 10) 2 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    exact (q_g1 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g1_9 g1_10 g1_8 g0_9 g2_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g1_8 g1_9 g1_7 g0_8 g2_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g1_7 g1_8 g1_6 g0_7 g2_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g1_6 g1_7 g1_5 g0_6 g2_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g1_5 g1_6 g1_4 g0_5 g2_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g1_4 g1_5 g1_3 g0_4 g2_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g1_3 g1_4 g1_2 g0_3 g2_3).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g1 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g1_2 g1_3 rfl g0_2 g2_2]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ rfl g1_2 (q_farT t (by omega) 0 1 (by norm_num)) g0_1 (q_farT t (by omega) 1 2 (by norm_num))]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 0 1 (by norm_num)) rfl (q_farT t (by omega) (-1) 1 (by norm_num)) g0_0 (q_farT t (by omega) 0 2 (by norm_num))]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g2 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g2_9 rfl g2_8 g1_9 rfl]
    generalize state t ((t : ℤ) - 10) 2 = u0
    generalize state t ((t : ℤ) - 9) 3 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g2_8 g2_9 g2_7 g1_8 g3_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g2_7 g2_8 g2_6 g1_7 g3_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g2_6 g2_7 g2_5 g1_6 g3_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g2_5 g2_6 g2_4 g1_5 g3_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g2_4 g2_5 g2_3 g1_4 g3_4).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g2_3 g2_4 g2_2 g1_3 rfl]
    generalize state t ((t : ℤ) - 3) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g2_2 g2_3 (q_farT t (by omega) 1 2 (by norm_num)) g1_2 (q_farT t (by omega) 2 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 1 2 (by norm_num)) g2_2 (q_farT t (by omega) 0 2 (by norm_num)) rfl (q_farT t (by omega) 1 3 (by norm_num))]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ rfl (q_far t (by omega) _ _ (by omega)) g3_8 g2_9 (q_far t (by omega) _ _ (by omega))]
    generalize state t ((t : ℤ) - 9) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g3_8 rfl g3_7 g2_8 g4_8]
    generalize state t ((t : ℤ) - 9) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g3 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g3_7 g3_8 g3_6 g2_7 g4_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g3_6 g3_7 g3_5 g2_6 g4_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g3_5 g3_6 g3_4 g2_5 g4_5).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g3 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g3_4 g3_5 rfl g2_4 g4_4]
    generalize state t ((t : ℤ) - 3) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ rfl g3_4 (q_farT t (by omega) 2 3 (by norm_num)) g2_3 (q_farT t (by omega) 3 4 (by norm_num))]
    generalize state t ((t : ℤ) - 3) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 2 3 (by norm_num)) rfl (q_farT t (by omega) 1 3 (by norm_num)) g2_2 (q_farT t (by omega) 2 4 (by norm_num))]
    generalize state t ((t : ℤ) - 3) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g4 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) g4_8 rfl (q_far t (by omega) _ _ (by omega))]
    generalize state t ((t : ℤ) - 9) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g4 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g4_8 (q_far t (by omega) _ _ (by omega)) g4_7 g3_8 (q_far t (by omega) _ _ (by omega))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g4 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g4_7 g4_8 g4_6 g3_7 rfl]
    generalize state t ((t : ℤ) - 7) 5 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g4 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g4_6 g4_7 g4_5 g3_6 g5_6).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g4 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g4_5 g4_6 g4_4 g3_5 rfl]
    generalize state t ((t : ℤ) - 5) 5 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g4 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g4_4 g4_5 (q_farT t (by omega) 3 4 (by norm_num)) g3_4 (q_farT t (by omega) 4 5 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g4 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 3 4 (by norm_num)) g4_4 (q_farT t (by omega) 2 4 (by norm_num)) rfl (q_farT t (by omega) 3 5 (by norm_num))]
    generalize state t ((t : ℤ) - 3) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g5 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) rfl g4_8 (q_far t (by omega) _ _ (by omega))]
    generalize state t ((t : ℤ) - 7) 5 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g5 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ rfl (q_far t (by omega) _ _ (by omega)) g5_6 g4_7 (q_far t (by omega) _ _ (by omega))]
    generalize state t ((t : ℤ) - 7) 5 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g5 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g5_6 rfl rfl g4_6 g6_6]
    generalize state t ((t : ℤ) - 7) 5 = u0
    generalize state t ((t : ℤ) - 5) 5 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    rw [q_g5 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ rfl g5_6 (q_farT t (by omega) 4 5 (by norm_num)) g4_5 (q_farT t (by omega) 5 6 (by norm_num))]
    generalize state t ((t : ℤ) - 5) 5 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g5 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 4 5 (by norm_num)) rfl (q_farT t (by omega) 3 5 (by norm_num)) g4_4 (q_farT t (by omega) 4 6 (by norm_num))]
    generalize state t ((t : ℤ) - 5) 5 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g6 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega)) g6_6 rfl (q_far t (by omega) _ _ (by omega))]
    generalize state t ((t : ℤ) - 7) 5 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g6 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g6_6 (q_far t (by omega) _ _ (by omega)) (q_farT t (by omega) 5 6 (by norm_num)) g5_6 (q_farT t (by omega) 6 7 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g6 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 5 6 (by norm_num)) g6_6 (q_farT t (by omega) 4 6 (by norm_num)) rfl (q_farT t (by omega) 5 7 (by norm_num))]
    generalize state t ((t : ℤ) - 5) 5 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g7 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 6 7 (by norm_num)) (q_far t (by omega) _ _ (by omega)) (q_farT t (by omega) 5 7 (by norm_num)) g6_6 (q_farT t (by omega) 6 8 (by norm_num))).trans (by decide)

lemma q_E7 : E7 7 := q_e6 6 rfl q_E6

lemma q_e7 (t : ℕ) (ht : t = 7) (H : E7 t) : E8 (t + 1) := by
  unfold E7 at H
  unfold E8
  obtain ⟨h0_12, h0_11, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_11, h1_10, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_10, h2_9, h2_8, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_10, h3_9, h3_8, h3_7, h3_6, h3_5, h3_4, h3_3, h4_10, h4_9, h4_8, h4_7, h4_6, h4_5, h4_4, h5_9, h5_8, h5_7, h5_6, h5_5, h6_8, h6_7, h6_6, h7_7⟩ := H
  have g0_12 := h0_12 _ rfl
  have g0_11 := h0_11 _ rfl
  have g0_10 := h0_10 _ rfl
  have g0_9 := h0_9 _ rfl
  have g0_8 := h0_8 _ rfl
  have g0_7 := h0_7 _ rfl
  have g0_6 := h0_6 _ rfl
  have g0_5 := h0_5 _ rfl
  have g0_4 := h0_4 _ rfl
  have g0_3 := h0_3 _ rfl
  have g0_2 := h0_2 _ rfl
  have g0_1 := h0_1 _ rfl
  have g0_0 := h0_0 _ rfl
  have g1_11 := h1_11 _ rfl
  have g1_10 := h1_10 _ rfl
  have g1_9 := h1_9 _ rfl
  have g1_8 := h1_8 _ rfl
  have g1_7 := h1_7 _ rfl
  have g1_6 := h1_6 _ rfl
  have g1_5 := h1_5 _ rfl
  have g1_4 := h1_4 _ rfl
  have g1_3 := h1_3 _ rfl
  have g1_2 := h1_2 _ rfl
  have g1_1 := h1_1 _ rfl
  have g2_10 := h2_10 _ rfl
  have g2_9 := h2_9 _ rfl
  have g2_8 := h2_8 _ rfl
  have g2_7 := h2_7 _ rfl
  have g2_6 := h2_6 _ rfl
  have g2_5 := h2_5 _ rfl
  have g2_4 := h2_4 _ rfl
  have g2_3 := h2_3 _ rfl
  have g2_2 := h2_2 _ rfl
  have g3_10 := h3_10 _ rfl
  have g3_9 := h3_9 _ rfl
  have g3_8 := h3_8 _ rfl
  have g3_7 := h3_7 _ rfl
  have g3_6 := h3_6 _ rfl
  have g3_5 := h3_5 _ rfl
  have g3_4 := h3_4 _ rfl
  have g3_3 := h3_3 _ rfl
  have g4_10 := h4_10 _ rfl
  have g4_9 := h4_9 _ rfl
  have g4_8 := h4_8 _ rfl
  have g4_7 := h4_7 _ rfl
  have g4_6 := h4_6 _ rfl
  have g4_5 := h4_5 _ rfl
  have g4_4 := h4_4 _ rfl
  have g5_9 := h5_9 _ rfl
  have g5_8 := h5_8 _ rfl
  have g5_7 := h5_7 _ rfl
  have g5_6 := h5_6 _ rfl
  have g5_5 := h5_5 _ rfl
  have g6_8 := h6_8 _ rfl
  have g6_7 := h6_7 _ rfl
  have g6_6 := h6_6 _ rfl
  have g7_7 := h7_7 _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    subst hx
    exact (q_g0 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ g0_11 g0_12 g0_10 g1_11).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ g0_10 g0_11 g0_9 g1_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ g0_9 g0_10 g0_8 g1_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ g0_8 g0_9 g0_7 g1_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ g0_7 g0_8 g0_6 g1_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ g0_6 g0_7 g0_5 g1_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ g0_5 g0_6 g0_4 g1_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ g0_4 g0_5 g0_3 g1_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ g0_3 g0_4 g0_2 g1_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ g0_2 g0_3 g0_1 g1_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ g0_1 g0_2 g0_0 g1_1).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ g0_0 g0_1 (q_farT t (by omega) (-1) 0 (by norm_num)) (q_farT t (by omega) 0 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t (-1) 0 (-2) (by norm_num) (by norm_num) _ _ _ _ (q_farT t (by omega) (-1) 0 (by norm_num)) g0_0 (q_farT t (by omega) (-2) 0 (by norm_num)) (q_farT t (by omega) (-1) 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g1_10 g1_11 g1_9 g0_10 g2_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g1_9 g1_10 g1_8 g0_9 g2_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g1_8 g1_9 g1_7 g0_8 g2_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g1_7 g1_8 g1_6 g0_7 g2_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g1_6 g1_7 g1_5 g0_6 g2_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g1_5 g1_6 g1_4 g0_5 g2_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g1_4 g1_5 g1_3 g0_4 g2_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g1_3 g1_4 g1_2 g0_3 g2_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g1_2 g1_3 g1_1 g0_2 g2_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ g1_1 g1_2 (q_farT t (by omega) 0 1 (by norm_num)) g0_1 (q_farT t (by omega) 1 2 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g2_8 g2_9 g2_7 g1_8 g3_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g2_7 g2_8 g2_6 g1_7 g3_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g2_6 g2_7 g2_5 g1_6 g3_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g2_5 g2_6 g2_4 g1_5 g3_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g2_4 g2_5 g2_3 g1_4 g3_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g2_3 g2_4 g2_2 g1_3 g3_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 1 2 (by norm_num)) g2_2 (q_farT t (by omega) 0 2 (by norm_num)) g1_1 (q_farT t (by omega) 1 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g3_9 g3_10 g3_8 g2_9 g4_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g3_8 g3_9 g3_7 g2_8 g4_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g3_7 g3_8 g3_6 g2_7 g4_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g3_6 g3_7 g3_5 g2_6 g4_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g3_5 g3_6 g3_4 g2_5 g4_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g3_4 g3_5 g3_3 g2_4 g4_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g3_3 g3_4 (q_farT t (by omega) 2 3 (by norm_num)) g2_3 (q_farT t (by omega) 3 4 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 2 3 (by norm_num)) g3_3 (q_farT t (by omega) 1 3 (by norm_num)) g2_2 (q_farT t (by omega) 2 4 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g4_9 g4_10 g4_8 g3_9 g5_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g4_8 g4_9 g4_7 g3_8 g5_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g4_7 g4_8 g4_6 g3_7 g5_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g4_6 g4_7 g4_5 g3_6 g5_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g4_5 g4_6 g4_4 g3_5 g5_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g5 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g5_9 (q_far t (by omega) _ _ (by omega)) g5_8 g4_9 (q_far t (by omega) _ _ (by omega))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g5 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g5_8 g5_9 g5_7 g4_8 g6_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g5 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g5_7 g5_8 g5_6 g4_7 g6_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g5 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g5_6 g5_7 g5_5 g4_6 g6_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g5 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g5_5 g5_6 (q_farT t (by omega) 4 5 (by norm_num)) g4_5 (q_farT t (by omega) 5 6 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g5 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 4 5 (by norm_num)) g5_5 (q_farT t (by omega) 3 5 (by norm_num)) g4_4 (q_farT t (by omega) 4 6 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g6 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g6_7 g6_8 g6_6 g5_7 g7_7).trans (by decide)

lemma q_E8 : E8 8 := q_e7 7 rfl q_E7

lemma q_e8 (t : ℕ) (ht : t = 8) (H : E8 t) : E9 (t + 1) := by
  unfold E8 at H
  unfold E9
  obtain ⟨h0_12, h0_11, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_11, h1_10, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h2_9, h2_8, h2_7, h2_6, h2_5, h2_4, h2_2, h3_10, h3_9, h3_8, h3_7, h3_6, h3_5, h3_4, h3_3, h4_10, h4_9, h4_8, h4_7, h4_6, h5_10, h5_9, h5_8, h5_7, h5_6, h5_5, h6_8⟩ := H
  have g0_12 := h0_12 _ rfl
  have g0_11 := h0_11 _ rfl
  have g0_10 := h0_10 _ rfl
  have g0_9 := h0_9 _ rfl
  have g0_8 := h0_8 _ rfl
  have g0_7 := h0_7 _ rfl
  have g0_6 := h0_6 _ rfl
  have g0_5 := h0_5 _ rfl
  have g0_4 := h0_4 _ rfl
  have g0_3 := h0_3 _ rfl
  have g0_2 := h0_2 _ rfl
  have g0_1 := h0_1 _ rfl
  have g0_0 := h0_0 _ rfl
  have g1_11 := h1_11 _ rfl
  have g1_10 := h1_10 _ rfl
  have g1_9 := h1_9 _ rfl
  have g1_8 := h1_8 _ rfl
  have g1_7 := h1_7 _ rfl
  have g1_6 := h1_6 _ rfl
  have g1_5 := h1_5 _ rfl
  have g1_4 := h1_4 _ rfl
  have g1_3 := h1_3 _ rfl
  have g1_2 := h1_2 _ rfl
  have g2_9 := h2_9 _ rfl
  have g2_8 := h2_8 _ rfl
  have g2_7 := h2_7 _ rfl
  have g2_6 := h2_6 _ rfl
  have g2_5 := h2_5 _ rfl
  have g2_4 := h2_4 _ rfl
  have g2_2 := h2_2 _ rfl
  have g3_10 := h3_10 _ rfl
  have g3_9 := h3_9 _ rfl
  have g3_8 := h3_8 _ rfl
  have g3_7 := h3_7 _ rfl
  have g3_6 := h3_6 _ rfl
  have g3_5 := h3_5 _ rfl
  have g3_4 := h3_4 _ rfl
  have g3_3 := h3_3 _ rfl
  have g4_10 := h4_10 _ rfl
  have g4_9 := h4_9 _ rfl
  have g4_8 := h4_8 _ rfl
  have g4_7 := h4_7 _ rfl
  have g4_6 := h4_6 _ rfl
  have g5_10 := h5_10 _ rfl
  have g5_9 := h5_9 _ rfl
  have g5_8 := h5_8 _ rfl
  have g5_7 := h5_7 _ rfl
  have g5_6 := h5_6 _ rfl
  have g5_5 := h5_5 _ rfl
  have g6_8 := h6_8 _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    subst hx
    exact (q_g0 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ g0_11 g0_12 g0_10 g1_11).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ g0_10 g0_11 g0_9 g1_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ g0_9 g0_10 g0_8 g1_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ g0_8 g0_9 g0_7 g1_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ g0_7 g0_8 g0_6 g1_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ g0_6 g0_7 g0_5 g1_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ g0_5 g0_6 g0_4 g1_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ g0_4 g0_5 g0_3 g1_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ g0_3 g0_4 g0_2 g1_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ g0_2 g0_3 g0_1 g1_2).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g0 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ g0_1 g0_2 g0_0 rfl]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g0 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ g0_0 g0_1 (q_farT t (by omega) (-1) 0 (by norm_num)) (q_farT t (by omega) 0 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t (-1) 0 (-2) (by norm_num) (by norm_num) _ _ _ _ (q_farT t (by omega) (-1) 0 (by norm_num)) g0_0 (q_farT t (by omega) (-2) 0 (by norm_num)) (q_farT t (by omega) (-1) 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g1 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g1_10 g1_11 g1_9 g0_10 rfl]
    generalize state t ((t : ℤ) - 10) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g1 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g1_9 g1_10 g1_8 g0_9 g2_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g1_8 g1_9 g1_7 g0_8 g2_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g1_7 g1_8 g1_6 g0_7 g2_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g1_6 g1_7 g1_5 g0_6 g2_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g1_5 g1_6 g1_4 g0_5 g2_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g1_4 g1_5 g1_3 g0_4 g2_4).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g1 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g1_3 g1_4 g1_2 g0_3 rfl]
    generalize state t ((t : ℤ) - 3) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g1_2 g1_3 rfl g0_2 g2_2]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ rfl g1_2 (q_farT t (by omega) 0 1 (by norm_num)) g0_1 (q_farT t (by omega) 1 2 (by norm_num))]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 0 1 (by norm_num)) rfl (q_farT t (by omega) (-1) 1 (by norm_num)) g0_0 (q_farT t (by omega) 0 2 (by norm_num))]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g2 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g2_9 rfl g2_8 g1_9 g3_9]
    generalize state t ((t : ℤ) - 10) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g2_8 g2_9 g2_7 g1_8 g3_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g2_7 g2_8 g2_6 g1_7 g3_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g2_6 g2_7 g2_5 g1_6 g3_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g2_5 g2_6 g2_4 g1_5 g3_5).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g2_4 g2_5 rfl g1_4 g3_4]
    generalize state t ((t : ℤ) - 3) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g2 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ rfl g2_4 g2_2 g1_3 g3_3]
    generalize state t ((t : ℤ) - 3) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g2 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g2_2 rfl (q_farT t (by omega) 1 2 (by norm_num)) g1_2 (q_farT t (by omega) 2 3 (by norm_num))]
    generalize state t ((t : ℤ) - 3) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g2 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 1 2 (by norm_num)) g2_2 (q_farT t (by omega) 0 2 (by norm_num)) rfl (q_farT t (by omega) 1 3 (by norm_num))]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g3 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g3_9 g3_10 g3_8 g2_9 g4_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g3_8 g3_9 g3_7 g2_8 g4_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g3_7 g3_8 g3_6 g2_7 g4_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g3_6 g3_7 g3_5 g2_6 g4_6).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g3 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g3_5 g3_6 g3_4 g2_5 rfl]
    generalize state t ((t : ℤ) - 5) 4 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g3_4 g3_5 g3_3 g2_4 rfl]
    generalize state t ((t : ℤ) - 4) 4 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g3_3 g3_4 (q_farT t (by omega) 2 3 (by norm_num)) rfl (q_farT t (by omega) 3 4 (by norm_num))]
    generalize state t ((t : ℤ) - 3) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g3 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 2 3 (by norm_num)) g3_3 (q_farT t (by omega) 1 3 (by norm_num)) g2_2 (q_farT t (by omega) 2 4 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g4 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g4_10 rfl g4_9 g3_10 g5_10]
    generalize state t ((t : ℤ) - 11) 4 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g4 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g4_9 g4_10 g4_8 g3_9 g5_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g4_8 g4_9 g4_7 g3_8 g5_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g4_7 g4_8 g4_6 g3_7 g5_7).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g4 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g4_6 g4_7 rfl g3_6 g5_6]
    generalize state t ((t : ℤ) - 5) 4 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g4 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ rfl g4_6 rfl g3_5 g5_5]
    generalize state t ((t : ℤ) - 5) 4 = u0
    generalize state t ((t : ℤ) - 4) 4 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    rw [q_g4 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ rfl rfl (q_farT t (by omega) 3 4 (by norm_num)) g3_4 (q_farT t (by omega) 4 5 (by norm_num))]
    generalize state t ((t : ℤ) - 4) 4 = u0
    generalize state t ((t : ℤ) - 5) 4 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    rw [q_g4 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 3 4 (by norm_num)) rfl (q_farT t (by omega) 2 4 (by norm_num)) g3_3 (q_farT t (by omega) 3 5 (by norm_num))]
    generalize state t ((t : ℤ) - 4) 4 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g5 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g5_9 g5_10 g5_8 g4_9 rfl]
    generalize state t ((t : ℤ) - 9) 6 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g5 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g5_8 g5_9 g5_7 g4_8 g6_8).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g5 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g5_7 g5_8 g5_6 g4_7 rfl]
    generalize state t ((t : ℤ) - 7) 6 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g5 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g5_6 g5_7 g5_5 g4_6 rfl]
    generalize state t ((t : ℤ) - 6) 6 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g5 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g5_5 g5_6 (q_farT t (by omega) 4 5 (by norm_num)) rfl (q_farT t (by omega) 5 6 (by norm_num))]
    generalize state t ((t : ℤ) - 5) 4 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g5 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 4 5 (by norm_num)) g5_5 (q_farT t (by omega) 3 5 (by norm_num)) rfl (q_farT t (by omega) 4 6 (by norm_num))]
    generalize state t ((t : ℤ) - 4) 4 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g6 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 5 6 (by norm_num)) rfl (q_farT t (by omega) 4 6 (by norm_num)) g5_5 (q_farT t (by omega) 5 7 (by norm_num))]
    generalize state t ((t : ℤ) - 6) 6 = u0
    cases u0 <;> decide

lemma q_E9 : E9 9 := q_e8 8 rfl q_E8

lemma q_e9 (t : ℕ) (ht : t = 9) (H : E9 t) : E10 (t + 1) := by
  unfold E9 at H
  unfold E10
  obtain ⟨h0_12, h0_11, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_11, h1_10, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_10, h2_9, h2_8, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_10, h3_9, h3_8, h3_7, h3_6, h3_5, h3_4, h3_3, h4_11, h4_10, h4_9, h4_8, h4_7, h4_6, h4_5, h4_4, h5_10, h5_9, h5_8, h5_7, h5_6, h5_5, h6_6⟩ := H
  have g0_12 := h0_12 _ rfl
  have g0_11 := h0_11 _ rfl
  have g0_10 := h0_10 _ rfl
  have g0_9 := h0_9 _ rfl
  have g0_8 := h0_8 _ rfl
  have g0_7 := h0_7 _ rfl
  have g0_6 := h0_6 _ rfl
  have g0_5 := h0_5 _ rfl
  have g0_4 := h0_4 _ rfl
  have g0_3 := h0_3 _ rfl
  have g0_2 := h0_2 _ rfl
  have g0_1 := h0_1 _ rfl
  have g0_0 := h0_0 _ rfl
  have g1_11 := h1_11 _ rfl
  have g1_10 := h1_10 _ rfl
  have g1_9 := h1_9 _ rfl
  have g1_8 := h1_8 _ rfl
  have g1_7 := h1_7 _ rfl
  have g1_6 := h1_6 _ rfl
  have g1_5 := h1_5 _ rfl
  have g1_4 := h1_4 _ rfl
  have g1_3 := h1_3 _ rfl
  have g1_2 := h1_2 _ rfl
  have g1_1 := h1_1 _ rfl
  have g2_10 := h2_10 _ rfl
  have g2_9 := h2_9 _ rfl
  have g2_8 := h2_8 _ rfl
  have g2_7 := h2_7 _ rfl
  have g2_6 := h2_6 _ rfl
  have g2_5 := h2_5 _ rfl
  have g2_4 := h2_4 _ rfl
  have g2_3 := h2_3 _ rfl
  have g2_2 := h2_2 _ rfl
  have g3_10 := h3_10 _ rfl
  have g3_9 := h3_9 _ rfl
  have g3_8 := h3_8 _ rfl
  have g3_7 := h3_7 _ rfl
  have g3_6 := h3_6 _ rfl
  have g3_5 := h3_5 _ rfl
  have g3_4 := h3_4 _ rfl
  have g3_3 := h3_3 _ rfl
  have g4_11 := h4_11 _ rfl
  have g4_10 := h4_10 _ rfl
  have g4_9 := h4_9 _ rfl
  have g4_8 := h4_8 _ rfl
  have g4_7 := h4_7 _ rfl
  have g4_6 := h4_6 _ rfl
  have g4_5 := h4_5 _ rfl
  have g4_4 := h4_4 _ rfl
  have g5_10 := h5_10 _ rfl
  have g5_9 := h5_9 _ rfl
  have g5_8 := h5_8 _ rfl
  have g5_7 := h5_7 _ rfl
  have g5_6 := h5_6 _ rfl
  have g5_5 := h5_5 _ rfl
  have g6_6 := h6_6 _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    subst hx
    exact (q_g0 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ g0_11 g0_12 g0_10 g1_11).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ g0_10 g0_11 g0_9 g1_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ g0_9 g0_10 g0_8 g1_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ g0_8 g0_9 g0_7 g1_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ g0_7 g0_8 g0_6 g1_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ g0_6 g0_7 g0_5 g1_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ g0_5 g0_6 g0_4 g1_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ g0_4 g0_5 g0_3 g1_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ g0_3 g0_4 g0_2 g1_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ g0_2 g0_3 g0_1 g1_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ g0_1 g0_2 g0_0 g1_1).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ g0_0 g0_1 (q_farT t (by omega) (-1) 0 (by norm_num)) (q_farT t (by omega) 0 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t (-1) 0 (-2) (by norm_num) (by norm_num) _ _ _ _ (q_farT t (by omega) (-1) 0 (by norm_num)) g0_0 (q_farT t (by omega) (-2) 0 (by norm_num)) (q_farT t (by omega) (-1) 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g1_10 g1_11 g1_9 g0_10 g2_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g1_9 g1_10 g1_8 g0_9 g2_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g1_8 g1_9 g1_7 g0_8 g2_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g1_7 g1_8 g1_6 g0_7 g2_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g1_6 g1_7 g1_5 g0_6 g2_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g1_5 g1_6 g1_4 g0_5 g2_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g1_4 g1_5 g1_3 g0_4 g2_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g1_3 g1_4 g1_2 g0_3 g2_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g1_2 g1_3 g1_1 g0_2 g2_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ g1_1 g1_2 (q_farT t (by omega) 0 1 (by norm_num)) g0_1 (q_farT t (by omega) 1 2 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g2_10 rfl g2_9 g1_10 g3_10]
    generalize state t ((t : ℤ) - 11) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g2_9 g2_10 g2_8 g1_9 g3_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g2_8 g2_9 g2_7 g1_8 g3_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g2_7 g2_8 g2_6 g1_7 g3_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g2_6 g2_7 g2_5 g1_6 g3_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g2_5 g2_6 g2_4 g1_5 g3_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g2_4 g2_5 g2_3 g1_4 g3_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g2_3 g2_4 g2_2 g1_3 g3_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g2_2 g2_3 (q_farT t (by omega) 1 2 (by norm_num)) g1_2 (q_farT t (by omega) 2 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 1 2 (by norm_num)) g2_2 (q_farT t (by omega) 0 2 (by norm_num)) g1_1 (q_farT t (by omega) 1 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g3 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g3_10 rfl g3_9 g2_10 g4_10]
    generalize state t ((t : ℤ) - 11) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g3 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g3_9 g3_10 g3_8 g2_9 g4_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g3_8 g3_9 g3_7 g2_8 g4_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g3_7 g3_8 g3_6 g2_7 g4_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g3_6 g3_7 g3_5 g2_6 g4_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g3_5 g3_6 g3_4 g2_5 g4_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g3_4 g3_5 g3_3 g2_4 g4_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g3_3 g3_4 (q_farT t (by omega) 2 3 (by norm_num)) g2_3 (q_farT t (by omega) 3 4 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g4 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ _ g4_11 rfl g4_10 rfl rfl]
    generalize state t ((t : ℤ) - 12) 4 = u0
    generalize state t ((t : ℤ) - 11) 3 = u1
    generalize state t ((t : ℤ) - 11) 5 = u2
    cases u0 <;> cases u1 <;> cases u2 <;> decide
  · intro x hx
    subst hx
    exact (q_g4 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g4_10 g4_11 g4_9 g3_10 g5_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g4_9 g4_10 g4_8 g3_9 g5_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g4_8 g4_9 g4_7 g3_8 g5_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g4_7 g4_8 g4_6 g3_7 g5_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g4_6 g4_7 g4_5 g3_6 g5_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g4_5 g4_6 g4_4 g3_5 g5_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 3 4 (by norm_num)) g4_4 (q_farT t (by omega) 2 4 (by norm_num)) g3_3 (q_farT t (by omega) 3 5 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g5 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g5_10 rfl g5_9 g4_10 rfl]
    generalize state t ((t : ℤ) - 11) 5 = u0
    generalize state t ((t : ℤ) - 10) 6 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    exact (q_g5 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g5_6 g5_7 g5_5 g4_6 g6_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g5 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g5_5 g5_6 (q_farT t (by omega) 4 5 (by norm_num)) g4_5 (q_farT t (by omega) 5 6 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g5 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 4 5 (by norm_num)) g5_5 (q_farT t (by omega) 3 5 (by norm_num)) g4_4 (q_farT t (by omega) 4 6 (by norm_num))).trans (by decide)

lemma q_E10 : E10 10 := q_e9 9 rfl q_E9

lemma q_e10 (t : ℕ) (ht : t = 10) (H : E10 t) : E11 (t + 1) := by
  unfold E10 at H
  unfold E11
  obtain ⟨h0_12, h0_11, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_11, h1_10, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h2_11, h2_10, h2_9, h2_8, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_11, h3_10, h3_9, h3_8, h3_7, h3_6, h3_5, h3_4, h4_12, h4_11, h4_10, h4_9, h4_8, h4_7, h4_6, h4_4, h5_11, h5_7, h5_6, h5_5⟩ := H
  have g0_12 := h0_12 _ rfl
  have g0_11 := h0_11 _ rfl
  have g0_10 := h0_10 _ rfl
  have g0_9 := h0_9 _ rfl
  have g0_8 := h0_8 _ rfl
  have g0_7 := h0_7 _ rfl
  have g0_6 := h0_6 _ rfl
  have g0_5 := h0_5 _ rfl
  have g0_4 := h0_4 _ rfl
  have g0_3 := h0_3 _ rfl
  have g0_2 := h0_2 _ rfl
  have g0_1 := h0_1 _ rfl
  have g0_0 := h0_0 _ rfl
  have g1_11 := h1_11 _ rfl
  have g1_10 := h1_10 _ rfl
  have g1_9 := h1_9 _ rfl
  have g1_8 := h1_8 _ rfl
  have g1_7 := h1_7 _ rfl
  have g1_6 := h1_6 _ rfl
  have g1_5 := h1_5 _ rfl
  have g1_4 := h1_4 _ rfl
  have g1_3 := h1_3 _ rfl
  have g1_2 := h1_2 _ rfl
  have g2_11 := h2_11 _ rfl
  have g2_10 := h2_10 _ rfl
  have g2_9 := h2_9 _ rfl
  have g2_8 := h2_8 _ rfl
  have g2_7 := h2_7 _ rfl
  have g2_6 := h2_6 _ rfl
  have g2_5 := h2_5 _ rfl
  have g2_4 := h2_4 _ rfl
  have g2_3 := h2_3 _ rfl
  have g2_2 := h2_2 _ rfl
  have g3_11 := h3_11 _ rfl
  have g3_10 := h3_10 _ rfl
  have g3_9 := h3_9 _ rfl
  have g3_8 := h3_8 _ rfl
  have g3_7 := h3_7 _ rfl
  have g3_6 := h3_6 _ rfl
  have g3_5 := h3_5 _ rfl
  have g3_4 := h3_4 _ rfl
  have g4_12 := h4_12 _ rfl
  have g4_11 := h4_11 _ rfl
  have g4_10 := h4_10 _ rfl
  have g4_9 := h4_9 _ rfl
  have g4_8 := h4_8 _ rfl
  have g4_7 := h4_7 _ rfl
  have g4_6 := h4_6 _ rfl
  have g4_4 := h4_4 _ rfl
  have g5_11 := h5_11 _ rfl
  have g5_7 := h5_7 _ rfl
  have g5_6 := h5_6 _ rfl
  have g5_5 := h5_5 _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    subst hx
    exact (q_g0 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ g0_11 g0_12 g0_10 g1_11).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ g0_10 g0_11 g0_9 g1_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ g0_9 g0_10 g0_8 g1_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ g0_8 g0_9 g0_7 g1_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ g0_7 g0_8 g0_6 g1_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ g0_6 g0_7 g0_5 g1_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ g0_5 g0_6 g0_4 g1_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ g0_4 g0_5 g0_3 g1_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ g0_3 g0_4 g0_2 g1_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ g0_2 g0_3 g0_1 g1_2).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g0 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ g0_1 g0_2 g0_0 rfl]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g0 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ g0_0 g0_1 (q_farT t (by omega) (-1) 0 (by norm_num)) (q_farT t (by omega) 0 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t (-1) 0 (-2) (by norm_num) (by norm_num) _ _ _ _ (q_farT t (by omega) (-1) 0 (by norm_num)) g0_0 (q_farT t (by omega) (-2) 0 (by norm_num)) (q_farT t (by omega) (-1) 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g1_10 g1_11 g1_9 g0_10 g2_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g1_9 g1_10 g1_8 g0_9 g2_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g1_8 g1_9 g1_7 g0_8 g2_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g1_7 g1_8 g1_6 g0_7 g2_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g1_6 g1_7 g1_5 g0_6 g2_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g1_5 g1_6 g1_4 g0_5 g2_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g1_4 g1_5 g1_3 g0_4 g2_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g1_3 g1_4 g1_2 g0_3 g2_3).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g1 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g1_2 g1_3 rfl g0_2 g2_2]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ rfl g1_2 (q_farT t (by omega) 0 1 (by norm_num)) g0_1 (q_farT t (by omega) 1 2 (by norm_num))]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g1 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 0 1 (by norm_num)) rfl (q_farT t (by omega) (-1) 1 (by norm_num)) g0_0 (q_farT t (by omega) 0 2 (by norm_num))]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g2 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ _ g2_11 rfl g2_10 g1_11 g3_11]
    generalize state t ((t : ℤ) - 12) 2 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g2_10 g2_11 g2_9 g1_10 g3_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g2_9 g2_10 g2_8 g1_9 g3_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g2_8 g2_9 g2_7 g1_8 g3_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g2_7 g2_8 g2_6 g1_7 g3_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g2_6 g2_7 g2_5 g1_6 g3_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g2_5 g2_6 g2_4 g1_5 g3_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g2_4 g2_5 g2_3 g1_4 g3_4).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g2_3 g2_4 g2_2 g1_3 rfl]
    generalize state t ((t : ℤ) - 3) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g2_2 g2_3 (q_farT t (by omega) 1 2 (by norm_num)) g1_2 (q_farT t (by omega) 2 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 1 2 (by norm_num)) g2_2 (q_farT t (by omega) 0 2 (by norm_num)) rfl (q_farT t (by omega) 1 3 (by norm_num))]
    generalize state t ((t : ℤ) - 1) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ _ g3_11 rfl g3_10 g2_11 g4_11]
    generalize state t ((t : ℤ) - 12) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g3 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g3_10 g3_11 g3_9 g2_10 g4_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g3_9 g3_10 g3_8 g2_9 g4_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g3_8 g3_9 g3_7 g2_8 g4_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g3_7 g3_8 g3_6 g2_7 g4_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g3_6 g3_7 g3_5 g2_6 g4_6).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g3 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g3_5 g3_6 g3_4 g2_5 rfl]
    generalize state t ((t : ℤ) - 5) 4 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g3_4 g3_5 rfl g2_4 g4_4]
    generalize state t ((t : ℤ) - 3) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 2 3 (by norm_num)) rfl (q_farT t (by omega) 1 3 (by norm_num)) g2_2 (q_farT t (by omega) 2 4 (by norm_num))]
    generalize state t ((t : ℤ) - 3) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g4 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ _ g4_11 g4_12 g4_10 g3_11 g5_11).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g4 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g4_10 g4_11 g4_9 g3_10 rfl]
    generalize state t ((t : ℤ) - 10) 5 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g4 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g4_7 g4_8 g4_6 g3_7 g5_7).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g4 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g4_6 g4_7 rfl g3_6 g5_6]
    generalize state t ((t : ℤ) - 5) 4 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g4 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ rfl g4_6 g4_4 g3_5 g5_5]
    generalize state t ((t : ℤ) - 5) 4 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g4 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g4_4 rfl (q_farT t (by omega) 3 4 (by norm_num)) g3_4 (q_farT t (by omega) 4 5 (by norm_num))]
    generalize state t ((t : ℤ) - 5) 4 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g4 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 3 4 (by norm_num)) g4_4 (q_farT t (by omega) 2 4 (by norm_num)) rfl (q_farT t (by omega) 3 5 (by norm_num))]
    generalize state t ((t : ℤ) - 3) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g5 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g5_6 g5_7 g5_5 g4_6 rfl]
    generalize state t ((t : ℤ) - 6) 6 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g5 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g5_5 g5_6 (q_farT t (by omega) 4 5 (by norm_num)) rfl (q_farT t (by omega) 5 6 (by norm_num))]
    generalize state t ((t : ℤ) - 5) 4 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g5 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 4 5 (by norm_num)) g5_5 (q_farT t (by omega) 3 5 (by norm_num)) g4_4 (q_farT t (by omega) 4 6 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g6 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 5 6 (by norm_num)) rfl (q_farT t (by omega) 4 6 (by norm_num)) g5_5 (q_farT t (by omega) 5 7 (by norm_num))]
    generalize state t ((t : ℤ) - 6) 6 = u0
    cases u0 <;> decide

lemma q_E11 : E11 11 := q_e10 10 rfl q_E10

lemma q_e11 (t : ℕ) (ht : t = 11) (H : E11 t) : E12 (t + 1) := by
  unfold E11 at H
  unfold E12
  obtain ⟨h0_12, h0_11, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_11, h1_10, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_12, h2_11, h2_10, h2_9, h2_8, h2_7, h2_6, h2_5, h2_4, h2_3, h2_2, h3_12, h3_11, h3_10, h3_9, h3_8, h3_7, h3_6, h3_5, h3_3, h4_12, h4_11, h4_8, h4_7, h4_6, h4_5, h4_4, h5_7, h5_6, h5_5, h6_6⟩ := H
  have g0_12 := h0_12 _ rfl
  have g0_11 := h0_11 _ rfl
  have g0_10 := h0_10 _ rfl
  have g0_9 := h0_9 _ rfl
  have g0_8 := h0_8 _ rfl
  have g0_7 := h0_7 _ rfl
  have g0_6 := h0_6 _ rfl
  have g0_5 := h0_5 _ rfl
  have g0_4 := h0_4 _ rfl
  have g0_3 := h0_3 _ rfl
  have g0_2 := h0_2 _ rfl
  have g0_1 := h0_1 _ rfl
  have g0_0 := h0_0 _ rfl
  have g1_11 := h1_11 _ rfl
  have g1_10 := h1_10 _ rfl
  have g1_9 := h1_9 _ rfl
  have g1_8 := h1_8 _ rfl
  have g1_7 := h1_7 _ rfl
  have g1_6 := h1_6 _ rfl
  have g1_5 := h1_5 _ rfl
  have g1_4 := h1_4 _ rfl
  have g1_3 := h1_3 _ rfl
  have g1_2 := h1_2 _ rfl
  have g1_1 := h1_1 _ rfl
  have g2_12 := h2_12 _ rfl
  have g2_11 := h2_11 _ rfl
  have g2_10 := h2_10 _ rfl
  have g2_9 := h2_9 _ rfl
  have g2_8 := h2_8 _ rfl
  have g2_7 := h2_7 _ rfl
  have g2_6 := h2_6 _ rfl
  have g2_5 := h2_5 _ rfl
  have g2_4 := h2_4 _ rfl
  have g2_3 := h2_3 _ rfl
  have g2_2 := h2_2 _ rfl
  have g3_12 := h3_12 _ rfl
  have g3_11 := h3_11 _ rfl
  have g3_10 := h3_10 _ rfl
  have g3_9 := h3_9 _ rfl
  have g3_8 := h3_8 _ rfl
  have g3_7 := h3_7 _ rfl
  have g3_6 := h3_6 _ rfl
  have g3_5 := h3_5 _ rfl
  have g3_3 := h3_3 _ rfl
  have g4_12 := h4_12 _ rfl
  have g4_11 := h4_11 _ rfl
  have g4_8 := h4_8 _ rfl
  have g4_7 := h4_7 _ rfl
  have g4_6 := h4_6 _ rfl
  have g4_5 := h4_5 _ rfl
  have g4_4 := h4_4 _ rfl
  have g5_7 := h5_7 _ rfl
  have g5_6 := h5_6 _ rfl
  have g5_5 := h5_5 _ rfl
  have g6_6 := h6_6 _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    subst hx
    exact (q_g0 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ g0_11 g0_12 g0_10 g1_11).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ g0_10 g0_11 g0_9 g1_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ g0_9 g0_10 g0_8 g1_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ g0_8 g0_9 g0_7 g1_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ g0_7 g0_8 g0_6 g1_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ g0_6 g0_7 g0_5 g1_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ g0_5 g0_6 g0_4 g1_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ g0_4 g0_5 g0_3 g1_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ g0_3 g0_4 g0_2 g1_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ g0_2 g0_3 g0_1 g1_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ g0_1 g0_2 g0_0 g1_1).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ g0_0 g0_1 (q_farT t (by omega) (-1) 0 (by norm_num)) (q_farT t (by omega) 0 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g0 t (-1) 0 (-2) (by norm_num) (by norm_num) _ _ _ _ (q_farT t (by omega) (-1) 0 (by norm_num)) g0_0 (q_farT t (by omega) (-2) 0 (by norm_num)) (q_farT t (by omega) (-1) 1 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g1 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ _ g1_11 rfl g1_10 g0_11 g2_11]
    generalize state t ((t : ℤ) - 12) 1 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g1 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g1_9 g1_10 g1_8 g0_9 g2_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g1_8 g1_9 g1_7 g0_8 g2_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g1_7 g1_8 g1_6 g0_7 g2_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g1_6 g1_7 g1_5 g0_6 g2_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g1_5 g1_6 g1_4 g0_5 g2_5).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g1_4 g1_5 g1_3 g0_4 g2_4).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g1_3 g1_4 g1_2 g0_3 g2_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g1_2 g1_3 g1_1 g0_2 g2_2).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 1 2 0 (by norm_num) (by norm_num) _ _ _ _ _ g1_1 g1_2 (q_farT t (by omega) 0 1 (by norm_num)) g0_1 (q_farT t (by omega) 1 2 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g1 t 0 1 (-1) (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 0 1 (by norm_num)) g1_1 (q_farT t (by omega) (-1) 1 (by norm_num)) g0_0 (q_farT t (by omega) 0 2 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ _ g2_11 g2_12 g2_10 g1_11 g3_11).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g2_10 g2_11 g2_9 g1_10 g3_10).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 9 10 8 (by norm_num) (by norm_num) _ _ _ _ _ g2_9 g2_10 g2_8 g1_9 g3_9).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g2_8 g2_9 g2_7 g1_8 g3_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g2_7 g2_8 g2_6 g1_7 g3_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g2_6 g2_7 g2_5 g1_6 g3_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g2_5 g2_6 g2_4 g1_5 g3_5).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g2 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g2_4 g2_5 g2_3 g1_4 rfl]
    generalize state t ((t : ℤ) - 4) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g2 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g2_3 g2_4 g2_2 g1_3 g3_3).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g2 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ g2_2 g2_3 (q_farT t (by omega) 1 2 (by norm_num)) g1_2 (q_farT t (by omega) 2 3 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ _ g3_11 g3_12 g3_10 g2_11 g4_11).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g3 t 10 11 9 (by norm_num) (by norm_num) _ _ _ _ _ g3_10 g3_11 g3_9 g2_10 rfl]
    generalize state t ((t : ℤ) - 10) 4 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g3 t 8 9 7 (by norm_num) (by norm_num) _ _ _ _ _ g3_8 g3_9 g3_7 g2_8 g4_8).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g3_7 g3_8 g3_6 g2_7 g4_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g3 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g3_6 g3_7 g3_5 g2_6 g4_6).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g3 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g3_5 g3_6 rfl g2_5 g4_5]
    generalize state t ((t : ℤ) - 4) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    rw [q_g3 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ g3_3 rfl (q_farT t (by omega) 2 3 (by norm_num)) g2_3 (q_farT t (by omega) 3 4 (by norm_num))]
    generalize state t ((t : ℤ) - 4) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g3 t 2 3 1 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 2 3 (by norm_num)) g3_3 (q_farT t (by omega) 1 3 (by norm_num)) g2_2 (q_farT t (by omega) 2 4 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g4 t 11 12 10 (by norm_num) (by norm_num) _ _ _ _ _ g4_11 g4_12 rfl g3_11 rfl]
    generalize state t ((t : ℤ) - 10) 4 = u0
    generalize state t ((t : ℤ) - 11) 5 = u1
    cases u0 <;> cases u1 <;> decide
  · intro x hx
    subst hx
    exact (q_g4 t 7 8 6 (by norm_num) (by norm_num) _ _ _ _ _ g4_7 g4_8 g4_6 g3_7 g5_7).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g4_6 g4_7 g4_5 g3_6 g5_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g4 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g4_5 g4_6 g4_4 g3_5 g5_5).trans (by decide)
  · intro x hx
    subst hx
    rw [q_g4 t 4 5 3 (by norm_num) (by norm_num) _ _ _ _ _ g4_4 g4_5 (q_farT t (by omega) 3 4 (by norm_num)) rfl (q_farT t (by omega) 4 5 (by norm_num))]
    generalize state t ((t : ℤ) - 4) 3 = u0
    cases u0 <;> decide
  · intro x hx
    subst hx
    exact (q_g4 t 3 4 2 (by norm_num) (by norm_num) _ _ _ _ _ (q_farT t (by omega) 3 4 (by norm_num)) g4_4 (q_farT t (by omega) 2 4 (by norm_num)) g3_3 (q_farT t (by omega) 3 5 (by norm_num))).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g5 t 6 7 5 (by norm_num) (by norm_num) _ _ _ _ _ g5_6 g5_7 g5_5 g4_6 g6_6).trans (by decide)
  · intro x hx
    subst hx
    exact (q_g5 t 5 6 4 (by norm_num) (by norm_num) _ _ _ _ _ g5_5 g5_6 (q_farT t (by omega) 4 5 (by norm_num)) g4_5 (q_farT t (by omega) 5 6 (by norm_num))).trans (by decide)

lemma q_E12 : E12 12 := q_e11 11 rfl q_E11

/-- The invariant at time 12. -/
lemma q_base : (Tip4 12 ∧ InE 12 13 ∧ OrE 12) := by
  have H := q_E12
  unfold E12 at H
  obtain ⟨h0_12, h0_11, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_12, h1_10, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_12, h2_11, h2_10, h2_9, h2_8, h2_7, h2_6, h2_5, h2_4, h2_3, h3_12, h3_11, h3_9, h3_8, h3_7, h3_6, h3_4, h3_3, h4_12, h4_8, h4_7, h4_6, h4_5, h4_4, h5_7, h5_6⟩ := H
  refine ⟨?_, ?_, ?_⟩
  · unfold Tip4
    exact ⟨h0_12, h0_11, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_12, h1_10, h1_9, h1_8, h1_7, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_10, h2_9, h2_8, h2_7, h2_6, h2_5, h2_4, h2_3, h3_9, h3_8, h3_7, h3_6, h3_4, h3_3, h4_8, h4_7, h4_6, h4_5, h4_4, h5_7, h5_6⟩
  · unfold InE
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
    · intro x hlo hx hm
      exfalso
      omega
  · unfold OrE
    exact ⟨h0_12 _ (by norm_num), h1_12 _ (by norm_num), h2_12 _ (by norm_num), h2_11 _ (by norm_num), h3_12 _ (by norm_num), h3_11 _ (by norm_num), h4_12 _ (by norm_num)⟩

/-- The invariant holds from time 12 on. -/
lemma q_inv (j : ℕ) : (Tip4 (8 * j + 12) ∧ InE (8 * j + 12) 13 ∧ OrE (8 * j + 12)) ∧
    (Tip5 (8 * j + 13) ∧ InO (8 * j + 13) 13 ∧ OrO (8 * j + 13)) ∧
    (Tip6 (8 * j + 14) ∧ InE (8 * j + 14) 13 ∧ OrE (8 * j + 14)) ∧
    (Tip7 (8 * j + 15) ∧ InO (8 * j + 15) 13 ∧ OrO (8 * j + 15)) ∧
    (Tip0 (8 * j + 16) ∧ InE (8 * j + 16) 13 ∧ OrE (8 * j + 16)) ∧
    (Tip1 (8 * j + 17) ∧ InO (8 * j + 17) 13 ∧ OrO (8 * j + 17)) ∧
    (Tip2 (8 * j + 18) ∧ InE (8 * j + 18) 13 ∧ OrE (8 * j + 18)) ∧
    (Tip3 (8 * j + 19) ∧ InO (8 * j + 19) 13 ∧ OrO (8 * j + 19)) := by
  induction j with
  | zero =>
    have A0 : (Tip4 12 ∧ InE 12 13 ∧ OrE 12) := q_base
    have A1 : (Tip5 13 ∧ InO 13 13 ∧ OrO 13) := q_full4 12 (by norm_num) (by norm_num) A0
    have A2 : (Tip6 14 ∧ InE 14 13 ∧ OrE 14) := q_full5 13 (by norm_num) (by norm_num) A1
    have A3 : (Tip7 15 ∧ InO 15 13 ∧ OrO 15) := q_full6 14 (by norm_num) (by norm_num) A2
    have A4 : (Tip0 16 ∧ InE 16 13 ∧ OrE 16) := q_full7 15 (by norm_num) (by norm_num) A3
    have A5 : (Tip1 17 ∧ InO 17 13 ∧ OrO 17) := q_full0 16 (by norm_num) (by norm_num) A4
    have A6 : (Tip2 18 ∧ InE 18 13 ∧ OrE 18) := q_full1 17 (by norm_num) (by norm_num) A5
    have A7 : (Tip3 19 ∧ InO 19 13 ∧ OrO 19) := q_full2 18 (by norm_num) (by norm_num) A6
    exact ⟨A0, A1, A2, A3, A4, A5, A6, A7⟩
  | succ j ih =>
    have A0 := q_full3 _ (by omega) (by omega) ih.2.2.2.2.2.2.2
    have A1 := q_full4 _ (by omega) (by omega) A0
    have A2 := q_full5 _ (by omega) (by omega) A1
    have A3 := q_full6 _ (by omega) (by omega) A2
    have A4 := q_full7 _ (by omega) (by omega) A3
    have A5 := q_full0 _ (by omega) (by omega) A4
    have A6 := q_full1 _ (by omega) (by omega) A5
    have A7 := q_full2 _ (by omega) (by omega) A6
    have e0 : 8 * (j + 1) + 12 = 8 * j + 19 + 1 := by ring
    have e1 : 8 * (j + 1) + 13 = 8 * j + 19 + 1 + 1 := by ring
    have e2 : 8 * (j + 1) + 14 = 8 * j + 19 + 1 + 1 + 1 := by ring
    have e3 : 8 * (j + 1) + 15 = 8 * j + 19 + 1 + 1 + 1 + 1 := by ring
    have e4 : 8 * (j + 1) + 16 = 8 * j + 19 + 1 + 1 + 1 + 1 + 1 := by ring
    have e5 : 8 * (j + 1) + 17 = 8 * j + 19 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    have e6 : 8 * (j + 1) + 18 = 8 * j + 19 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    have e7 : 8 * (j + 1) + 19 = 8 * j + 19 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
    exact ⟨A0, A1, A2, A3, A4, A5, A6, A7⟩

lemma q_at4 (t : ℕ) (hT : 12 ≤ t) (ht : t % 8 = 4) : (Tip4 t ∧ InE t 13 ∧ OrE t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 8 * j + 12 := ⟨(t - 12) / 8, by omega⟩
  exact (q_inv j).1

lemma q_at5 (t : ℕ) (hT : 12 ≤ t) (ht : t % 8 = 5) : (Tip5 t ∧ InO t 13 ∧ OrO t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 8 * j + 13 := ⟨(t - 13) / 8, by omega⟩
  exact (q_inv j).2.1

lemma q_at6 (t : ℕ) (hT : 12 ≤ t) (ht : t % 8 = 6) : (Tip6 t ∧ InE t 13 ∧ OrE t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 8 * j + 14 := ⟨(t - 14) / 8, by omega⟩
  exact (q_inv j).2.2.1

lemma q_at7 (t : ℕ) (hT : 12 ≤ t) (ht : t % 8 = 7) : (Tip7 t ∧ InO t 13 ∧ OrO t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 8 * j + 15 := ⟨(t - 15) / 8, by omega⟩
  exact (q_inv j).2.2.2.1

lemma q_at0 (t : ℕ) (hT : 12 ≤ t) (ht : t % 8 = 0) : (Tip0 t ∧ InE t 13 ∧ OrE t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 8 * j + 16 := ⟨(t - 16) / 8, by omega⟩
  exact (q_inv j).2.2.2.2.1

lemma q_at1 (t : ℕ) (hT : 12 ≤ t) (ht : t % 8 = 1) : (Tip1 t ∧ InO t 13 ∧ OrO t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 8 * j + 17 := ⟨(t - 17) / 8, by omega⟩
  exact (q_inv j).2.2.2.2.2.1

lemma q_at2 (t : ℕ) (hT : 12 ≤ t) (ht : t % 8 = 2) : (Tip2 t ∧ InE t 13 ∧ OrE t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 8 * j + 18 := ⟨(t - 18) / 8, by omega⟩
  exact (q_inv j).2.2.2.2.2.2.1

lemma q_at3 (t : ℕ) (hT : 12 ≤ t) (ht : t % 8 = 3) : (Tip3 t ∧ InO t 13 ∧ OrO t) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 8 * j + 19 := ⟨(t - 19) / 8, by omega⟩
  exact (q_inv j).2.2.2.2.2.2.2

/-- The digits: the axis cell `(i, 0)` at time `n`. -/
def gsq (n i : ℕ) : ℕ := (state n (i : ℤ) 0).toNat

/-- The periodic digit string at even times. -/
def pcE (i : ℕ) : ℕ := if i = 0 then 1 else if i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 then 1 else 0

/-- The periodic digit string at odd times. -/
def pcO (i : ℕ) : ℕ := if i = 0 then 0 else if i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 then 1 else 0

/-- The value of the digit string `g 0, ..., g (n - 1)` (least significant first). -/
def Dq (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Dq g n + g n * 10 ^ n

/-- The digit sum as a natural number. -/
def aN (n : ℕ) : ℕ := Dq (gsq n) (n + 1)

lemma q_sum (g : ℕ → ℕ) (n : ℕ) : ∑ k ∈ Finset.range n, g k * 10 ^ k = Dq g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih, Dq]

lemma q_link (g : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), g (n - i) * 10 ^ (n - i) = Dq g (n + 1) := by
  rw [← q_sum]
  exact Finset.sum_range_reflect (fun k => g k * 10 ^ k) (n + 1)

lemma q_sumN (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (state n ((j : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - j) = aN n := by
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

lemma q_tipn (g : ℕ → ℕ) (m : ℕ) : Dq g (m + 10 + 1) =
    Dq g m + g m * 10 ^ m + g (m + 1) * 10 ^ (m + 1) + g (m + 2) * 10 ^ (m + 2) + g (m + 3) * 10 ^ (m + 3) + g (m + 4) * 10 ^ (m + 4) + g (m + 5) * 10 ^ (m + 5) + g (m + 6) * 10 ^ (m + 6) + g (m + 7) * 10 ^ (m + 7) + g (m + 8) * 10 ^ (m + 8) + g (m + 9) * 10 ^ (m + 9) + g (m + 10) * 10 ^ (m + 10) := rfl

lemma q_two (g : ℕ → ℕ) (m : ℕ) : Dq g (m + 1 + 1) = Dq g m + g m * 10 ^ m + g (m + 1) * 10 ^ (m + 1) := rfl

lemma q_a_eq (n : ℕ) : a n = ((aN n : ℕ) : ℤ) := by
  rw [← q_sumN]
  unfold a
  push_cast
  rfl

/-- Times `m + 10 ≡ 0 (mod 8)`: the periodic string of length `m`, then the 11 digits of the tip. -/
lemma q_R0 (m : ℕ) (hM : 2 ≤ m) (hm : (m + 10) % 8 = 0) : aN (m + 10) = Dq pcE m + 111110110 * 10 ^ m := by
  have H := q_at0 (m + 10) (by omega) hm
  have A := q_A0 (m + 10) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  unfold Tip0 at H
  obtain ⟨-, -, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold InE at A
  obtain ⟨a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, -, -, -, -, -, -, -, -, -⟩ := A
  unfold OrE at O
  obtain ⟨o0_0, -, -, -, -, -, -⟩ := O
  have s0 : state (m + 10) ((m : ℕ) : ℤ) 0 = false := h0_10 _ (by omega)
  have e0 : gsq (m + 10) m = 0 := congrArg Bool.toNat s0
  have s1 : state (m + 10) ((m + 1 : ℕ) : ℤ) 0 = true := h0_9 _ (by omega)
  have e1 : gsq (m + 10) (m + 1) = 1 := congrArg Bool.toNat s1
  have s2 : state (m + 10) ((m + 2 : ℕ) : ℤ) 0 = true := h0_8 _ (by omega)
  have e2 : gsq (m + 10) (m + 2) = 1 := congrArg Bool.toNat s2
  have s3 : state (m + 10) ((m + 3 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e3 : gsq (m + 10) (m + 3) = 0 := congrArg Bool.toNat s3
  have s4 : state (m + 10) ((m + 4 : ℕ) : ℤ) 0 = true := h0_6 _ (by omega)
  have e4 : gsq (m + 10) (m + 4) = 1 := congrArg Bool.toNat s4
  have s5 : state (m + 10) ((m + 5 : ℕ) : ℤ) 0 = true := h0_5 _ (by omega)
  have e5 : gsq (m + 10) (m + 5) = 1 := congrArg Bool.toNat s5
  have s6 : state (m + 10) ((m + 6 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e6 : gsq (m + 10) (m + 6) = 1 := congrArg Bool.toNat s6
  have s7 : state (m + 10) ((m + 7 : ℕ) : ℤ) 0 = true := h0_3 _ (by omega)
  have e7 : gsq (m + 10) (m + 7) = 1 := congrArg Bool.toNat s7
  have s8 : state (m + 10) ((m + 8 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e8 : gsq (m + 10) (m + 8) = 1 := congrArg Bool.toNat s8
  have s9 : state (m + 10) ((m + 9 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e9 : gsq (m + 10) (m + 9) = 0 := congrArg Bool.toNat s9
  have s10 : state (m + 10) ((m + 10 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e10 : gsq (m + 10) (m + 10) = 0 := congrArg Bool.toNat s10
  have hD : Dq (gsq (m + 10)) m = Dq pcE m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | h0
    · have hs : state (m + 10) ((0 : ℕ) : ℤ) 0 = true := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hD]
  ring

/-- Times `m + 10 ≡ 1 (mod 8)`: the periodic string of length `m`, then the 11 digits of the tip. -/
lemma q_R1 (m : ℕ) (hM : 2 ≤ m) (hm : (m + 10) % 8 = 1) : aN (m + 10) = Dq pcO m + 11111011 * 10 ^ m := by
  have H := q_at1 (m + 10) (by omega) hm
  have A := q_A1 (m + 10) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  unfold Tip1 at H
  obtain ⟨-, -, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold InO at A
  obtain ⟨a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, -, -, -, -, -, -, -, -, -⟩ := A
  unfold OrO at O
  obtain ⟨o0_0, -, -, -, -, -, -⟩ := O
  have s0 : state (m + 10) ((m : ℕ) : ℤ) 0 = true := h0_10 _ (by omega)
  have e0 : gsq (m + 10) m = 1 := congrArg Bool.toNat s0
  have s1 : state (m + 10) ((m + 1 : ℕ) : ℤ) 0 = true := h0_9 _ (by omega)
  have e1 : gsq (m + 10) (m + 1) = 1 := congrArg Bool.toNat s1
  have s2 : state (m + 10) ((m + 2 : ℕ) : ℤ) 0 = false := h0_8 _ (by omega)
  have e2 : gsq (m + 10) (m + 2) = 0 := congrArg Bool.toNat s2
  have s3 : state (m + 10) ((m + 3 : ℕ) : ℤ) 0 = true := h0_7 _ (by omega)
  have e3 : gsq (m + 10) (m + 3) = 1 := congrArg Bool.toNat s3
  have s4 : state (m + 10) ((m + 4 : ℕ) : ℤ) 0 = true := h0_6 _ (by omega)
  have e4 : gsq (m + 10) (m + 4) = 1 := congrArg Bool.toNat s4
  have s5 : state (m + 10) ((m + 5 : ℕ) : ℤ) 0 = true := h0_5 _ (by omega)
  have e5 : gsq (m + 10) (m + 5) = 1 := congrArg Bool.toNat s5
  have s6 : state (m + 10) ((m + 6 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e6 : gsq (m + 10) (m + 6) = 1 := congrArg Bool.toNat s6
  have s7 : state (m + 10) ((m + 7 : ℕ) : ℤ) 0 = true := h0_3 _ (by omega)
  have e7 : gsq (m + 10) (m + 7) = 1 := congrArg Bool.toNat s7
  have s8 : state (m + 10) ((m + 8 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e8 : gsq (m + 10) (m + 8) = 0 := congrArg Bool.toNat s8
  have s9 : state (m + 10) ((m + 9 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e9 : gsq (m + 10) (m + 9) = 0 := congrArg Bool.toNat s9
  have s10 : state (m + 10) ((m + 10 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e10 : gsq (m + 10) (m + 10) = 0 := congrArg Bool.toNat s10
  have hD : Dq (gsq (m + 10)) m = Dq pcO m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | h0
    · have hs : state (m + 10) ((0 : ℕ) : ℤ) 0 = false := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hD]
  ring

/-- Times `m + 10 ≡ 2 (mod 8)`: the periodic string of length `m`, then the 11 digits of the tip. -/
lemma q_R2 (m : ℕ) (hM : 2 ≤ m) (hm : (m + 10) % 8 = 2) : aN (m + 10) = Dq pcE m + 101010101 * 10 ^ m := by
  have H := q_at2 (m + 10) (by omega) hm
  have A := q_A2 (m + 10) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  unfold Tip2 at H
  obtain ⟨-, -, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold InE at A
  obtain ⟨a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, -, -, -, -, -, -, -, -, -⟩ := A
  unfold OrE at O
  obtain ⟨o0_0, -, -, -, -, -, -⟩ := O
  have s0 : state (m + 10) ((m : ℕ) : ℤ) 0 = true := h0_10 _ (by omega)
  have e0 : gsq (m + 10) m = 1 := congrArg Bool.toNat s0
  have s1 : state (m + 10) ((m + 1 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e1 : gsq (m + 10) (m + 1) = 0 := congrArg Bool.toNat s1
  have s2 : state (m + 10) ((m + 2 : ℕ) : ℤ) 0 = true := h0_8 _ (by omega)
  have e2 : gsq (m + 10) (m + 2) = 1 := congrArg Bool.toNat s2
  have s3 : state (m + 10) ((m + 3 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e3 : gsq (m + 10) (m + 3) = 0 := congrArg Bool.toNat s3
  have s4 : state (m + 10) ((m + 4 : ℕ) : ℤ) 0 = true := h0_6 _ (by omega)
  have e4 : gsq (m + 10) (m + 4) = 1 := congrArg Bool.toNat s4
  have s5 : state (m + 10) ((m + 5 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e5 : gsq (m + 10) (m + 5) = 0 := congrArg Bool.toNat s5
  have s6 : state (m + 10) ((m + 6 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e6 : gsq (m + 10) (m + 6) = 1 := congrArg Bool.toNat s6
  have s7 : state (m + 10) ((m + 7 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e7 : gsq (m + 10) (m + 7) = 0 := congrArg Bool.toNat s7
  have s8 : state (m + 10) ((m + 8 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e8 : gsq (m + 10) (m + 8) = 1 := congrArg Bool.toNat s8
  have s9 : state (m + 10) ((m + 9 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e9 : gsq (m + 10) (m + 9) = 0 := congrArg Bool.toNat s9
  have s10 : state (m + 10) ((m + 10 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e10 : gsq (m + 10) (m + 10) = 0 := congrArg Bool.toNat s10
  have hD : Dq (gsq (m + 10)) m = Dq pcE m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | h0
    · have hs : state (m + 10) ((0 : ℕ) : ℤ) 0 = true := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hD]
  ring

/-- Times `m + 10 ≡ 3 (mod 8)`: the periodic string of length `m`, then the 11 digits of the tip. -/
lemma q_R3 (m : ℕ) (hM : 2 ≤ m) (hm : (m + 10) % 8 = 3) : aN (m + 10) = Dq pcO m + 0 * 10 ^ m := by
  have H := q_at3 (m + 10) (by omega) hm
  have A := q_A3 (m + 10) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  unfold Tip3 at H
  obtain ⟨-, -, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold InO at A
  obtain ⟨a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, -, -, -, -, -, -, -, -, -⟩ := A
  unfold OrO at O
  obtain ⟨o0_0, -, -, -, -, -, -⟩ := O
  have s0 : state (m + 10) ((m : ℕ) : ℤ) 0 = false := h0_10 _ (by omega)
  have e0 : gsq (m + 10) m = 0 := congrArg Bool.toNat s0
  have s1 : state (m + 10) ((m + 1 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e1 : gsq (m + 10) (m + 1) = 0 := congrArg Bool.toNat s1
  have s2 : state (m + 10) ((m + 2 : ℕ) : ℤ) 0 = false := h0_8 _ (by omega)
  have e2 : gsq (m + 10) (m + 2) = 0 := congrArg Bool.toNat s2
  have s3 : state (m + 10) ((m + 3 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e3 : gsq (m + 10) (m + 3) = 0 := congrArg Bool.toNat s3
  have s4 : state (m + 10) ((m + 4 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e4 : gsq (m + 10) (m + 4) = 0 := congrArg Bool.toNat s4
  have s5 : state (m + 10) ((m + 5 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e5 : gsq (m + 10) (m + 5) = 0 := congrArg Bool.toNat s5
  have s6 : state (m + 10) ((m + 6 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e6 : gsq (m + 10) (m + 6) = 0 := congrArg Bool.toNat s6
  have s7 : state (m + 10) ((m + 7 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e7 : gsq (m + 10) (m + 7) = 0 := congrArg Bool.toNat s7
  have s8 : state (m + 10) ((m + 8 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e8 : gsq (m + 10) (m + 8) = 0 := congrArg Bool.toNat s8
  have s9 : state (m + 10) ((m + 9 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e9 : gsq (m + 10) (m + 9) = 0 := congrArg Bool.toNat s9
  have s10 : state (m + 10) ((m + 10 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e10 : gsq (m + 10) (m + 10) = 0 := congrArg Bool.toNat s10
  have hD : Dq (gsq (m + 10)) m = Dq pcO m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | h0
    · have hs : state (m + 10) ((0 : ℕ) : ℤ) 0 = false := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hD]
  ring

/-- Times `m + 10 ≡ 4 (mod 8)`: the periodic string of length `m`, then the 11 digits of the tip. -/
lemma q_R4 (m : ℕ) (hM : 2 ≤ m) (hm : (m + 10) % 8 = 4) : aN (m + 10) = Dq pcE m + 111111011 * 10 ^ m := by
  have H := q_at4 (m + 10) (by omega) hm
  have A := q_A4 (m + 10) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  unfold Tip4 at H
  obtain ⟨-, -, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold InE at A
  obtain ⟨a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, -, -, -, -, -, -, -, -, -⟩ := A
  unfold OrE at O
  obtain ⟨o0_0, -, -, -, -, -, -⟩ := O
  have s0 : state (m + 10) ((m : ℕ) : ℤ) 0 = true := h0_10 _ (by omega)
  have e0 : gsq (m + 10) m = 1 := congrArg Bool.toNat s0
  have s1 : state (m + 10) ((m + 1 : ℕ) : ℤ) 0 = true := h0_9 _ (by omega)
  have e1 : gsq (m + 10) (m + 1) = 1 := congrArg Bool.toNat s1
  have s2 : state (m + 10) ((m + 2 : ℕ) : ℤ) 0 = false := h0_8 _ (by omega)
  have e2 : gsq (m + 10) (m + 2) = 0 := congrArg Bool.toNat s2
  have s3 : state (m + 10) ((m + 3 : ℕ) : ℤ) 0 = true := h0_7 _ (by omega)
  have e3 : gsq (m + 10) (m + 3) = 1 := congrArg Bool.toNat s3
  have s4 : state (m + 10) ((m + 4 : ℕ) : ℤ) 0 = true := h0_6 _ (by omega)
  have e4 : gsq (m + 10) (m + 4) = 1 := congrArg Bool.toNat s4
  have s5 : state (m + 10) ((m + 5 : ℕ) : ℤ) 0 = true := h0_5 _ (by omega)
  have e5 : gsq (m + 10) (m + 5) = 1 := congrArg Bool.toNat s5
  have s6 : state (m + 10) ((m + 6 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e6 : gsq (m + 10) (m + 6) = 1 := congrArg Bool.toNat s6
  have s7 : state (m + 10) ((m + 7 : ℕ) : ℤ) 0 = true := h0_3 _ (by omega)
  have e7 : gsq (m + 10) (m + 7) = 1 := congrArg Bool.toNat s7
  have s8 : state (m + 10) ((m + 8 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e8 : gsq (m + 10) (m + 8) = 1 := congrArg Bool.toNat s8
  have s9 : state (m + 10) ((m + 9 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e9 : gsq (m + 10) (m + 9) = 0 := congrArg Bool.toNat s9
  have s10 : state (m + 10) ((m + 10 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e10 : gsq (m + 10) (m + 10) = 0 := congrArg Bool.toNat s10
  have hD : Dq (gsq (m + 10)) m = Dq pcE m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | h0
    · have hs : state (m + 10) ((0 : ℕ) : ℤ) 0 = true := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hD]
  ring

/-- Times `m + 10 ≡ 5 (mod 8)`: the periodic string of length `m`, then the 11 digits of the tip. -/
lemma q_R5 (m : ℕ) (hM : 2 ≤ m) (hm : (m + 10) % 8 = 5) : aN (m + 10) = Dq pcO m + 11110101 * 10 ^ m := by
  have H := q_at5 (m + 10) (by omega) hm
  have A := q_A5 (m + 10) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  unfold Tip5 at H
  obtain ⟨-, -, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold InO at A
  obtain ⟨a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, -, -, -, -, -, -, -, -, -⟩ := A
  unfold OrO at O
  obtain ⟨o0_0, -, -, -, -, -, -⟩ := O
  have s0 : state (m + 10) ((m : ℕ) : ℤ) 0 = true := h0_10 _ (by omega)
  have e0 : gsq (m + 10) m = 1 := congrArg Bool.toNat s0
  have s1 : state (m + 10) ((m + 1 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e1 : gsq (m + 10) (m + 1) = 0 := congrArg Bool.toNat s1
  have s2 : state (m + 10) ((m + 2 : ℕ) : ℤ) 0 = true := h0_8 _ (by omega)
  have e2 : gsq (m + 10) (m + 2) = 1 := congrArg Bool.toNat s2
  have s3 : state (m + 10) ((m + 3 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e3 : gsq (m + 10) (m + 3) = 0 := congrArg Bool.toNat s3
  have s4 : state (m + 10) ((m + 4 : ℕ) : ℤ) 0 = true := h0_6 _ (by omega)
  have e4 : gsq (m + 10) (m + 4) = 1 := congrArg Bool.toNat s4
  have s5 : state (m + 10) ((m + 5 : ℕ) : ℤ) 0 = true := h0_5 _ (by omega)
  have e5 : gsq (m + 10) (m + 5) = 1 := congrArg Bool.toNat s5
  have s6 : state (m + 10) ((m + 6 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e6 : gsq (m + 10) (m + 6) = 1 := congrArg Bool.toNat s6
  have s7 : state (m + 10) ((m + 7 : ℕ) : ℤ) 0 = true := h0_3 _ (by omega)
  have e7 : gsq (m + 10) (m + 7) = 1 := congrArg Bool.toNat s7
  have s8 : state (m + 10) ((m + 8 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e8 : gsq (m + 10) (m + 8) = 0 := congrArg Bool.toNat s8
  have s9 : state (m + 10) ((m + 9 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e9 : gsq (m + 10) (m + 9) = 0 := congrArg Bool.toNat s9
  have s10 : state (m + 10) ((m + 10 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e10 : gsq (m + 10) (m + 10) = 0 := congrArg Bool.toNat s10
  have hD : Dq (gsq (m + 10)) m = Dq pcO m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | h0
    · have hs : state (m + 10) ((0 : ℕ) : ℤ) 0 = false := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hD]
  ring

/-- Times `m + 10 ≡ 6 (mod 8)`: the periodic string of length `m`, then the 11 digits of the tip. -/
lemma q_R6 (m : ℕ) (hM : 2 ≤ m) (hm : (m + 10) % 8 = 6) : aN (m + 10) = Dq pcE m + 101011000 * 10 ^ m := by
  have H := q_at6 (m + 10) (by omega) hm
  have A := q_A6 (m + 10) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  unfold Tip6 at H
  obtain ⟨-, -, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold InE at A
  obtain ⟨a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, -, -, -, -, -, -, -, -, -⟩ := A
  unfold OrE at O
  obtain ⟨o0_0, -, -, -, -, -, -⟩ := O
  have s0 : state (m + 10) ((m : ℕ) : ℤ) 0 = false := h0_10 _ (by omega)
  have e0 : gsq (m + 10) m = 0 := congrArg Bool.toNat s0
  have s1 : state (m + 10) ((m + 1 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e1 : gsq (m + 10) (m + 1) = 0 := congrArg Bool.toNat s1
  have s2 : state (m + 10) ((m + 2 : ℕ) : ℤ) 0 = false := h0_8 _ (by omega)
  have e2 : gsq (m + 10) (m + 2) = 0 := congrArg Bool.toNat s2
  have s3 : state (m + 10) ((m + 3 : ℕ) : ℤ) 0 = true := h0_7 _ (by omega)
  have e3 : gsq (m + 10) (m + 3) = 1 := congrArg Bool.toNat s3
  have s4 : state (m + 10) ((m + 4 : ℕ) : ℤ) 0 = true := h0_6 _ (by omega)
  have e4 : gsq (m + 10) (m + 4) = 1 := congrArg Bool.toNat s4
  have s5 : state (m + 10) ((m + 5 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e5 : gsq (m + 10) (m + 5) = 0 := congrArg Bool.toNat s5
  have s6 : state (m + 10) ((m + 6 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e6 : gsq (m + 10) (m + 6) = 1 := congrArg Bool.toNat s6
  have s7 : state (m + 10) ((m + 7 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e7 : gsq (m + 10) (m + 7) = 0 := congrArg Bool.toNat s7
  have s8 : state (m + 10) ((m + 8 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e8 : gsq (m + 10) (m + 8) = 1 := congrArg Bool.toNat s8
  have s9 : state (m + 10) ((m + 9 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e9 : gsq (m + 10) (m + 9) = 0 := congrArg Bool.toNat s9
  have s10 : state (m + 10) ((m + 10 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e10 : gsq (m + 10) (m + 10) = 0 := congrArg Bool.toNat s10
  have hD : Dq (gsq (m + 10)) m = Dq pcE m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | h0
    · have hs : state (m + 10) ((0 : ℕ) : ℤ) 0 = true := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 0 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcE i = 1 := by
          unfold pcE
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hD]
  ring

/-- Times `m + 10 ≡ 7 (mod 8)`: the periodic string of length `m`, then the 11 digits of the tip. -/
lemma q_R7 (m : ℕ) (hM : 2 ≤ m) (hm : (m + 10) % 8 = 7) : aN (m + 10) = Dq pcO m + 1101 * 10 ^ m := by
  have H := q_at7 (m + 10) (by omega) hm
  have A := q_A7 (m + 10) hm H.1 H.2.1
  obtain ⟨H, -, O⟩ := H
  unfold Tip7 at H
  obtain ⟨-, -, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold InO at A
  obtain ⟨a0_0, a0_1, a0_2, a0_3, a0_4, a0_5, a0_6, a0_7, -, -, -, -, -, -, -, -, -⟩ := A
  unfold OrO at O
  obtain ⟨o0_0, -, -, -, -, -, -⟩ := O
  have s0 : state (m + 10) ((m : ℕ) : ℤ) 0 = true := h0_10 _ (by omega)
  have e0 : gsq (m + 10) m = 1 := congrArg Bool.toNat s0
  have s1 : state (m + 10) ((m + 1 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e1 : gsq (m + 10) (m + 1) = 0 := congrArg Bool.toNat s1
  have s2 : state (m + 10) ((m + 2 : ℕ) : ℤ) 0 = true := h0_8 _ (by omega)
  have e2 : gsq (m + 10) (m + 2) = 1 := congrArg Bool.toNat s2
  have s3 : state (m + 10) ((m + 3 : ℕ) : ℤ) 0 = true := h0_7 _ (by omega)
  have e3 : gsq (m + 10) (m + 3) = 1 := congrArg Bool.toNat s3
  have s4 : state (m + 10) ((m + 4 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e4 : gsq (m + 10) (m + 4) = 0 := congrArg Bool.toNat s4
  have s5 : state (m + 10) ((m + 5 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e5 : gsq (m + 10) (m + 5) = 0 := congrArg Bool.toNat s5
  have s6 : state (m + 10) ((m + 6 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e6 : gsq (m + 10) (m + 6) = 0 := congrArg Bool.toNat s6
  have s7 : state (m + 10) ((m + 7 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e7 : gsq (m + 10) (m + 7) = 0 := congrArg Bool.toNat s7
  have s8 : state (m + 10) ((m + 8 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e8 : gsq (m + 10) (m + 8) = 0 := congrArg Bool.toNat s8
  have s9 : state (m + 10) ((m + 9 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e9 : gsq (m + 10) (m + 9) = 0 := congrArg Bool.toNat s9
  have s10 : state (m + 10) ((m + 10 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e10 : gsq (m + 10) (m + 10) = 0 := congrArg Bool.toNat s10
  have hD : Dq (gsq (m + 10)) m = Dq pcO m := by
    apply q_congr
    intro i hi
    rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | h0
    · have hs : state (m + 10) ((0 : ℕ) : ℤ) 0 = false := by
        rw [show ((0 : ℕ) : ℤ) = 0 by norm_num]
        exact o0_0
      exact congrArg Bool.toNat hs
    · obtain ⟨c, h⟩ : ∃ c, i % 8 = c := ⟨_, rfl⟩
      have hc : c < 8 := by omega
      interval_cases c
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_0 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_1 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_2 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_3 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_4 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_5 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = false := a0_6 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 0 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_neg (show ¬ (i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7) by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
      · have hs : state (m + 10) ((i : ℕ) : ℤ) 0 = true := a0_7 _ (by omega) (by omega) (by omega)
        have hp : pcO i = 1 := by
          unfold pcO
          rw [if_neg (show ¬ i = 0 by omega), if_pos (show i % 8 = 0 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 7 by omega)]
        rw [hp]
        exact congrArg Bool.toNat hs
  unfold aN
  rw [q_tipn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hD]
  ring

/-- Two steps later, times `m + 10 ≡ 0 (mod 8)`. -/
lemma q_T0 (m : ℕ) (hM : 2 ≤ m) (hm : (m + 10) % 8 = 0) : aN (m + 12) + 111110110 * 10 ^ m = aN (m + 10) + 10101010110 * 10 ^ m := by
  have h1 := q_R0 m hM hm
  have h2 : aN (m + 12) = Dq pcE (m + 1 + 1) + 101010101 * 10 ^ (m + 2) := q_R2 (m + 2) (by omega) (by omega)
  have v0 : pcE m = 0 := by
    unfold pcE
    rw [if_neg (show ¬ m = 0 by omega), if_neg (show ¬ (m % 8 = 0 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 7) by omega)]
  have v1 : pcE (m + 1) = 1 := by
    unfold pcE
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_pos (show (m + 1) % 8 = 0 ∨ (m + 1) % 8 = 2 ∨ (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 7 by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcE m = d at h1 h2
  omega

/-- Two steps later, times `m + 10 ≡ 1 (mod 8)`. -/
lemma q_T1 (m : ℕ) (hM : 2 ≤ m) (hm : (m + 10) % 8 = 1) : aN (m + 12) + 11111011 * 10 ^ m = aN (m + 10) + 11 * 10 ^ m := by
  have h1 := q_R1 m hM hm
  have h2 : aN (m + 12) = Dq pcO (m + 1 + 1) + 0 * 10 ^ (m + 2) := q_R3 (m + 2) (by omega) (by omega)
  have v0 : pcO m = 1 := by
    unfold pcO
    rw [if_neg (show ¬ m = 0 by omega), if_pos (show m % 8 = 0 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 7 by omega)]
  have v1 : pcO (m + 1) = 1 := by
    unfold pcO
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_pos (show (m + 1) % 8 = 0 ∨ (m + 1) % 8 = 2 ∨ (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 7 by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcO m = d at h1 h2
  omega

/-- Two steps later, times `m + 10 ≡ 2 (mod 8)`. -/
lemma q_T2 (m : ℕ) (hM : 2 ≤ m) (hm : (m + 10) % 8 = 2) : aN (m + 12) + 101010101 * 10 ^ m = aN (m + 10) + 11111101101 * 10 ^ m := by
  have h1 := q_R2 m hM hm
  have h2 : aN (m + 12) = Dq pcE (m + 1 + 1) + 111111011 * 10 ^ (m + 2) := q_R4 (m + 2) (by omega) (by omega)
  have v0 : pcE m = 1 := by
    unfold pcE
    rw [if_neg (show ¬ m = 0 by omega), if_pos (show m % 8 = 0 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 7 by omega)]
  have v1 : pcE (m + 1) = 0 := by
    unfold pcE
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_neg (show ¬ ((m + 1) % 8 = 0 ∨ (m + 1) % 8 = 2 ∨ (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 7) by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcE m = d at h1 h2
  omega

/-- Two steps later, times `m + 10 ≡ 3 (mod 8)`. -/
lemma q_T3 (m : ℕ) (hM : 2 ≤ m) (hm : (m + 10) % 8 = 3) : aN (m + 12) + 0 * 10 ^ m = aN (m + 10) + 1111010110 * 10 ^ m := by
  have h1 := q_R3 m hM hm
  have h2 : aN (m + 12) = Dq pcO (m + 1 + 1) + 11110101 * 10 ^ (m + 2) := q_R5 (m + 2) (by omega) (by omega)
  have v0 : pcO m = 0 := by
    unfold pcO
    rw [if_neg (show ¬ m = 0 by omega), if_neg (show ¬ (m % 8 = 0 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 7) by omega)]
  have v1 : pcO (m + 1) = 1 := by
    unfold pcO
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_pos (show (m + 1) % 8 = 0 ∨ (m + 1) % 8 = 2 ∨ (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 7 by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcO m = d at h1 h2
  omega

/-- Two steps later, times `m + 10 ≡ 4 (mod 8)`. -/
lemma q_T4 (m : ℕ) (hM : 2 ≤ m) (hm : (m + 10) % 8 = 4) : aN (m + 12) + 111111011 * 10 ^ m = aN (m + 10) + 10101100011 * 10 ^ m := by
  have h1 := q_R4 m hM hm
  have h2 : aN (m + 12) = Dq pcE (m + 1 + 1) + 101011000 * 10 ^ (m + 2) := q_R6 (m + 2) (by omega) (by omega)
  have v0 : pcE m = 1 := by
    unfold pcE
    rw [if_neg (show ¬ m = 0 by omega), if_pos (show m % 8 = 0 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 7 by omega)]
  have v1 : pcE (m + 1) = 1 := by
    unfold pcE
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_pos (show (m + 1) % 8 = 0 ∨ (m + 1) % 8 = 2 ∨ (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 7 by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcE m = d at h1 h2
  omega

/-- Two steps later, times `m + 10 ≡ 5 (mod 8)`. -/
lemma q_T5 (m : ℕ) (hM : 2 ≤ m) (hm : (m + 10) % 8 = 5) : aN (m + 12) + 11110101 * 10 ^ m = aN (m + 10) + 110101 * 10 ^ m := by
  have h1 := q_R5 m hM hm
  have h2 : aN (m + 12) = Dq pcO (m + 1 + 1) + 1101 * 10 ^ (m + 2) := q_R7 (m + 2) (by omega) (by omega)
  have v0 : pcO m = 1 := by
    unfold pcO
    rw [if_neg (show ¬ m = 0 by omega), if_pos (show m % 8 = 0 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 7 by omega)]
  have v1 : pcO (m + 1) = 0 := by
    unfold pcO
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_neg (show ¬ ((m + 1) % 8 = 0 ∨ (m + 1) % 8 = 2 ∨ (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 7) by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcO m = d at h1 h2
  omega

/-- Two steps later, times `m + 10 ≡ 6 (mod 8)`. -/
lemma q_T6 (m : ℕ) (hM : 2 ≤ m) (hm : (m + 10) % 8 = 6) : aN (m + 12) + 101011000 * 10 ^ m = aN (m + 10) + 11111011000 * 10 ^ m := by
  have h1 := q_R6 m hM hm
  have h2 : aN (m + 12) = Dq pcE (m + 1 + 1) + 111110110 * 10 ^ (m + 2) := q_R0 (m + 2) (by omega) (by omega)
  have v0 : pcE m = 0 := by
    unfold pcE
    rw [if_neg (show ¬ m = 0 by omega), if_neg (show ¬ (m % 8 = 0 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 7) by omega)]
  have v1 : pcE (m + 1) = 0 := by
    unfold pcE
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_neg (show ¬ ((m + 1) % 8 = 0 ∨ (m + 1) % 8 = 2 ∨ (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 7) by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcE m = d at h1 h2
  omega

/-- Two steps later, times `m + 10 ≡ 7 (mod 8)`. -/
lemma q_T7 (m : ℕ) (hM : 2 ≤ m) (hm : (m + 10) % 8 = 7) : aN (m + 12) + 1101 * 10 ^ m = aN (m + 10) + 1111101100 * 10 ^ m := by
  have h1 := q_R7 m hM hm
  have h2 : aN (m + 12) = Dq pcO (m + 1 + 1) + 11111011 * 10 ^ (m + 2) := q_R1 (m + 2) (by omega) (by omega)
  have v0 : pcO m = 0 := by
    unfold pcO
    rw [if_neg (show ¬ m = 0 by omega), if_neg (show ¬ (m % 8 = 0 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 7) by omega)]
  have v1 : pcO (m + 1) = 0 := by
    unfold pcO
    rw [if_neg (show ¬ (m + 1) = 0 by omega), if_neg (show ¬ ((m + 1) % 8 = 0 ∨ (m + 1) % 8 = 2 ∨ (m + 1) % 8 = 3 ∨ (m + 1) % 8 = 7) by omega)]
  rw [q_two, v0, v1, show (10 : ℕ) ^ (m + 1) = 10 * 10 ^ m by ring,
    show (10 : ℕ) ^ (m + 2) = 100 * 10 ^ m by ring] at h2
  generalize (10 : ℕ) ^ m = Pw at h1 h2 ⊢
  generalize Dq pcO m = d at h1 h2
  omega

lemma q_v0 : aN 0 = 1 := by decide
lemma q_v1 : aN 1 = 0 := by decide
lemma q_dq2 (g : ℕ → ℕ) : Dq g 3 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 := rfl
lemma q_vg2 (t : ℕ) (ht : t = 2) (H : E2 t) : aN t = 1 := by
  unfold E2 at H
  obtain ⟨-, -, h0_2, h0_1, h0_0, -, -⟩ := H
  have s0 : state t ((0 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e0 : gsq t 0 = 1 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e2 : gsq t 2 = 0 := congrArg Bool.toNat s2
  have h1 : aN t = Dq (gsq t) 3 := by
    unfold aN
    rw [show t + 1 = 3 by omega]
  rw [h1, q_dq2, e0, e1, e2]
  first | done | norm_num
lemma q_v2 : aN 2 = 1 := q_vg2 2 rfl q_E2
lemma q_dq3 (g : ℕ → ℕ) : Dq g 4 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 := rfl
lemma q_vg3 (t : ℕ) (ht : t = 3) (H : E3 t) : aN t = 0 := by
  unfold E3 at H
  obtain ⟨-, -, -, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -⟩ := H
  have s0 : state t ((0 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e0 : gsq t 0 = 0 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e2 : gsq t 2 = 0 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e3 : gsq t 3 = 0 := congrArg Bool.toNat s3
  have h1 : aN t = Dq (gsq t) 4 := by
    unfold aN
    rw [show t + 1 = 4 by omega]
  rw [h1, q_dq3, e0, e1, e2, e3]
  first | done | norm_num
lemma q_v3 : aN 3 = 0 := q_vg3 3 rfl q_E3
lemma q_dq4 (g : ℕ → ℕ) : Dq g 5 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 := rfl
lemma q_vg4 (t : ℕ) (ht : t = 4) (H : E4 t) : aN t = 111 := by
  unfold E4 at H
  obtain ⟨-, -, -, -, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  have s0 : state t ((0 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e0 : gsq t 0 = 1 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = true := h0_3 _ (by omega)
  have e1 : gsq t 1 = 1 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e2 : gsq t 2 = 1 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e3 : gsq t 3 = 0 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e4 : gsq t 4 = 0 := congrArg Bool.toNat s4
  have h1 : aN t = Dq (gsq t) 5 := by
    unfold aN
    rw [show t + 1 = 5 by omega]
  rw [h1, q_dq4, e0, e1, e2, e3, e4]
  first | done | norm_num
lemma q_v4 : aN 4 = 111 := q_vg4 4 rfl q_E4
lemma q_dq5 (g : ℕ → ℕ) : Dq g 6 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 := rfl
lemma q_vg5 (t : ℕ) (ht : t = 5) (H : E5 t) : aN t = 111 := by
  unfold E5 at H
  obtain ⟨-, -, -, -, -, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  have s0 : state t ((0 : ℕ) : ℤ) 0 = true := h0_5 _ (by omega)
  have e0 : gsq t 0 = 1 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e1 : gsq t 1 = 1 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = true := h0_3 _ (by omega)
  have e2 : gsq t 2 = 1 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e3 : gsq t 3 = 0 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e4 : gsq t 4 = 0 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e5 : gsq t 5 = 0 := congrArg Bool.toNat s5
  have h1 : aN t = Dq (gsq t) 6 := by
    unfold aN
    rw [show t + 1 = 6 by omega]
  rw [h1, q_dq5, e0, e1, e2, e3, e4, e5]
  first | done | norm_num
lemma q_v5 : aN 5 = 111 := q_vg5 5 rfl q_E5
lemma q_dq6 (g : ℕ → ℕ) : Dq g 7 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 + g 6 * 10 ^ 6 := rfl
lemma q_vg6 (t : ℕ) (ht : t = 6) (H : E6 t) : aN t = 10101 := by
  unfold E6 at H
  obtain ⟨-, -, -, -, -, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  have s0 : state t ((0 : ℕ) : ℤ) 0 = true := h0_6 _ (by omega)
  have e0 : gsq t 0 = 1 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e2 : gsq t 2 = 1 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e3 : gsq t 3 = 0 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e4 : gsq t 4 = 1 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e5 : gsq t 5 = 0 := congrArg Bool.toNat s5
  have s6 : state t ((6 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e6 : gsq t 6 = 0 := congrArg Bool.toNat s6
  have h1 : aN t = Dq (gsq t) 7 := by
    unfold aN
    rw [show t + 1 = 7 by omega]
  rw [h1, q_dq6, e0, e1, e2, e3, e4, e5, e6]
  first | done | norm_num
lemma q_v6 : aN 6 = 10101 := q_vg6 6 rfl q_E6
lemma q_dq7 (g : ℕ → ℕ) : Dq g 8 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 + g 6 * 10 ^ 6 + g 7 * 10 ^ 7 := rfl
lemma q_vg7 (t : ℕ) (ht : t = 7) (H : E7 t) : aN t = 0 := by
  unfold E7 at H
  obtain ⟨-, -, -, -, -, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  have s0 : state t ((0 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e0 : gsq t 0 = 0 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e2 : gsq t 2 = 0 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e3 : gsq t 3 = 0 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e4 : gsq t 4 = 0 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e5 : gsq t 5 = 0 := congrArg Bool.toNat s5
  have s6 : state t ((6 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e6 : gsq t 6 = 0 := congrArg Bool.toNat s6
  have s7 : state t ((7 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e7 : gsq t 7 = 0 := congrArg Bool.toNat s7
  have h1 : aN t = Dq (gsq t) 8 := by
    unfold aN
    rw [show t + 1 = 8 by omega]
  rw [h1, q_dq7, e0, e1, e2, e3, e4, e5, e6, e7]
  first | done | norm_num
lemma q_v7 : aN 7 = 0 := q_vg7 7 rfl q_E7
lemma q_dq8 (g : ℕ → ℕ) : Dq g 9 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 + g 6 * 10 ^ 6 + g 7 * 10 ^ 7 + g 8 * 10 ^ 8 := rfl
lemma q_vg8 (t : ℕ) (ht : t = 8) (H : E8 t) : aN t = 1111101 := by
  unfold E8 at H
  obtain ⟨-, -, -, -, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  have s0 : state t ((0 : ℕ) : ℤ) 0 = true := h0_8 _ (by omega)
  have e0 : gsq t 0 = 1 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = true := h0_6 _ (by omega)
  have e2 : gsq t 2 = 1 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = true := h0_5 _ (by omega)
  have e3 : gsq t 3 = 1 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e4 : gsq t 4 = 1 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = true := h0_3 _ (by omega)
  have e5 : gsq t 5 = 1 := congrArg Bool.toNat s5
  have s6 : state t ((6 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e6 : gsq t 6 = 1 := congrArg Bool.toNat s6
  have s7 : state t ((7 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e7 : gsq t 7 = 0 := congrArg Bool.toNat s7
  have s8 : state t ((8 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e8 : gsq t 8 = 0 := congrArg Bool.toNat s8
  have h1 : aN t = Dq (gsq t) 9 := by
    unfold aN
    rw [show t + 1 = 9 by omega]
  rw [h1, q_dq8, e0, e1, e2, e3, e4, e5, e6, e7, e8]
  first | done | norm_num
lemma q_v8 : aN 8 = 1111101 := q_vg8 8 rfl q_E8
lemma q_dq9 (g : ℕ → ℕ) : Dq g 10 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 + g 6 * 10 ^ 6 + g 7 * 10 ^ 7 + g 8 * 10 ^ 8 + g 9 * 10 ^ 9 := rfl
lemma q_vg9 (t : ℕ) (ht : t = 9) (H : E9 t) : aN t = 1111100 := by
  unfold E9 at H
  obtain ⟨-, -, -, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  have s0 : state t ((0 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e0 : gsq t 0 = 0 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_8 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = true := h0_7 _ (by omega)
  have e2 : gsq t 2 = 1 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = true := h0_6 _ (by omega)
  have e3 : gsq t 3 = 1 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = true := h0_5 _ (by omega)
  have e4 : gsq t 4 = 1 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e5 : gsq t 5 = 1 := congrArg Bool.toNat s5
  have s6 : state t ((6 : ℕ) : ℤ) 0 = true := h0_3 _ (by omega)
  have e6 : gsq t 6 = 1 := congrArg Bool.toNat s6
  have s7 : state t ((7 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e7 : gsq t 7 = 0 := congrArg Bool.toNat s7
  have s8 : state t ((8 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e8 : gsq t 8 = 0 := congrArg Bool.toNat s8
  have s9 : state t ((9 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e9 : gsq t 9 = 0 := congrArg Bool.toNat s9
  have h1 : aN t = Dq (gsq t) 10 := by
    unfold aN
    rw [show t + 1 = 10 by omega]
  rw [h1, q_dq9, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  first | done | norm_num
lemma q_v9 : aN 9 = 1111100 := q_vg9 9 rfl q_E9
lemma q_dq10 (g : ℕ → ℕ) : Dq g 11 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 + g 6 * 10 ^ 6 + g 7 * 10 ^ 7 + g 8 * 10 ^ 8 + g 9 * 10 ^ 9 + g 10 * 10 ^ 10 := rfl
lemma q_vg10 (t : ℕ) (ht : t = 10) (H : E10 t) : aN t = 101010101 := by
  unfold E10 at H
  obtain ⟨-, -, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  have s0 : state t ((0 : ℕ) : ℤ) 0 = true := h0_10 _ (by omega)
  have e0 : gsq t 0 = 1 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = true := h0_8 _ (by omega)
  have e2 : gsq t 2 = 1 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e3 : gsq t 3 = 0 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = true := h0_6 _ (by omega)
  have e4 : gsq t 4 = 1 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e5 : gsq t 5 = 0 := congrArg Bool.toNat s5
  have s6 : state t ((6 : ℕ) : ℤ) 0 = true := h0_4 _ (by omega)
  have e6 : gsq t 6 = 1 := congrArg Bool.toNat s6
  have s7 : state t ((7 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e7 : gsq t 7 = 0 := congrArg Bool.toNat s7
  have s8 : state t ((8 : ℕ) : ℤ) 0 = true := h0_2 _ (by omega)
  have e8 : gsq t 8 = 1 := congrArg Bool.toNat s8
  have s9 : state t ((9 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e9 : gsq t 9 = 0 := congrArg Bool.toNat s9
  have s10 : state t ((10 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e10 : gsq t 10 = 0 := congrArg Bool.toNat s10
  have h1 : aN t = Dq (gsq t) 11 := by
    unfold aN
    rw [show t + 1 = 11 by omega]
  rw [h1, q_dq10, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  first | done | norm_num
lemma q_v10 : aN 10 = 101010101 := q_vg10 10 rfl q_E10
lemma q_dq11 (g : ℕ → ℕ) : Dq g 12 = 0 + g 0 * 10 ^ 0 + g 1 * 10 ^ 1 + g 2 * 10 ^ 2 + g 3 * 10 ^ 3 + g 4 * 10 ^ 4 + g 5 * 10 ^ 5 + g 6 * 10 ^ 6 + g 7 * 10 ^ 7 + g 8 * 10 ^ 8 + g 9 * 10 ^ 9 + g 10 * 10 ^ 10 + g 11 * 10 ^ 11 := rfl
lemma q_vg11 (t : ℕ) (ht : t = 11) (H : E11 t) : aN t = 0 := by
  unfold E11 at H
  obtain ⟨-, h0_11, h0_10, h0_9, h0_8, h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  have s0 : state t ((0 : ℕ) : ℤ) 0 = false := h0_11 _ (by omega)
  have e0 : gsq t 0 = 0 := congrArg Bool.toNat s0
  have s1 : state t ((1 : ℕ) : ℤ) 0 = false := h0_10 _ (by omega)
  have e1 : gsq t 1 = 0 := congrArg Bool.toNat s1
  have s2 : state t ((2 : ℕ) : ℤ) 0 = false := h0_9 _ (by omega)
  have e2 : gsq t 2 = 0 := congrArg Bool.toNat s2
  have s3 : state t ((3 : ℕ) : ℤ) 0 = false := h0_8 _ (by omega)
  have e3 : gsq t 3 = 0 := congrArg Bool.toNat s3
  have s4 : state t ((4 : ℕ) : ℤ) 0 = false := h0_7 _ (by omega)
  have e4 : gsq t 4 = 0 := congrArg Bool.toNat s4
  have s5 : state t ((5 : ℕ) : ℤ) 0 = false := h0_6 _ (by omega)
  have e5 : gsq t 5 = 0 := congrArg Bool.toNat s5
  have s6 : state t ((6 : ℕ) : ℤ) 0 = false := h0_5 _ (by omega)
  have e6 : gsq t 6 = 0 := congrArg Bool.toNat s6
  have s7 : state t ((7 : ℕ) : ℤ) 0 = false := h0_4 _ (by omega)
  have e7 : gsq t 7 = 0 := congrArg Bool.toNat s7
  have s8 : state t ((8 : ℕ) : ℤ) 0 = false := h0_3 _ (by omega)
  have e8 : gsq t 8 = 0 := congrArg Bool.toNat s8
  have s9 : state t ((9 : ℕ) : ℤ) 0 = false := h0_2 _ (by omega)
  have e9 : gsq t 9 = 0 := congrArg Bool.toNat s9
  have s10 : state t ((10 : ℕ) : ℤ) 0 = false := h0_1 _ (by omega)
  have e10 : gsq t 10 = 0 := congrArg Bool.toNat s10
  have s11 : state t ((11 : ℕ) : ℤ) 0 = false := h0_0 _ (by omega)
  have e11 : gsq t 11 = 0 := congrArg Bool.toNat s11
  have h1 : aN t = Dq (gsq t) 12 := by
    unfold aN
    rw [show t + 1 = 12 by omega]
  rw [h1, q_dq11, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
  first | done | norm_num
lemma q_v11 : aN 11 = 0 := q_vg11 11 rfl q_E11
lemma q_v12 : aN 12 = 11111101101 := by
  have h : aN 12 = Dq pcE 2 + 111111011 * 10 ^ 2 := q_R4 2 (by norm_num) (by norm_num)
  have hd : Dq pcE 2 = 1 := by norm_num [Dq, pcE]
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_v13 : aN 13 = 11110101100 := by
  have h : aN 13 = Dq pcO 3 + 11110101 * 10 ^ 3 := q_R5 3 (by norm_num) (by norm_num)
  have hd : Dq pcO 3 = 100 := by norm_num [Dq, pcO]
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_v14 : aN 14 = 1010110001101 := by
  have h : aN 14 = Dq pcE 4 + 101011000 * 10 ^ 4 := q_R6 4 (by norm_num) (by norm_num)
  have hd : Dq pcE 4 = 1101 := by norm_num [Dq, pcE]
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_v15 : aN 15 = 110101100 := by
  have h : aN 15 = Dq pcO 5 + 1101 * 10 ^ 5 := q_R7 5 (by norm_num) (by norm_num)
  have hd : Dq pcO 5 = 1100 := by norm_num [Dq, pcO]
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_v16 : aN 16 = 111110110001101 := by
  have h : aN 16 = Dq pcE 6 + 111110110 * 10 ^ 6 := q_R0 6 (by norm_num) (by norm_num)
  have hd : Dq pcE 6 = 1101 := by norm_num [Dq, pcE]
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_v17 : aN 17 = 111110110001100 := by
  have h : aN 17 = Dq pcO 7 + 11111011 * 10 ^ 7 := q_R1 7 (by norm_num) (by norm_num)
  have hd : Dq pcO 7 = 1100 := by norm_num [Dq, pcO]
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_v18 : aN 18 = 10101010110001101 := by
  have h : aN 18 = Dq pcE 8 + 101010101 * 10 ^ 8 := q_R2 8 (by norm_num) (by norm_num)
  have hd : Dq pcE 8 = 10001101 := by norm_num [Dq, pcE]
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_v19 : aN 19 = 110001100 := by
  have h : aN 19 = Dq pcO 9 + 0 * 10 ^ 9 := q_R3 9 (by norm_num) (by norm_num)
  have hd : Dq pcO 9 = 110001100 := by norm_num [Dq, pcO]
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_v20 : aN 20 = 1111110110110001101 := by
  have h : aN 20 = Dq pcE 10 + 111111011 * 10 ^ 10 := q_R4 10 (by norm_num) (by norm_num)
  have hd : Dq pcE 10 = 110001101 := by norm_num [Dq, pcE]
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_v21 : aN 21 = 1111010110110001100 := by
  have h : aN 21 = Dq pcO 11 + 11110101 * 10 ^ 11 := q_R5 11 (by norm_num) (by norm_num)
  have hd : Dq pcO 11 = 10110001100 := by norm_num [Dq, pcO]
  rw [hd] at h
  exact h.trans (by norm_num)
lemma q_z0 : a 0 = 1 := by
  rw [q_a_eq, q_v0]
  norm_num
lemma q_z1 : a 1 = 0 := by
  rw [q_a_eq, q_v1]
  norm_num
lemma q_z2 : a 2 = 1 := by
  rw [q_a_eq, q_v2]
  norm_num
lemma q_z3 : a 3 = 0 := by
  rw [q_a_eq, q_v3]
  norm_num
lemma q_z4 : a 4 = 111 := by
  rw [q_a_eq, q_v4]
  norm_num
lemma q_z5 : a 5 = 111 := by
  rw [q_a_eq, q_v5]
  norm_num
lemma q_z6 : a 6 = 10101 := by
  rw [q_a_eq, q_v6]
  norm_num
lemma q_z7 : a 7 = 0 := by
  rw [q_a_eq, q_v7]
  norm_num
lemma q_z8 : a 8 = 1111101 := by
  rw [q_a_eq, q_v8]
  norm_num
lemma q_z9 : a 9 = 1111100 := by
  rw [q_a_eq, q_v9]
  norm_num
lemma q_z10 : a 10 = 101010101 := by
  rw [q_a_eq, q_v10]
  norm_num
lemma q_z11 : a 11 = 0 := by
  rw [q_a_eq, q_v11]
  norm_num
lemma q_z12 : a 12 = 11111101101 := by
  rw [q_a_eq, q_v12]
  norm_num
lemma q_z13 : a 13 = 11110101100 := by
  rw [q_a_eq, q_v13]
  norm_num
lemma q_z14 : a 14 = 1010110001101 := by
  rw [q_a_eq, q_v14]
  norm_num
lemma q_z15 : a 15 = 110101100 := by
  rw [q_a_eq, q_v15]
  norm_num
lemma q_z16 : a 16 = 111110110001101 := by
  rw [q_a_eq, q_v16]
  norm_num
lemma q_z17 : a 17 = 111110110001100 := by
  rw [q_a_eq, q_v17]
  norm_num
lemma q_z18 : a 18 = 10101010110001101 := by
  rw [q_a_eq, q_v18]
  norm_num
lemma q_z19 : a 19 = 110001100 := by
  rw [q_a_eq, q_v19]
  norm_num
lemma q_z20 : a 20 = 1111110110110001101 := by
  rw [q_a_eq, q_v20]
  norm_num
lemma q_z21 : a 21 = 1111010110110001100 := by
  rw [q_a_eq, q_v21]
  norm_num

/-- The recurrence, from index 22 on. -/
lemma q_recg (k : ℕ) : a (k + 22) = a (k + 20) + 100000000 * a (k + 14) - 100000000 * a (k + 12) := by
  rw [q_a_eq, q_a_eq, q_a_eq, q_a_eq]
  obtain ⟨c, h⟩ : ∃ c, (k + 2 + 10) % 8 = c := ⟨_, rfl⟩
  have hc : c < 8 := by omega
  interval_cases c
  · have h1 : aN (k + 14) + 111110110 * 10 ^ (k + 2) = aN (k + 12) + 10101010110 * 10 ^ (k + 2) :=
      q_T0 (k + 2) (by omega) h
    have h2 : aN (k + 22) + 111110110 * 10 ^ (k + 2 + 8) = aN (k + 20) + 10101010110 * 10 ^ (k + 2 + 8) :=
      q_T0 (k + 2 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 2 + 8) = 100000000 * 10 ^ (k + 2) by ring] at h2
    generalize (10 : ℕ) ^ (k + 2) = Pw at h1 h2
    omega
  · have h1 : aN (k + 14) + 11111011 * 10 ^ (k + 2) = aN (k + 12) + 11 * 10 ^ (k + 2) :=
      q_T1 (k + 2) (by omega) h
    have h2 : aN (k + 22) + 11111011 * 10 ^ (k + 2 + 8) = aN (k + 20) + 11 * 10 ^ (k + 2 + 8) :=
      q_T1 (k + 2 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 2 + 8) = 100000000 * 10 ^ (k + 2) by ring] at h2
    generalize (10 : ℕ) ^ (k + 2) = Pw at h1 h2
    omega
  · have h1 : aN (k + 14) + 101010101 * 10 ^ (k + 2) = aN (k + 12) + 11111101101 * 10 ^ (k + 2) :=
      q_T2 (k + 2) (by omega) h
    have h2 : aN (k + 22) + 101010101 * 10 ^ (k + 2 + 8) = aN (k + 20) + 11111101101 * 10 ^ (k + 2 + 8) :=
      q_T2 (k + 2 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 2 + 8) = 100000000 * 10 ^ (k + 2) by ring] at h2
    generalize (10 : ℕ) ^ (k + 2) = Pw at h1 h2
    omega
  · have h1 : aN (k + 14) + 0 * 10 ^ (k + 2) = aN (k + 12) + 1111010110 * 10 ^ (k + 2) :=
      q_T3 (k + 2) (by omega) h
    have h2 : aN (k + 22) + 0 * 10 ^ (k + 2 + 8) = aN (k + 20) + 1111010110 * 10 ^ (k + 2 + 8) :=
      q_T3 (k + 2 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 2 + 8) = 100000000 * 10 ^ (k + 2) by ring] at h2
    generalize (10 : ℕ) ^ (k + 2) = Pw at h1 h2
    omega
  · have h1 : aN (k + 14) + 111111011 * 10 ^ (k + 2) = aN (k + 12) + 10101100011 * 10 ^ (k + 2) :=
      q_T4 (k + 2) (by omega) h
    have h2 : aN (k + 22) + 111111011 * 10 ^ (k + 2 + 8) = aN (k + 20) + 10101100011 * 10 ^ (k + 2 + 8) :=
      q_T4 (k + 2 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 2 + 8) = 100000000 * 10 ^ (k + 2) by ring] at h2
    generalize (10 : ℕ) ^ (k + 2) = Pw at h1 h2
    omega
  · have h1 : aN (k + 14) + 11110101 * 10 ^ (k + 2) = aN (k + 12) + 110101 * 10 ^ (k + 2) :=
      q_T5 (k + 2) (by omega) h
    have h2 : aN (k + 22) + 11110101 * 10 ^ (k + 2 + 8) = aN (k + 20) + 110101 * 10 ^ (k + 2 + 8) :=
      q_T5 (k + 2 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 2 + 8) = 100000000 * 10 ^ (k + 2) by ring] at h2
    generalize (10 : ℕ) ^ (k + 2) = Pw at h1 h2
    omega
  · have h1 : aN (k + 14) + 101011000 * 10 ^ (k + 2) = aN (k + 12) + 11111011000 * 10 ^ (k + 2) :=
      q_T6 (k + 2) (by omega) h
    have h2 : aN (k + 22) + 101011000 * 10 ^ (k + 2 + 8) = aN (k + 20) + 11111011000 * 10 ^ (k + 2 + 8) :=
      q_T6 (k + 2 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 2 + 8) = 100000000 * 10 ^ (k + 2) by ring] at h2
    generalize (10 : ℕ) ^ (k + 2) = Pw at h1 h2
    omega
  · have h1 : aN (k + 14) + 1101 * 10 ^ (k + 2) = aN (k + 12) + 1111101100 * 10 ^ (k + 2) :=
      q_T7 (k + 2) (by omega) h
    have h2 : aN (k + 22) + 1101 * 10 ^ (k + 2 + 8) = aN (k + 20) + 1111101100 * 10 ^ (k + 2 + 8) :=
      q_T7 (k + 2 + 8) (by omega) (by omega)
    rw [show (10 : ℕ) ^ (k + 2 + 8) = 100000000 * 10 ^ (k + 2) by ring] at h2
    generalize (10 : ℕ) ^ (k + 2) = Pw at h1 h2
    omega

/-- The recurrence, from index 18 on. -/
lemma q_rec (m : ℕ) : a (m + 18) = a (m + 16) + 100000000 * a (m + 10) - 100000000 * a (m + 8) := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | rfl | rfl | h
  · show a 18 = a 16 + 100000000 * a 10 - 100000000 * a 8
    rw [q_z18, q_z16, q_z10, q_z8]
    norm_num
  · show a 19 = a 17 + 100000000 * a 11 - 100000000 * a 9
    rw [q_z19, q_z17, q_z11, q_z9]
    norm_num
  · show a 20 = a 18 + 100000000 * a 12 - 100000000 * a 10
    rw [q_z20, q_z18, q_z12, q_z10]
    norm_num
  · show a 21 = a 19 + 100000000 * a 13 - 100000000 * a 11
    rw [q_z21, q_z19, q_z13, q_z11]
    norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
    exact q_recg k

lemma q_el (S : PowerSeries ℤ) : S * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2) * (1 + 10000 * X ^ 4) : PowerSeries ℤ) =
    C (1 : ℤ) * (S * X ^ 0) + C (-1 : ℤ) * (S * X ^ 2) + C (-100000000 : ℤ) * (S * X ^ 8) + C (100000000 : ℤ) * (S * X ^ 10) := by
  simp only [map_neg, map_one, map_ofNat]
  ring

lemma q_er : (1 + 110 * X ^ 4 + 111 * X ^ 5 + 9990 * X ^ 6 - 111 * X ^ 7 - 98899000 * X ^ 8 + 1111100 * X ^ 9 + 99899000 * X ^ 10 - 1111100 * X ^ 11 + 10091000 * X ^ 12 + 10101100 * X ^ 13 - 1100000 * X ^ 14 + 100000000 * X ^ 15 - 100000 * X ^ 17 : PowerSeries ℤ) =
    C (1 : ℤ) * X ^ 0 + C (110 : ℤ) * X ^ 4 + C (111 : ℤ) * X ^ 5 + C (9990 : ℤ) * X ^ 6 + C (-111 : ℤ) * X ^ 7 + C (-98899000 : ℤ) * X ^ 8 + C (1111100 : ℤ) * X ^ 9 + C (99899000 : ℤ) * X ^ 10 + C (-1111100 : ℤ) * X ^ 11 + C (10091000 : ℤ) * X ^ 12 + C (10101100 : ℤ) * X ^ 13 + C (-1100000 : ℤ) * X ^ 14 + C (100000000 : ℤ) * X ^ 15 + C (-100000 : ℤ) * X ^ 17 := by
  simp only [map_neg, map_one, map_ofNat]
  ring

lemma q_gf_lo0 (g : ℕ → ℤ) (a0 : g 0 = 1) (a1 : g 1 = 0) (a2 : g 2 = 1) (a3 : g 3 = 0) (a4 : g 4 = 111)
    (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 5) :
    coeff n (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 2) + C (-100000000 : ℤ) * (PowerSeries.mk g * X ^ 8) + C (100000000 : ℤ) * (PowerSeries.mk g * X ^ 10)) =
    coeff n (C (1 : ℤ) * X ^ 0 + C (110 : ℤ) * X ^ 4 + C (111 : ℤ) * X ^ 5 + C (9990 : ℤ) * X ^ 6 + C (-111 : ℤ) * X ^ 7 + C (-98899000 : ℤ) * X ^ 8 + C (1111100 : ℤ) * X ^ 9 + C (99899000 : ℤ) * X ^ 10 + C (-1111100 : ℤ) * X ^ 11 + C (10091000 : ℤ) * X ^ 12 + C (10101100 : ℤ) * X ^ 13 + C (-1100000 : ℤ) * X ^ 14 + C (100000000 : ℤ) * X ^ 15 + C (-100000 : ℤ) * X ^ 17 : PowerSeries ℤ) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  interval_cases n <;> norm_num [a0, a1, a2, a3, a4]

lemma q_gf_lo1 (g : ℕ → ℤ) (a0 : g 0 = 1) (a3 : g 3 = 0) (a4 : g 4 = 111) (a5 : g 5 = 111) (a6 : g 6 = 10101) (a7 : g 7 = 0) (a8 : g 8 = 1111101)
    (n : ℕ) (h1 : 5 ≤ n) (h2 : n < 9) :
    coeff n (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 2) + C (-100000000 : ℤ) * (PowerSeries.mk g * X ^ 8) + C (100000000 : ℤ) * (PowerSeries.mk g * X ^ 10)) =
    coeff n (C (1 : ℤ) * X ^ 0 + C (110 : ℤ) * X ^ 4 + C (111 : ℤ) * X ^ 5 + C (9990 : ℤ) * X ^ 6 + C (-111 : ℤ) * X ^ 7 + C (-98899000 : ℤ) * X ^ 8 + C (1111100 : ℤ) * X ^ 9 + C (99899000 : ℤ) * X ^ 10 + C (-1111100 : ℤ) * X ^ 11 + C (10091000 : ℤ) * X ^ 12 + C (10101100 : ℤ) * X ^ 13 + C (-1100000 : ℤ) * X ^ 14 + C (100000000 : ℤ) * X ^ 15 + C (-100000 : ℤ) * X ^ 17 : PowerSeries ℤ) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  interval_cases n <;> norm_num [a0, a3, a4, a5, a6, a7, a8]

lemma q_gf_lo2 (g : ℕ → ℤ) (a0 : g 0 = 1) (a1 : g 1 = 0) (a2 : g 2 = 1) (a3 : g 3 = 0) (a7 : g 7 = 0) (a8 : g 8 = 1111101) (a9 : g 9 = 1111100) (a10 : g 10 = 101010101) (a11 : g 11 = 0)
    (n : ℕ) (h1 : 9 ≤ n) (h2 : n < 12) :
    coeff n (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 2) + C (-100000000 : ℤ) * (PowerSeries.mk g * X ^ 8) + C (100000000 : ℤ) * (PowerSeries.mk g * X ^ 10)) =
    coeff n (C (1 : ℤ) * X ^ 0 + C (110 : ℤ) * X ^ 4 + C (111 : ℤ) * X ^ 5 + C (9990 : ℤ) * X ^ 6 + C (-111 : ℤ) * X ^ 7 + C (-98899000 : ℤ) * X ^ 8 + C (1111100 : ℤ) * X ^ 9 + C (99899000 : ℤ) * X ^ 10 + C (-1111100 : ℤ) * X ^ 11 + C (10091000 : ℤ) * X ^ 12 + C (10101100 : ℤ) * X ^ 13 + C (-1100000 : ℤ) * X ^ 14 + C (100000000 : ℤ) * X ^ 15 + C (-100000 : ℤ) * X ^ 17 : PowerSeries ℤ) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  interval_cases n <;> norm_num [a0, a1, a2, a3, a7, a8, a9, a10, a11]

lemma q_gf_lo3 (g : ℕ → ℤ) (a2 : g 2 = 1) (a3 : g 3 = 0) (a4 : g 4 = 111) (a5 : g 5 = 111) (a6 : g 6 = 10101) (a10 : g 10 = 101010101) (a11 : g 11 = 0) (a12 : g 12 = 11111101101) (a13 : g 13 = 11110101100) (a14 : g 14 = 1010110001101)
    (n : ℕ) (h1 : 12 ≤ n) (h2 : n < 15) :
    coeff n (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 2) + C (-100000000 : ℤ) * (PowerSeries.mk g * X ^ 8) + C (100000000 : ℤ) * (PowerSeries.mk g * X ^ 10)) =
    coeff n (C (1 : ℤ) * X ^ 0 + C (110 : ℤ) * X ^ 4 + C (111 : ℤ) * X ^ 5 + C (9990 : ℤ) * X ^ 6 + C (-111 : ℤ) * X ^ 7 + C (-98899000 : ℤ) * X ^ 8 + C (1111100 : ℤ) * X ^ 9 + C (99899000 : ℤ) * X ^ 10 + C (-1111100 : ℤ) * X ^ 11 + C (10091000 : ℤ) * X ^ 12 + C (10101100 : ℤ) * X ^ 13 + C (-1100000 : ℤ) * X ^ 14 + C (100000000 : ℤ) * X ^ 15 + C (-100000 : ℤ) * X ^ 17 : PowerSeries ℤ) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  interval_cases n <;> norm_num [a2, a3, a4, a5, a6, a10, a11, a12, a13, a14]

lemma q_gf_lo4 (g : ℕ → ℤ) (a5 : g 5 = 111) (a6 : g 6 = 10101) (a7 : g 7 = 0) (a8 : g 8 = 1111101) (a9 : g 9 = 1111100) (a13 : g 13 = 11110101100) (a14 : g 14 = 1010110001101) (a15 : g 15 = 110101100) (a16 : g 16 = 111110110001101) (a17 : g 17 = 111110110001100)
    (n : ℕ) (h1 : 15 ≤ n) (h2 : n < 18) :
    coeff n (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 2) + C (-100000000 : ℤ) * (PowerSeries.mk g * X ^ 8) + C (100000000 : ℤ) * (PowerSeries.mk g * X ^ 10)) =
    coeff n (C (1 : ℤ) * X ^ 0 + C (110 : ℤ) * X ^ 4 + C (111 : ℤ) * X ^ 5 + C (9990 : ℤ) * X ^ 6 + C (-111 : ℤ) * X ^ 7 + C (-98899000 : ℤ) * X ^ 8 + C (1111100 : ℤ) * X ^ 9 + C (99899000 : ℤ) * X ^ 10 + C (-1111100 : ℤ) * X ^ 11 + C (10091000 : ℤ) * X ^ 12 + C (10101100 : ℤ) * X ^ 13 + C (-1100000 : ℤ) * X ^ 14 + C (100000000 : ℤ) * X ^ 15 + C (-100000 : ℤ) * X ^ 17 : PowerSeries ℤ) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  interval_cases n <;> norm_num [a5, a6, a7, a8, a9, a13, a14, a15, a16, a17]

lemma q_gf_hiL (g : ℕ → ℤ)
    (hrec : ∀ m : ℕ, g (m + 18) = g (m + 16) + 100000000 * g (m + 10) - 100000000 * g (m + 8)) (m : ℕ) :
    coeff (m + 18) (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 2) + C (-100000000 : ℤ) * (PowerSeries.mk g * X ^ 8) + C (100000000 : ℤ) * (PowerSeries.mk g * X ^ 10)) = 0 := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  have e2 : m + 18 - 2 = m + 16 := by omega
  have e8 : m + 18 - 8 = m + 10 := by omega
  have e10 : m + 18 - 10 = m + 8 := by omega
  simp only [e2, e8, e10]
  have hr := hrec m
  norm_num
  linarith

lemma q_gf_hiR (m : ℕ) :
    coeff (m + 18) (C (1 : ℤ) * X ^ 0 + C (110 : ℤ) * X ^ 4 + C (111 : ℤ) * X ^ 5 + C (9990 : ℤ) * X ^ 6 + C (-111 : ℤ) * X ^ 7 + C (-98899000 : ℤ) * X ^ 8 + C (1111100 : ℤ) * X ^ 9 + C (99899000 : ℤ) * X ^ 10 + C (-1111100 : ℤ) * X ^ 11 + C (10091000 : ℤ) * X ^ 12 + C (10101100 : ℤ) * X ^ 13 + C (-1100000 : ℤ) * X ^ 14 + C (100000000 : ℤ) * X ^ 15 + C (-100000 : ℤ) * X ^ 17 : PowerSeries ℤ) = 0 := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C]
  have e4 : m + 18 - 4 = m + 14 := by omega
  have e5 : m + 18 - 5 = m + 13 := by omega
  have e6 : m + 18 - 6 = m + 12 := by omega
  have e7 : m + 18 - 7 = m + 11 := by omega
  have e8 : m + 18 - 8 = m + 10 := by omega
  have e9 : m + 18 - 9 = m + 9 := by omega
  have e10 : m + 18 - 10 = m + 8 := by omega
  have e11 : m + 18 - 11 = m + 7 := by omega
  have e12 : m + 18 - 12 = m + 6 := by omega
  have e13 : m + 18 - 13 = m + 5 := by omega
  have e14 : m + 18 - 14 = m + 4 := by omega
  have e15 : m + 18 - 15 = m + 3 := by omega
  have e17 : m + 18 - 17 = m + 1 := by omega
  simp only [e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e17]
  norm_num [coeff_C]

lemma q_gf_hi (g : ℕ → ℤ)
    (hrec : ∀ m : ℕ, g (m + 18) = g (m + 16) + 100000000 * g (m + 10) - 100000000 * g (m + 8)) (m : ℕ) :
    coeff (m + 18) (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 2) + C (-100000000 : ℤ) * (PowerSeries.mk g * X ^ 8) + C (100000000 : ℤ) * (PowerSeries.mk g * X ^ 10)) =
    coeff (m + 18) (C (1 : ℤ) * X ^ 0 + C (110 : ℤ) * X ^ 4 + C (111 : ℤ) * X ^ 5 + C (9990 : ℤ) * X ^ 6 + C (-111 : ℤ) * X ^ 7 + C (-98899000 : ℤ) * X ^ 8 + C (1111100 : ℤ) * X ^ 9 + C (99899000 : ℤ) * X ^ 10 + C (-1111100 : ℤ) * X ^ 11 + C (10091000 : ℤ) * X ^ 12 + C (10101100 : ℤ) * X ^ 13 + C (-1100000 : ℤ) * X ^ 14 + C (100000000 : ℤ) * X ^ 15 + C (-100000 : ℤ) * X ^ 17 : PowerSeries ℤ) := by
  rw [q_gf_hiL g hrec m, q_gf_hiR m]

/-- The generating function of any integer sequence with these first values and this recurrence. -/
lemma q_gf (g : ℕ → ℤ) (a0 : g 0 = 1) (a1 : g 1 = 0) (a2 : g 2 = 1) (a3 : g 3 = 0) (a4 : g 4 = 111) (a5 : g 5 = 111) (a6 : g 6 = 10101) (a7 : g 7 = 0) (a8 : g 8 = 1111101) (a9 : g 9 = 1111100) (a10 : g 10 = 101010101) (a11 : g 11 = 0) (a12 : g 12 = 11111101101) (a13 : g 13 = 11110101100) (a14 : g 14 = 1010110001101) (a15 : g 15 = 110101100) (a16 : g 16 = 111110110001101) (a17 : g 17 = 111110110001100)
    (hrec : ∀ m : ℕ, g (m + 18) = g (m + 16) + 100000000 * g (m + 10) - 100000000 * g (m + 8)) :
    PowerSeries.mk g * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2) * (1 + 10000 * X ^ 4)) =
      (1 + 110 * X ^ 4 + 111 * X ^ 5 + 9990 * X ^ 6 - 111 * X ^ 7 - 98899000 * X ^ 8 + 1111100 * X ^ 9 + 99899000 * X ^ 10 - 1111100 * X ^ 11 + 10091000 * X ^ 12 + 10101100 * X ^ 13 - 1100000 * X ^ 14 + 100000000 * X ^ 15 - 100000 * X ^ 17 : PowerSeries ℤ) := by
  rw [q_el, q_er]
  ext n
  rcases (by omega : n < 5 ∨ (5 ≤ n ∧ n < 9) ∨ (9 ≤ n ∧ n < 12) ∨ (12 ≤ n ∧ n < 15) ∨ (15 ≤ n ∧ n < 18) ∨ 18 ≤ n) with h | h | h | h | h | h
  · exact q_gf_lo0 g a0 a1 a2 a3 a4 n (by omega) (by omega)
  · exact q_gf_lo1 g a0 a3 a4 a5 a6 a7 a8 n (by omega) (by omega)
  · exact q_gf_lo2 g a0 a1 a2 a3 a7 a8 a9 a10 a11 n (by omega) (by omega)
  · exact q_gf_lo3 g a2 a3 a4 a5 a6 a10 a11 a12 a13 a14 n (by omega) (by omega)
  · exact q_gf_lo4 g a5 a6 a7 a8 a9 a13 a14 a15 a16 a17 n (by omega) (by omega)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 18 := ⟨n - 18, by omega⟩
    exact q_gf_hi g hrec m

end A282826Corrected

open OMA.S_oeis_a282826 A282826Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a282826.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 18 := ⟨n - 18, by omega⟩
    have e2 : m + 18 - 2 = m + 16 := by omega
    have e8 : m + 18 - 8 = m + 10 := by omega
    have e10 : m + 18 - 10 = m + 8 := by omega
    rw [e2, e8, e10]
    exact q_rec m
  · exact q_gf a q_z0 q_z1 q_z2 q_z3 q_z4 q_z5 q_z6 q_z7 q_z8 q_z9 q_z10 q_z11 q_z12 q_z13 q_z14 q_z15 q_z16 q_z17 q_rec

