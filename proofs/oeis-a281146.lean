import OMAStatements.S_oeis_a281146

import Mathlib

/-!
# OEIS A281146 (2D Rule 515, x-axis from the origin, base 10): recurrence for n > 4

The whole plane is described for every stage t >= 2: with `d = t - |x| - |y|`, a cell is ON iff
`d < 0` or (`d >= 2` and `x + y` is even). The step lemma is a local case analysis over the sign
regions of `(x, y)`, the classes of `d` and the parity of `x + y`. On the axis this gives the digits,
the closed forms, the generating function and the recurrence for `n > 4`.
-/

namespace A281146Corrected
open OMA.S_oeis_a281146 PowerSeries

/-- Stage 1: every cell is ON except the four neighbours of the origin. -/
def P515one (x y : ℤ) : Prop := x.natAbs + y.natAbs ≠ 1

instance (x y : ℤ) : Decidable (P515one x y) := by unfold P515one; infer_instance

/-- Stage `t ≥ 2`, with `d = t - |x| - |y|`: ON outside the diamond (`d < 0`), OFF on its two outer layers
(`d = 0, 1`), and a static checkerboard (ON iff `x + y` is even) inside (`d ≥ 2`). -/
def P515 (t : ℕ) (x y : ℤ) : Prop :=
  t < x.natAbs + y.natAbs ∨ (x.natAbs + y.natAbs + 2 ≤ t ∧ (x + y) % 2 = 0)

instance (t : ℕ) (x y : ℤ) : Decidable (P515 t x y) := by unfold P515; infer_instance

lemma p515_zero (x y : ℤ) : state 0 x y = decide (x = 0 ∧ y = 0) := rfl

lemma p515_s01_nn (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (x = 0 ∧ y = 0)) (x y : ℤ)
    (hx : x ≤ -1) (hy : y ≤ -1) :
    state (t + 1) x y = decide (P515one x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : ((x.natAbs + y.natAbs) = 0) ∨ ((x.natAbs + y.natAbs) = 1) ∨ (2 ≤ (x.natAbs + y.natAbs)) := by omega
  rcases hc with hd | hd | hd
  · exfalso; omega
  · exfalso; omega
  · rw [decide_eq_false (show ¬ (x = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x - 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x + 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y - 1) = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y + 1) = 0) by omega),
      decide_eq_true (show P515one x y by unfold P515one; omega)]
    decide

lemma p515_s01_nz (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (x = 0 ∧ y = 0)) (x y : ℤ)
    (hx : x ≤ -1) (hy : y = 0) :
    state (t + 1) x y = decide (P515one x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : ((x.natAbs + y.natAbs) = 0) ∨ ((x.natAbs + y.natAbs) = 1) ∨ (2 ≤ (x.natAbs + y.natAbs)) := by omega
  rcases hc with hd | hd | hd
  · exfalso; omega
  · rw [decide_eq_false (show ¬ (x = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x - 1) = 0 ∧ y = 0) by omega),
      decide_eq_true (show (x + 1) = 0 ∧ y = 0 by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y - 1) = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y + 1) = 0) by omega),
      decide_eq_false (show ¬ (P515one x y) by unfold P515one; omega)]
    decide
  · rw [decide_eq_false (show ¬ (x = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x - 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x + 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y - 1) = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y + 1) = 0) by omega),
      decide_eq_true (show P515one x y by unfold P515one; omega)]
    decide

lemma p515_s01_np (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (x = 0 ∧ y = 0)) (x y : ℤ)
    (hx : x ≤ -1) (hy : 1 ≤ y) :
    state (t + 1) x y = decide (P515one x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : ((x.natAbs + y.natAbs) = 0) ∨ ((x.natAbs + y.natAbs) = 1) ∨ (2 ≤ (x.natAbs + y.natAbs)) := by omega
  rcases hc with hd | hd | hd
  · exfalso; omega
  · exfalso; omega
  · rw [decide_eq_false (show ¬ (x = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x - 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x + 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y - 1) = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y + 1) = 0) by omega),
      decide_eq_true (show P515one x y by unfold P515one; omega)]
    decide

lemma p515_s01_zn (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (x = 0 ∧ y = 0)) (x y : ℤ)
    (hx : x = 0) (hy : y ≤ -1) :
    state (t + 1) x y = decide (P515one x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : ((x.natAbs + y.natAbs) = 0) ∨ ((x.natAbs + y.natAbs) = 1) ∨ (2 ≤ (x.natAbs + y.natAbs)) := by omega
  rcases hc with hd | hd | hd
  · exfalso; omega
  · rw [decide_eq_false (show ¬ (x = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x - 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x + 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y - 1) = 0) by omega),
      decide_eq_true (show x = 0 ∧ (y + 1) = 0 by omega),
      decide_eq_false (show ¬ (P515one x y) by unfold P515one; omega)]
    decide
  · rw [decide_eq_false (show ¬ (x = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x - 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x + 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y - 1) = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y + 1) = 0) by omega),
      decide_eq_true (show P515one x y by unfold P515one; omega)]
    decide

lemma p515_s01_zz (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (x = 0 ∧ y = 0)) (x y : ℤ)
    (hx : x = 0) (hy : y = 0) :
    state (t + 1) x y = decide (P515one x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : ((x.natAbs + y.natAbs) = 0) ∨ ((x.natAbs + y.natAbs) = 1) ∨ (2 ≤ (x.natAbs + y.natAbs)) := by omega
  rcases hc with hd | hd | hd
  · rw [decide_eq_true (show x = 0 ∧ y = 0 by omega),
      decide_eq_false (show ¬ ((x - 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x + 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y - 1) = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y + 1) = 0) by omega),
      decide_eq_true (show P515one x y by unfold P515one; omega)]
    decide
  · exfalso; omega
  · exfalso; omega

lemma p515_s01_zp (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (x = 0 ∧ y = 0)) (x y : ℤ)
    (hx : x = 0) (hy : 1 ≤ y) :
    state (t + 1) x y = decide (P515one x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : ((x.natAbs + y.natAbs) = 0) ∨ ((x.natAbs + y.natAbs) = 1) ∨ (2 ≤ (x.natAbs + y.natAbs)) := by omega
  rcases hc with hd | hd | hd
  · exfalso; omega
  · rw [decide_eq_false (show ¬ (x = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x - 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x + 1) = 0 ∧ y = 0) by omega),
      decide_eq_true (show x = 0 ∧ (y - 1) = 0 by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y + 1) = 0) by omega),
      decide_eq_false (show ¬ (P515one x y) by unfold P515one; omega)]
    decide
  · rw [decide_eq_false (show ¬ (x = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x - 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x + 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y - 1) = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y + 1) = 0) by omega),
      decide_eq_true (show P515one x y by unfold P515one; omega)]
    decide

lemma p515_s01_pn (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (x = 0 ∧ y = 0)) (x y : ℤ)
    (hx : 1 ≤ x) (hy : y ≤ -1) :
    state (t + 1) x y = decide (P515one x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : ((x.natAbs + y.natAbs) = 0) ∨ ((x.natAbs + y.natAbs) = 1) ∨ (2 ≤ (x.natAbs + y.natAbs)) := by omega
  rcases hc with hd | hd | hd
  · exfalso; omega
  · exfalso; omega
  · rw [decide_eq_false (show ¬ (x = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x - 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x + 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y - 1) = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y + 1) = 0) by omega),
      decide_eq_true (show P515one x y by unfold P515one; omega)]
    decide

lemma p515_s01_pz (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (x = 0 ∧ y = 0)) (x y : ℤ)
    (hx : 1 ≤ x) (hy : y = 0) :
    state (t + 1) x y = decide (P515one x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : ((x.natAbs + y.natAbs) = 0) ∨ ((x.natAbs + y.natAbs) = 1) ∨ (2 ≤ (x.natAbs + y.natAbs)) := by omega
  rcases hc with hd | hd | hd
  · exfalso; omega
  · rw [decide_eq_false (show ¬ (x = 0 ∧ y = 0) by omega),
      decide_eq_true (show (x - 1) = 0 ∧ y = 0 by omega),
      decide_eq_false (show ¬ ((x + 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y - 1) = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y + 1) = 0) by omega),
      decide_eq_false (show ¬ (P515one x y) by unfold P515one; omega)]
    decide
  · rw [decide_eq_false (show ¬ (x = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x - 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x + 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y - 1) = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y + 1) = 0) by omega),
      decide_eq_true (show P515one x y by unfold P515one; omega)]
    decide

lemma p515_s01_pp (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (x = 0 ∧ y = 0)) (x y : ℤ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    state (t + 1) x y = decide (P515one x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : ((x.natAbs + y.natAbs) = 0) ∨ ((x.natAbs + y.natAbs) = 1) ∨ (2 ≤ (x.natAbs + y.natAbs)) := by omega
  rcases hc with hd | hd | hd
  · exfalso; omega
  · exfalso; omega
  · rw [decide_eq_false (show ¬ (x = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x - 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ ((x + 1) = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y - 1) = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ (y + 1) = 0) by omega),
      decide_eq_true (show P515one x y by unfold P515one; omega)]
    decide

lemma p515_s01 (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (x = 0 ∧ y = 0)) (x y : ℤ) :
    state (t + 1) x y = decide (P515one x y) := by
  rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy
  · exact p515_s01_nn t h x y (by omega) (by omega)
  · exact p515_s01_nz t h x y (by omega) (by omega)
  · exact p515_s01_np t h x y (by omega) (by omega)
  · exact p515_s01_zn t h x y (by omega) (by omega)
  · exact p515_s01_zz t h x y (by omega) (by omega)
  · exact p515_s01_zp t h x y (by omega) (by omega)
  · exact p515_s01_pn t h x y (by omega) (by omega)
  · exact p515_s01_pz t h x y (by omega) (by omega)
  · exact p515_s01_pp t h x y (by omega) (by omega)
lemma p515_s12_nn (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P515one x y)) (x y : ℤ)
    (hx : x ≤ -1) (hy : y ≤ -1) :
    state (t + 1) x y = decide (P515 2 x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : ((x.natAbs + y.natAbs) = 0) ∨ ((x.natAbs + y.natAbs) = 1) ∨ ((x.natAbs + y.natAbs) = 2) ∨ ((x.natAbs + y.natAbs) = 3) ∨ (4 ≤ (x.natAbs + y.natAbs)) := by omega
  rcases hc with hd | hd | hd | hd | hd
  · exfalso; omega
  · exfalso; omega
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_false (show ¬ (P515one (x + 1) y) by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_false (show ¬ (P515one x (y + 1)) by unfold P515one; omega),
      decide_eq_false (show ¬ (P515 2 x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_true (show P515 2 x y by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_true (show P515 2 x y by unfold P515; omega)]
    decide

lemma p515_s12_nz (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P515one x y)) (x y : ℤ)
    (hx : x ≤ -1) (hy : y = 0) :
    state (t + 1) x y = decide (P515 2 x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : ((x.natAbs + y.natAbs) = 0) ∨ ((x.natAbs + y.natAbs) = 1) ∨ ((x.natAbs + y.natAbs) = 2) ∨ ((x.natAbs + y.natAbs) = 3) ∨ (4 ≤ (x.natAbs + y.natAbs)) := by omega
  rcases hc with hd | hd | hd | hd | hd
  · exfalso; omega
  · rw [decide_eq_false (show ¬ (P515one x y) by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_false (show ¬ (P515 2 x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_false (show ¬ (P515one (x + 1) y) by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_false (show ¬ (P515 2 x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_true (show P515 2 x y by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_true (show P515 2 x y by unfold P515; omega)]
    decide

lemma p515_s12_np (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P515one x y)) (x y : ℤ)
    (hx : x ≤ -1) (hy : 1 ≤ y) :
    state (t + 1) x y = decide (P515 2 x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : ((x.natAbs + y.natAbs) = 0) ∨ ((x.natAbs + y.natAbs) = 1) ∨ ((x.natAbs + y.natAbs) = 2) ∨ ((x.natAbs + y.natAbs) = 3) ∨ (4 ≤ (x.natAbs + y.natAbs)) := by omega
  rcases hc with hd | hd | hd | hd | hd
  · exfalso; omega
  · exfalso; omega
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_false (show ¬ (P515one (x + 1) y) by unfold P515one; omega),
      decide_eq_false (show ¬ (P515one x (y - 1)) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_false (show ¬ (P515 2 x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_true (show P515 2 x y by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_true (show P515 2 x y by unfold P515; omega)]
    decide

lemma p515_s12_zn (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P515one x y)) (x y : ℤ)
    (hx : x = 0) (hy : y ≤ -1) :
    state (t + 1) x y = decide (P515 2 x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : ((x.natAbs + y.natAbs) = 0) ∨ ((x.natAbs + y.natAbs) = 1) ∨ ((x.natAbs + y.natAbs) = 2) ∨ ((x.natAbs + y.natAbs) = 3) ∨ (4 ≤ (x.natAbs + y.natAbs)) := by omega
  rcases hc with hd | hd | hd | hd | hd
  · exfalso; omega
  · rw [decide_eq_false (show ¬ (P515one x y) by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_false (show ¬ (P515 2 x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_false (show ¬ (P515one x (y + 1)) by unfold P515one; omega),
      decide_eq_false (show ¬ (P515 2 x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_true (show P515 2 x y by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_true (show P515 2 x y by unfold P515; omega)]
    decide

lemma p515_s12_zz (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P515one x y)) (x y : ℤ)
    (hx : x = 0) (hy : y = 0) :
    state (t + 1) x y = decide (P515 2 x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : ((x.natAbs + y.natAbs) = 0) ∨ ((x.natAbs + y.natAbs) = 1) ∨ ((x.natAbs + y.natAbs) = 2) ∨ ((x.natAbs + y.natAbs) = 3) ∨ (4 ≤ (x.natAbs + y.natAbs)) := by omega
  rcases hc with hd | hd | hd | hd | hd
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_false (show ¬ (P515one (x - 1) y) by unfold P515one; omega),
      decide_eq_false (show ¬ (P515one (x + 1) y) by unfold P515one; omega),
      decide_eq_false (show ¬ (P515one x (y - 1)) by unfold P515one; omega),
      decide_eq_false (show ¬ (P515one x (y + 1)) by unfold P515one; omega),
      decide_eq_true (show P515 2 x y by unfold P515; omega)]
    decide
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

lemma p515_s12_zp (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P515one x y)) (x y : ℤ)
    (hx : x = 0) (hy : 1 ≤ y) :
    state (t + 1) x y = decide (P515 2 x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : ((x.natAbs + y.natAbs) = 0) ∨ ((x.natAbs + y.natAbs) = 1) ∨ ((x.natAbs + y.natAbs) = 2) ∨ ((x.natAbs + y.natAbs) = 3) ∨ (4 ≤ (x.natAbs + y.natAbs)) := by omega
  rcases hc with hd | hd | hd | hd | hd
  · exfalso; omega
  · rw [decide_eq_false (show ¬ (P515one x y) by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_false (show ¬ (P515 2 x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_false (show ¬ (P515one x (y - 1)) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_false (show ¬ (P515 2 x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_true (show P515 2 x y by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_true (show P515 2 x y by unfold P515; omega)]
    decide

lemma p515_s12_pn (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P515one x y)) (x y : ℤ)
    (hx : 1 ≤ x) (hy : y ≤ -1) :
    state (t + 1) x y = decide (P515 2 x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : ((x.natAbs + y.natAbs) = 0) ∨ ((x.natAbs + y.natAbs) = 1) ∨ ((x.natAbs + y.natAbs) = 2) ∨ ((x.natAbs + y.natAbs) = 3) ∨ (4 ≤ (x.natAbs + y.natAbs)) := by omega
  rcases hc with hd | hd | hd | hd | hd
  · exfalso; omega
  · exfalso; omega
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_false (show ¬ (P515one (x - 1) y) by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_false (show ¬ (P515one x (y + 1)) by unfold P515one; omega),
      decide_eq_false (show ¬ (P515 2 x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_true (show P515 2 x y by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_true (show P515 2 x y by unfold P515; omega)]
    decide

lemma p515_s12_pz (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P515one x y)) (x y : ℤ)
    (hx : 1 ≤ x) (hy : y = 0) :
    state (t + 1) x y = decide (P515 2 x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : ((x.natAbs + y.natAbs) = 0) ∨ ((x.natAbs + y.natAbs) = 1) ∨ ((x.natAbs + y.natAbs) = 2) ∨ ((x.natAbs + y.natAbs) = 3) ∨ (4 ≤ (x.natAbs + y.natAbs)) := by omega
  rcases hc with hd | hd | hd | hd | hd
  · exfalso; omega
  · rw [decide_eq_false (show ¬ (P515one x y) by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_false (show ¬ (P515 2 x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_false (show ¬ (P515one (x - 1) y) by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_false (show ¬ (P515 2 x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_true (show P515 2 x y by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_true (show P515 2 x y by unfold P515; omega)]
    decide

lemma p515_s12_pp (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P515one x y)) (x y : ℤ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    state (t + 1) x y = decide (P515 2 x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : ((x.natAbs + y.natAbs) = 0) ∨ ((x.natAbs + y.natAbs) = 1) ∨ ((x.natAbs + y.natAbs) = 2) ∨ ((x.natAbs + y.natAbs) = 3) ∨ (4 ≤ (x.natAbs + y.natAbs)) := by omega
  rcases hc with hd | hd | hd | hd | hd
  · exfalso; omega
  · exfalso; omega
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_false (show ¬ (P515one (x - 1) y) by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_false (show ¬ (P515one x (y - 1)) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_false (show ¬ (P515 2 x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_true (show P515 2 x y by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515one x y by unfold P515one; omega),
      decide_eq_true (show P515one (x - 1) y by unfold P515one; omega),
      decide_eq_true (show P515one (x + 1) y by unfold P515one; omega),
      decide_eq_true (show P515one x (y - 1) by unfold P515one; omega),
      decide_eq_true (show P515one x (y + 1) by unfold P515one; omega),
      decide_eq_true (show P515 2 x y by unfold P515; omega)]
    decide

lemma p515_s12 (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P515one x y)) (x y : ℤ) :
    state (t + 1) x y = decide (P515 2 x y) := by
  rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy
  · exact p515_s12_nn t h x y (by omega) (by omega)
  · exact p515_s12_nz t h x y (by omega) (by omega)
  · exact p515_s12_np t h x y (by omega) (by omega)
  · exact p515_s12_zn t h x y (by omega) (by omega)
  · exact p515_s12_zz t h x y (by omega) (by omega)
  · exact p515_s12_zp t h x y (by omega) (by omega)
  · exact p515_s12_pn t h x y (by omega) (by omega)
  · exact p515_s12_pz t h x y (by omega) (by omega)
  · exact p515_s12_pp t h x y (by omega) (by omega)
lemma p515_step_nn (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P515 t x y)) (x y : ℤ)
    (hx : x ≤ -1) (hy : y ≤ -1) :
    state (t + 1) x y = decide (P515 (t + 1) x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ≤ -2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = -1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 1 ∧ (x + y) % 2 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 1 ∧ (x + y) % 2 = 1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 2 ∧ (x + y) % 2 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 2 ∧ (x + y) % 2 = 1) ∨ (3 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ∧ (x + y) % 2 = 0) ∨ (3 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ∧ (x + y) % 2 = 1) := by omega
  rcases hc with hd | hd | hd | hd | hd | hd | hd | hd | hd
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide

lemma p515_step_nz (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P515 t x y)) (x y : ℤ)
    (hx : x ≤ -1) (hy : y = 0) :
    state (t + 1) x y = decide (P515 (t + 1) x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ≤ -2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = -1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 1 ∧ (x + y) % 2 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 1 ∧ (x + y) % 2 = 1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 2 ∧ (x + y) % 2 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 2 ∧ (x + y) % 2 = 1) ∨ (3 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ∧ (x + y) % 2 = 0) ∨ (3 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ∧ (x + y) % 2 = 1) := by omega
  rcases hc with hd | hd | hd | hd | hd | hd | hd | hd | hd
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide

lemma p515_step_np (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P515 t x y)) (x y : ℤ)
    (hx : x ≤ -1) (hy : 1 ≤ y) :
    state (t + 1) x y = decide (P515 (t + 1) x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ≤ -2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = -1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 1 ∧ (x + y) % 2 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 1 ∧ (x + y) % 2 = 1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 2 ∧ (x + y) % 2 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 2 ∧ (x + y) % 2 = 1) ∨ (3 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ∧ (x + y) % 2 = 0) ∨ (3 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ∧ (x + y) % 2 = 1) := by omega
  rcases hc with hd | hd | hd | hd | hd | hd | hd | hd | hd
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide

lemma p515_step_zn (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P515 t x y)) (x y : ℤ)
    (hx : x = 0) (hy : y ≤ -1) :
    state (t + 1) x y = decide (P515 (t + 1) x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ≤ -2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = -1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 1 ∧ (x + y) % 2 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 1 ∧ (x + y) % 2 = 1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 2 ∧ (x + y) % 2 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 2 ∧ (x + y) % 2 = 1) ∨ (3 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ∧ (x + y) % 2 = 0) ∨ (3 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ∧ (x + y) % 2 = 1) := by omega
  rcases hc with hd | hd | hd | hd | hd | hd | hd | hd | hd
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide

lemma p515_step_zz (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P515 t x y)) (x y : ℤ)
    (hx : x = 0) (hy : y = 0) :
    state (t + 1) x y = decide (P515 (t + 1) x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ≤ -2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = -1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 1 ∧ (x + y) % 2 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 1 ∧ (x + y) % 2 = 1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 2 ∧ (x + y) % 2 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 2 ∧ (x + y) % 2 = 1) ∨ (3 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ∧ (x + y) % 2 = 0) ∨ (3 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ∧ (x + y) % 2 = 1) := by omega
  rcases hc with hd | hd | hd | hd | hd | hd | hd | hd | hd
  · exfalso; omega
  · exfalso; omega
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · exfalso; omega
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · exfalso; omega
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · exfalso; omega

lemma p515_step_zp (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P515 t x y)) (x y : ℤ)
    (hx : x = 0) (hy : 1 ≤ y) :
    state (t + 1) x y = decide (P515 (t + 1) x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ≤ -2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = -1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 1 ∧ (x + y) % 2 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 1 ∧ (x + y) % 2 = 1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 2 ∧ (x + y) % 2 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 2 ∧ (x + y) % 2 = 1) ∨ (3 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ∧ (x + y) % 2 = 0) ∨ (3 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ∧ (x + y) % 2 = 1) := by omega
  rcases hc with hd | hd | hd | hd | hd | hd | hd | hd | hd
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide

lemma p515_step_pn (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P515 t x y)) (x y : ℤ)
    (hx : 1 ≤ x) (hy : y ≤ -1) :
    state (t + 1) x y = decide (P515 (t + 1) x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ≤ -2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = -1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 1 ∧ (x + y) % 2 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 1 ∧ (x + y) % 2 = 1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 2 ∧ (x + y) % 2 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 2 ∧ (x + y) % 2 = 1) ∨ (3 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ∧ (x + y) % 2 = 0) ∨ (3 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ∧ (x + y) % 2 = 1) := by omega
  rcases hc with hd | hd | hd | hd | hd | hd | hd | hd | hd
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide

lemma p515_step_pz (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P515 t x y)) (x y : ℤ)
    (hx : 1 ≤ x) (hy : y = 0) :
    state (t + 1) x y = decide (P515 (t + 1) x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ≤ -2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = -1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 1 ∧ (x + y) % 2 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 1 ∧ (x + y) % 2 = 1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 2 ∧ (x + y) % 2 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 2 ∧ (x + y) % 2 = 1) ∨ (3 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ∧ (x + y) % 2 = 0) ∨ (3 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ∧ (x + y) % 2 = 1) := by omega
  rcases hc with hd | hd | hd | hd | hd | hd | hd | hd | hd
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide

lemma p515_step_pp (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P515 t x y)) (x y : ℤ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    state (t + 1) x y = decide (P515 (t + 1) x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have hc : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ≤ -2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = -1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 1 ∧ (x + y) % 2 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 1 ∧ (x + y) % 2 = 1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 2 ∧ (x + y) % 2 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = 2 ∧ (x + y) % 2 = 1) ∨ (3 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ∧ (x + y) % 2 = 0) ∨ (3 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ∧ (x + y) % 2 = 1) := by omega
  rcases hc with hd | hd | hd | hd | hd | hd | hd | hd | hd
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide
  · rw [decide_eq_true (show P515 t x y by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x - 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t (x + 1) y) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y - 1)) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 t x (y + 1)) by unfold P515; omega),
      decide_eq_true (show P515 (t + 1) x y by unfold P515; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P515 t x y) by unfold P515; omega),
      decide_eq_true (show P515 t (x - 1) y by unfold P515; omega),
      decide_eq_true (show P515 t (x + 1) y by unfold P515; omega),
      decide_eq_true (show P515 t x (y - 1) by unfold P515; omega),
      decide_eq_true (show P515 t x (y + 1) by unfold P515; omega),
      decide_eq_false (show ¬ (P515 (t + 1) x y) by unfold P515; omega)]
    decide

lemma p515_step (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P515 t x y)) (x y : ℤ) :
    state (t + 1) x y = decide (P515 (t + 1) x y) := by
  rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy
  · exact p515_step_nn t h x y (by omega) (by omega)
  · exact p515_step_nz t h x y (by omega) (by omega)
  · exact p515_step_np t h x y (by omega) (by omega)
  · exact p515_step_zn t h x y (by omega) (by omega)
  · exact p515_step_zz t h x y (by omega) (by omega)
  · exact p515_step_zp t h x y (by omega) (by omega)
  · exact p515_step_pn t h x y (by omega) (by omega)
  · exact p515_step_pz t h x y (by omega) (by omega)
  · exact p515_step_pp t h x y (by omega) (by omega)
/-- The whole plane at every stage `t ≥ 2`. -/
lemma p515_rows (t : ℕ) : ∀ x y : ℤ, state (t + 2) x y = decide (P515 (t + 2) x y) := by
  induction t with
  | zero =>
    have h1 : ∀ x y : ℤ, state (0 + 1) x y = decide (P515one x y) := p515_s01 0 p515_zero
    exact p515_s12 (0 + 1) h1
  | succ t ih => exact p515_step (t + 2) ih

/-- The x-axis: cell `j` is ON iff `j` is even and `j ≤ n - 2`. -/
lemma p515_ax (n : ℕ) (hn : 2 ≤ n) (j : ℕ) :
    state n (j : ℤ) 0 = decide (j % 2 = 0 ∧ j + 2 ≤ n ∨ n < j) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [p515_rows m]
  by_cases hh : j % 2 = 0 ∧ j + 2 ≤ m + 2 ∨ m + 2 < j
  · rw [decide_eq_true hh, decide_eq_true (show P515 (m + 2) (j : ℤ) 0 by unfold P515; omega)]
  · rw [decide_eq_false hh, decide_eq_false (show ¬ P515 (m + 2) (j : ℤ) 0 by unfold P515; omega)]

/-- Two steps later the digit string is the old one behind a new leading `10`. -/
lemma p515_shift (n : ℕ) (hn : 2 ≤ n) : a (n + 2) = a n + 10 ^ (n + 2) := by
  have e : ∀ j ∈ Finset.range (n + 1),
      ((state (n + 2) ((j + 1 + 1 : ℕ) : ℤ) 0).toNat : ℤ) * 10 ^ (n + 2 - (j + 1 + 1)) =
      ((state n (j : ℤ) 0).toNat : ℤ) * 10 ^ (n - j) := by
    intro j hj
    have hj2 := Finset.mem_range.mp hj
    rw [p515_ax (n + 2) (by omega) (j + 1 + 1), p515_ax n hn j, show n + 2 - (j + 1 + 1) = n - j by omega]
    by_cases hh : j % 2 = 0 ∧ j + 2 ≤ n ∨ n < j
    · rw [decide_eq_true hh,
        decide_eq_true (show (j + 1 + 1) % 2 = 0 ∧ j + 1 + 1 + 2 ≤ n + 2 ∨ n + 2 < j + 1 + 1 by omega)]
    · rw [decide_eq_false hh,
        decide_eq_false (show ¬ ((j + 1 + 1) % 2 = 0 ∧ j + 1 + 1 + 2 ≤ n + 2 ∨ n + 2 < j + 1 + 1) by omega)]
  have h0 : state (n + 2) ((0 : ℕ) : ℤ) 0 = true := by
    rw [p515_ax (n + 2) (by omega) 0]
    exact decide_eq_true (by omega)
  have h1 : state (n + 2) ((0 + 1 : ℕ) : ℤ) 0 = false := by
    rw [p515_ax (n + 2) (by omega) (0 + 1)]
    exact decide_eq_false (by omega)
  have key : a (n + 2) = ∑ j ∈ Finset.range (n + 1),
      ((state (n + 2) ((j + 1 + 1 : ℕ) : ℤ) 0).toNat : ℤ) * 10 ^ (n + 2 - (j + 1 + 1)) +
      ((state (n + 2) ((0 + 1 : ℕ) : ℤ) 0).toNat : ℤ) * 10 ^ (n + 2 - (0 + 1)) +
      ((state (n + 2) ((0 : ℕ) : ℤ) 0).toNat : ℤ) * 10 ^ (n + 2 - 0) := by
    unfold a
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
  rw [key, Finset.sum_congr rfl e, h0, h1]
  unfold a
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, Nat.sub_zero]
  ring

lemma p515_a0 : a 0 = 1 := by decide
lemma p515_a1 : a 1 = 10 := by decide
lemma p515_a2 : a 2 = 100 := by decide
lemma p515_a3 : a 3 = 1000 := by decide
lemma p515_a4 : a 4 = 10100 := by
  have h := p515_shift 2 (by omega)
  rw [p515_a2] at h
  exact h

/-- Closed forms, multiplied out. -/
lemma p515_cf (m : ℕ) : 99 * a (2 * m + 2) = 100 * (10 ^ (2 * m + 2) - 1) ∧
    99 * a (2 * m + 3) = 100 * (10 ^ (2 * m + 3) - 10) := by
  induction m with
  | zero => exact ⟨by rw [p515_a2]; norm_num, by rw [p515_a3]; norm_num⟩
  | succ m ih =>
    have s1 : a (2 * (m + 1) + 2) = a (2 * m + 2) + 10 ^ (2 * m + 2 + 2) := p515_shift (2 * m + 2) (by omega)
    have s2 : a (2 * (m + 1) + 3) = a (2 * m + 3) + 10 ^ (2 * m + 3 + 2) := p515_shift (2 * m + 3) (by omega)
    have p1 : (10 : ℤ) ^ (2 * (m + 1) + 2) = 100 * 10 ^ (2 * m + 2) := by ring
    have p2 : (10 : ℤ) ^ (2 * m + 2 + 2) = 100 * 10 ^ (2 * m + 2) := by ring
    have p3 : (10 : ℤ) ^ (2 * (m + 1) + 3) = 100 * 10 ^ (2 * m + 3) := by ring
    have p4 : (10 : ℤ) ^ (2 * m + 3 + 2) = 100 * 10 ^ (2 * m + 3) := by ring
    rw [s1, s2, p1, p2, p3, p4]
    constructor <;> linarith [ih.1, ih.2]

/-- The recurrence, from index 5 on. -/
lemma p515_rec (m : ℕ) : a (m + 5) = 10 * a (m + 4) + a (m + 3) - 10 * a (m + 2) := by
  have s1 : a (m + 5) = a (m + 3) + 10 ^ (m + 3 + 2) := p515_shift (m + 3) (by omega)
  have s2 : a (m + 4) = a (m + 2) + 10 ^ (m + 2 + 2) := p515_shift (m + 2) (by omega)
  have p1 : (10 : ℤ) ^ (m + 3 + 2) = 10 * 10 ^ (m + 2 + 2) := by ring
  rw [s1, s2, p1]
  ring

end A281146Corrected

open OMA.S_oeis_a281146 A281146Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a281146.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn hp
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 2 := ⟨(n - 2) / 2, by omega⟩
    have h := (p515_cf m).1
    have h2 : (99 : ℚ) * (a (2 * m + 2) : ℚ) = 100 * (10 ^ (2 * m + 2) - 1) := by exact_mod_cast h
    rw [eq_div_iff (by norm_num)]
    linarith
  · intro n hn hp
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 3 := ⟨(n - 3) / 2, by omega⟩
    have h := (p515_cf m).2
    have h2 : (99 : ℚ) * (a (2 * m + 3) : ℚ) = 100 * (10 ^ (2 * m + 3) - 10) := by exact_mod_cast h
    rw [eq_div_iff (by norm_num)]
    linarith
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have e1 : m + 5 - 1 = m + 4 := by omega
    have e2 : m + 5 - 2 = m + 3 := by omega
    have e3 : m + 5 - 3 = m + 2 := by omega
    rw [e1, e2, e3]
    exact p515_rec m
  · have el : ∀ S : PowerSeries ℤ, S * ((1 - X) * (1 + X) * (1 - 10 * X) : PowerSeries ℤ) =
        C (1 : ℤ) * (S * X ^ 0) + C (-10 : ℤ) * (S * X ^ 1) + C (-1 : ℤ) * (S * X ^ 2) +
          C (10 : ℤ) * (S * X ^ 3) := by
      intro S
      simp only [map_neg, map_one, map_ofNat]
      ring
    have er : (1 - X ^ 2 + 100 * X ^ 4 : PowerSeries ℤ) =
        C (1 : ℤ) * X ^ 0 + C (-1 : ℤ) * X ^ 2 + C (100 : ℤ) * X ^ 4 := by
      simp only [map_neg, map_one, map_ofNat]
      ring
    rw [el, er]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
    rcases Nat.lt_or_ge n 5 with h | h
    · interval_cases n <;> norm_num [p515_a0, p515_a1, p515_a2, p515_a3, p515_a4]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have e1 : m + 5 - 1 = m + 4 := by omega
      have e2 : m + 5 - 2 = m + 3 := by omega
      have e3 : m + 5 - 3 = m + 2 := by omega
      have e4 : m + 5 - 4 = m + 1 := by omega
      simp only [e1, e2, e3, e4]
      have hr := p515_rec m
      norm_num [coeff_C]
      linarith

