import OMAStatements.S_oeis_a281217

import Mathlib

/-!
# OEIS A281217 (2D Rule 342, x-axis from the origin, base 2): closed formula with floor(52 * 16^k / 15)

The whole plane is described for every stage t >= 0: with `d = t - |x| - |y|`, cells with `d < 0`
are OFF; at even t a cell is ON iff `d % 4 = 0`, at odd t iff `d % 4 != 3`. The step lemma is a local
case analysis. On the axis the binary string grows by 0001 or 0111 every four stages, which gives the
four residue classes of the formula with the factor 52 inside the floor.
-/

namespace A281217Corrected
open OMA.S_oeis_a281217 PowerSeries

/-- Stage `t`, with `d = t - |x| - |y|`: OFF outside the diamond (`d < 0`); inside, for even `t` the cell is ON
iff `d` is divisible by 4, and for odd `t` it is ON iff `d` is not 3 modulo 4. -/
def P342 (t : ℕ) (x y : ℤ) : Prop :=
  0 ≤ (t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ) ∧
    (t % 2 = 0 ∧ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 0 ∨
     t % 2 = 1 ∧ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 ≠ 3)

instance (t : ℕ) (x y : ℤ) : Decidable (P342 t x y) := by unfold P342; infer_instance

lemma p342_zero (x y : ℤ) : state 0 x y = decide (P342 0 x y) := by
  show decide (x = 0 ∧ y = 0) = decide (P342 0 x y)
  by_cases hh : x = 0 ∧ y = 0
  · rw [decide_eq_true hh, decide_eq_true (show P342 0 x y by unfold P342; omega)]
  · rw [decide_eq_false hh, decide_eq_false (show ¬ P342 0 x y by unfold P342; omega)]

lemma p342_step_nn (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P342 t x y)) (x y : ℤ)
    (hx : x ≤ -1) (hy : y ≤ -1) :
    state (t + 1) x y = decide (P342 (t + 1) x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have ax0 : (x.natAbs : ℤ) = -x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = -x + 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = -x - 1 := by omega
  have ay0 : (y.natAbs : ℤ) = -y := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = -y + 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = -y - 1 := by omega
  have hc : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ≤ -2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = -1) ∨ (0 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ))) := by omega
  rcases hc with hd | hd | hd
  · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
      decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
      decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
      decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
    decide
  · have s0 : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 3) := by omega
    have s1 : (t % 2 = 0) ∨ (t % 2 = 1) := by omega
    rcases s0 with s0 | s0 | s0 | s0 <;> rcases s1 with s1 | s1
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide

lemma p342_step_nz (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P342 t x y)) (x y : ℤ)
    (hx : x ≤ -1) (hy : y = 0) :
    state (t + 1) x y = decide (P342 (t + 1) x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have ax0 : (x.natAbs : ℤ) = -x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = -x + 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = -x - 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  have hc : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ≤ -2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = -1) ∨ (0 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ))) := by omega
  rcases hc with hd | hd | hd
  · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
      decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
      decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
    decide
  · have s0 : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 3) := by omega
    have s1 : (t % 2 = 0) ∨ (t % 2 = 1) := by omega
    rcases s0 with s0 | s0 | s0 | s0 <;> rcases s1 with s1 | s1
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide

lemma p342_step_np (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P342 t x y)) (x y : ℤ)
    (hx : x ≤ -1) (hy : 1 ≤ y) :
    state (t + 1) x y = decide (P342 (t + 1) x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have ax0 : (x.natAbs : ℤ) = -x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = -x + 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = -x - 1 := by omega
  have ay0 : (y.natAbs : ℤ) = y := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = y - 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = y + 1 := by omega
  have hc : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ≤ -2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = -1) ∨ (0 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ))) := by omega
  rcases hc with hd | hd | hd
  · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
      decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
      decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
      decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
    decide
  · have s0 : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 3) := by omega
    have s1 : (t % 2 = 0) ∨ (t % 2 = 1) := by omega
    rcases s0 with s0 | s0 | s0 | s0 <;> rcases s1 with s1 | s1
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide

lemma p342_step_zn (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P342 t x y)) (x y : ℤ)
    (hx : x = 0) (hy : y ≤ -1) :
    state (t + 1) x y = decide (P342 (t + 1) x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have ax0 : (x.natAbs : ℤ) = 0 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 1 := by omega
  have ay0 : (y.natAbs : ℤ) = -y := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = -y + 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = -y - 1 := by omega
  have hc : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ≤ -2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = -1) ∨ (0 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ))) := by omega
  rcases hc with hd | hd | hd
  · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
      decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
      decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
    decide
  · have s0 : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 3) := by omega
    have s1 : (t % 2 = 0) ∨ (t % 2 = 1) := by omega
    rcases s0 with s0 | s0 | s0 | s0 <;> rcases s1 with s1 | s1
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide

lemma p342_step_zz (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P342 t x y)) (x y : ℤ)
    (hx : x = 0) (hy : y = 0) :
    state (t + 1) x y = decide (P342 (t + 1) x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have ax0 : (x.natAbs : ℤ) = 0 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  have hc : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ≤ -2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = -1) ∨ (0 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ))) := by omega
  rcases hc with hd | hd | hd
  · exfalso; omega
  · exfalso; omega
  · have s0 : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 3) := by omega
    have s1 : (t % 2 = 0) ∨ (t % 2 = 1) := by omega
    rcases s0 with s0 | s0 | s0 | s0 <;> rcases s1 with s1 | s1
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · exfalso; omega
    · exfalso; omega
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · exfalso; omega
    · exfalso; omega
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide

lemma p342_step_zp (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P342 t x y)) (x y : ℤ)
    (hx : x = 0) (hy : 1 ≤ y) :
    state (t + 1) x y = decide (P342 (t + 1) x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have ax0 : (x.natAbs : ℤ) = 0 := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = 1 := by omega
  have ay0 : (y.natAbs : ℤ) = y := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = y - 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = y + 1 := by omega
  have hc : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ≤ -2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = -1) ∨ (0 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ))) := by omega
  rcases hc with hd | hd | hd
  · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
      decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
      decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
    decide
  · have s0 : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 3) := by omega
    have s1 : (t % 2 = 0) ∨ (t % 2 = 1) := by omega
    rcases s0 with s0 | s0 | s0 | s0 <;> rcases s1 with s1 | s1
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide

lemma p342_step_pn (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P342 t x y)) (x y : ℤ)
    (hx : 1 ≤ x) (hy : y ≤ -1) :
    state (t + 1) x y = decide (P342 (t + 1) x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = -y := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = -y + 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = -y - 1 := by omega
  have hc : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ≤ -2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = -1) ∨ (0 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ))) := by omega
  rcases hc with hd | hd | hd
  · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
      decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
      decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
      decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
    decide
  · have s0 : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 3) := by omega
    have s1 : (t % 2 = 0) ∨ (t % 2 = 1) := by omega
    rcases s0 with s0 | s0 | s0 | s0 <;> rcases s1 with s1 | s1
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide

lemma p342_step_pz (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P342 t x y)) (x y : ℤ)
    (hx : 1 ≤ x) (hy : y = 0) :
    state (t + 1) x y = decide (P342 (t + 1) x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = 0 := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = 1 := by omega
  have hc : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ≤ -2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = -1) ∨ (0 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ))) := by omega
  rcases hc with hd | hd | hd
  · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
      decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
      decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
    decide
  · have s0 : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 3) := by omega
    have s1 : (t % 2 = 0) ∨ (t % 2 = 1) := by omega
    rcases s0 with s0 | s0 | s0 | s0 <;> rcases s1 with s1 | s1
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide

lemma p342_step_pp (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P342 t x y)) (x y : ℤ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    state (t + 1) x y = decide (P342 (t + 1) x y) := by
  rw [state, h x y, h (x - 1) y, h (x + 1) y, h x (y - 1), h x (y + 1)]
  have ax0 : (x.natAbs : ℤ) = x := by omega
  have ax1 : ((x - 1).natAbs : ℤ) = x - 1 := by omega
  have ax2 : ((x + 1).natAbs : ℤ) = x + 1 := by omega
  have ay0 : (y.natAbs : ℤ) = y := by omega
  have ay1 : ((y - 1).natAbs : ℤ) = y - 1 := by omega
  have ay2 : ((y + 1).natAbs : ℤ) = y + 1 := by omega
  have hc : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) ≤ -2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) = -1) ∨ (0 ≤ ((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ))) := by omega
  rcases hc with hd | hd | hd
  · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
    decide
  · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
      decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
      decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
      decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
      decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
    decide
  · have s0 : (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 0) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 1) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 2) ∨ (((t : ℤ) - (x.natAbs : ℤ) - (y.natAbs : ℤ)) % 4 = 3) := by omega
    have s1 : (t % 2 = 0) ∨ (t % 2 = 1) := by omega
    rcases s0 with s0 | s0 | s0 | s0 <;> rcases s1 with s1 | s1
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_true (show P342 t x y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x - 1) y) by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y - 1)) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 (t + 1) x y) by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t (x + 1) y) by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_false (show ¬ (P342 t x (y + 1)) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide
    · rw [decide_eq_false (show ¬ (P342 t x y) by unfold P342; omega),
        decide_eq_true (show P342 t (x - 1) y by unfold P342; omega),
        decide_eq_true (show P342 t (x + 1) y by unfold P342; omega),
        decide_eq_true (show P342 t x (y - 1) by unfold P342; omega),
        decide_eq_true (show P342 t x (y + 1) by unfold P342; omega),
        decide_eq_true (show P342 (t + 1) x y by unfold P342; omega)]
      decide

lemma p342_step (t : ℕ) (h : ∀ x y : ℤ, state t x y = decide (P342 t x y)) (x y : ℤ) :
    state (t + 1) x y = decide (P342 (t + 1) x y) := by
  rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy
  · exact p342_step_nn t h x y (by omega) (by omega)
  · exact p342_step_nz t h x y (by omega) (by omega)
  · exact p342_step_np t h x y (by omega) (by omega)
  · exact p342_step_zn t h x y (by omega) (by omega)
  · exact p342_step_zz t h x y (by omega) (by omega)
  · exact p342_step_zp t h x y (by omega) (by omega)
  · exact p342_step_pn t h x y (by omega) (by omega)
  · exact p342_step_pz t h x y (by omega) (by omega)
  · exact p342_step_pp t h x y (by omega) (by omega)
/-- The whole plane at every stage. -/
lemma p342_rows (t : ℕ) : ∀ x y : ℤ, state t x y = decide (P342 t x y) := by
  induction t with
  | zero => exact p342_zero
  | succ t ih => exact p342_step t ih

/-- The x-axis: cell `j ≤ n` at distance `d = n - j` from the right edge. -/
lemma p342_ax (n j : ℕ) :
    state n (j : ℤ) 0 = decide (j ≤ n ∧ (n % 2 = 0 ∧ (n - j) % 4 = 0 ∨ n % 2 = 1 ∧ (n - j) % 4 ≠ 3)) := by
  rw [p342_rows n]
  by_cases hh : j ≤ n ∧ (n % 2 = 0 ∧ (n - j) % 4 = 0 ∨ n % 2 = 1 ∧ (n - j) % 4 ≠ 3)
  · rw [decide_eq_true hh, decide_eq_true (show P342 n (j : ℤ) 0 by unfold P342; omega)]
  · rw [decide_eq_false hh, decide_eq_false (show ¬ P342 n (j : ℤ) 0 by unfold P342; omega)]

/-- Four steps later the bit string is the old one followed by `0001` (even `n`) or `0111` (odd `n`). -/
lemma p342_shift (n : ℕ) : a (n + 4) = 16 * a n + (if n % 2 = 0 then 1 else 7) := by
  have e : ∀ j ∈ Finset.range (n + 1),
      ((state (n + 4) (j : ℤ) 0).toNat : ℤ) * 2 ^ (n + 4 - j) =
      16 * (((state n (j : ℤ) 0).toNat : ℤ) * 2 ^ (n - j)) := by
    intro j hj
    have hj2 := Finset.mem_range.mp hj
    rw [show n + 4 - j = (n - j) + 4 by omega, pow_add, p342_ax (n + 4) j, p342_ax n j]
    by_cases hh : j ≤ n ∧ (n % 2 = 0 ∧ (n - j) % 4 = 0 ∨ n % 2 = 1 ∧ (n - j) % 4 ≠ 3)
    · rw [decide_eq_true hh, decide_eq_true (show j ≤ (n + 4) ∧ ((n + 4) % 2 = 0 ∧ ((n + 4) - j) % 4 = 0 ∨ (n + 4) % 2 = 1 ∧ ((n + 4) - j) % 4 ≠ 3) by omega)]
      ring
    · rw [decide_eq_false hh, decide_eq_false (show ¬ (j ≤ (n + 4) ∧ ((n + 4) % 2 = 0 ∧ ((n + 4) - j) % 4 = 0 ∨ (n + 4) % 2 = 1 ∧ ((n + 4) - j) % 4 ≠ 3)) by omega)]
      ring
  have key : a (n + 4) = ∑ j ∈ Finset.range (n + 1),
      ((state (n + 4) (j : ℤ) 0).toNat : ℤ) * 2 ^ (n + 4 - j) +
      ((state (n + 4) ((n + 1 : ℕ) : ℤ) 0).toNat : ℤ) * 2 ^ (n + 4 - (n + 1)) +
      ((state (n + 4) ((n + 2 : ℕ) : ℤ) 0).toNat : ℤ) * 2 ^ (n + 4 - (n + 2)) +
      ((state (n + 4) ((n + 3 : ℕ) : ℤ) 0).toNat : ℤ) * 2 ^ (n + 4 - (n + 3)) +
      ((state (n + 4) ((n + 4 : ℕ) : ℤ) 0).toNat : ℤ) * 2 ^ (n + 4 - (n + 4)) := by
    unfold a
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have ha : a n = ∑ j ∈ Finset.range (n + 1), ((state n (j : ℤ) 0).toNat : ℤ) * 2 ^ (n - j) := rfl
  have x1 : n + 4 - (n + 1) = 3 := by omega
  have x2 : n + 4 - (n + 2) = 2 := by omega
  have x3 : n + 4 - (n + 3) = 1 := by omega
  have x4 : n + 4 - (n + 4) = 0 := by omega
  by_cases hp : n % 2 = 0
  · have c1 : state (n + 4) ((n + 1 : ℕ) : ℤ) 0 = false := by
      rw [p342_ax (n + 4) (n + 1)]
      exact decide_eq_false (by omega)
    have c2 : state (n + 4) ((n + 2 : ℕ) : ℤ) 0 = false := by
      rw [p342_ax (n + 4) (n + 2)]
      exact decide_eq_false (by omega)
    have c3 : state (n + 4) ((n + 3 : ℕ) : ℤ) 0 = false := by
      rw [p342_ax (n + 4) (n + 3)]
      exact decide_eq_false (by omega)
    have c4 : state (n + 4) ((n + 4 : ℕ) : ℤ) 0 = true := by
      rw [p342_ax (n + 4) (n + 4)]
      exact decide_eq_true (by omega)
    rw [key, Finset.sum_congr rfl e, ← Finset.mul_sum, ← ha, x1, x2, x3, x4, c1, c2, c3, c4, if_pos hp]
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero]
    ring
  · have c1 : state (n + 4) ((n + 1 : ℕ) : ℤ) 0 = false := by
      rw [p342_ax (n + 4) (n + 1)]
      exact decide_eq_false (by omega)
    have c2 : state (n + 4) ((n + 2 : ℕ) : ℤ) 0 = true := by
      rw [p342_ax (n + 4) (n + 2)]
      exact decide_eq_true (by omega)
    have c3 : state (n + 4) ((n + 3 : ℕ) : ℤ) 0 = true := by
      rw [p342_ax (n + 4) (n + 3)]
      exact decide_eq_true (by omega)
    have c4 : state (n + 4) ((n + 4 : ℕ) : ℤ) 0 = true := by
      rw [p342_ax (n + 4) (n + 4)]
      exact decide_eq_true (by omega)
    rw [key, Finset.sum_congr rfl e, ← Finset.mul_sum, ← ha, x1, x2, x3, x4, c1, c2, c3, c4, if_neg hp]
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero]
    ring

lemma p342_a0 : a 0 = 1 := by decide
lemma p342_a1 : a 1 = 3 := by decide
lemma p342_a2 : a 2 = 1 := by decide
lemma p342_a3 : a 3 = 7 := by decide

/-- Closed forms for the four residues of the index modulo 4, multiplied out. -/
lemma p342_cf (q : ℕ) : 15 * a (4 * q) + 1 = 16 ^ (q + 1) ∧ 15 * a (4 * q + 1) + 7 = 52 * 16 ^ q ∧
    15 * a (4 * q + 2) + 1 = 16 ^ (q + 1) ∧ 15 * a (4 * q + 3) + 7 = 7 * 16 ^ (q + 1) := by
  induction q with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · show 15 * a 0 + 1 = 16 ^ (0 + 1)
      rw [p342_a0]; norm_num
    · show 15 * a 1 + 7 = 52 * 16 ^ 0
      rw [p342_a1]; norm_num
    · show 15 * a 2 + 1 = 16 ^ (0 + 1)
      rw [p342_a2]; norm_num
    · show 15 * a 3 + 7 = 7 * 16 ^ (0 + 1)
      rw [p342_a3]; norm_num
  | succ q ih =>
    have s0 : a (4 * (q + 1)) = 16 * a (4 * q) + 1 := by
      have h := p342_shift (4 * q)
      rw [if_pos (by omega)] at h
      exact h
    have s1 : a (4 * (q + 1) + 1) = 16 * a (4 * q + 1) + 7 := by
      have h := p342_shift (4 * q + 1)
      rw [if_neg (by omega)] at h
      exact h
    have s2 : a (4 * (q + 1) + 2) = 16 * a (4 * q + 2) + 1 := by
      have h := p342_shift (4 * q + 2)
      rw [if_pos (by omega)] at h
      exact h
    have s3 : a (4 * (q + 1) + 3) = 16 * a (4 * q + 3) + 7 := by
      have h := p342_shift (4 * q + 3)
      rw [if_neg (by omega)] at h
      exact h
    have p1 : (16 : ℤ) ^ (q + 1 + 1) = 16 * 16 ^ (q + 1) := by ring
    have p2 : (16 : ℤ) ^ (q + 1) = 16 * 16 ^ q := by ring
    rw [s0, s1, s2, s3, p1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]

lemma p342_floor (q : ℚ) (A r : ℤ) (h : q = 15 * (A : ℚ) + (r : ℚ)) (h0 : 0 ≤ r) (h1 : r < 15) :
    ⌊q / 15⌋ = A := by
  have h0' : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast h0
  have h1' : (r : ℚ) < 15 := by exact_mod_cast h1
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · rw [div_lt_iff₀ (by norm_num)]
    linarith

lemma p342_fA (q : ℕ) : ⌊(16 : ℚ) ^ (q + 1) / 15⌋ = a (4 * q) := by
  have h := (p342_cf q).1
  have h2 : (15 : ℚ) * (a (4 * q) : ℚ) + 1 = 16 ^ (q + 1) := by exact_mod_cast h
  exact p342_floor _ _ 1 (by push_cast; linarith) (by norm_num) (by norm_num)

lemma p342_fB (q : ℕ) : ⌊52 * (16 : ℚ) ^ q / 15⌋ = a (4 * q + 1) := by
  have h := (p342_cf q).2.1
  have h2 : (15 : ℚ) * (a (4 * q + 1) : ℚ) + 7 = 52 * 16 ^ q := by exact_mod_cast h
  exact p342_floor _ _ 7 (by push_cast; linarith) (by norm_num) (by norm_num)

lemma p342_k (n : ℕ) : (⌊(n : ℚ) / 4⌋).toNat = n / 4 := by
  have h : ⌊(n : ℚ) / 4⌋ = ((n / 4 : ℕ) : ℤ) := by
    have h1 : (n : ℚ) = 4 * ((n / 4 : ℕ) : ℚ) + ((n % 4 : ℕ) : ℚ) := by
      exact_mod_cast (Nat.div_add_mod n 4).symm
    have h2 : ((n % 4 : ℕ) : ℚ) < 4 := by exact_mod_cast Nat.mod_lt n (by norm_num)
    have h3 : (0 : ℚ) ≤ ((n % 4 : ℕ) : ℚ) := Nat.cast_nonneg _
    rw [Int.floor_eq_iff, Int.cast_natCast]
    constructor
    · rw [le_div_iff₀ (by norm_num)]
      linarith
    · rw [div_lt_iff₀ (by norm_num)]
      linarith
  rw [h]
  exact Int.toNat_natCast _

end A281217Corrected

open OMA.S_oeis_a281217 A281217Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a281217.main := by
  intro n k
  have hk : k = n / 4 := p342_k n
  clear_value k
  subst hk
  obtain ⟨q, hq⟩ : ∃ q, n = 4 * q ∨ n = 4 * q + 1 ∨ n = 4 * q + 2 ∨ n = 4 * q + 3 := ⟨n / 4, by omega⟩
  rcases hq with rfl | rfl | rfl | rfl
  · have e0 : 4 * q / 4 = q := by omega
    have e1 : (4 * q + 1) % 2 = 1 := by omega
    have e2 : (4 * q + 3) % 4 = 3 := by omega
    have e3 : (4 * q + 1) % 4 = 1 := by omega
    simp only [e0, e1, e2, e3]
    rw [p342_fA q, p342_fB q]
    norm_num
  · have e0 : (4 * q + 1) / 4 = q := by omega
    have e1 : (4 * q + 1 + 1) % 2 = 0 := by omega
    have e2 : (4 * q + 1 + 3) % 4 = 0 := by omega
    have e3 : (4 * q + 1 + 1) % 4 = 2 := by omega
    simp only [e0, e1, e2, e3]
    rw [p342_fA q, p342_fB q]
    norm_num
  · have e0 : (4 * q + 2) / 4 = q := by omega
    have e1 : (4 * q + 2 + 1) % 2 = 1 := by omega
    have e2 : (4 * q + 2 + 3) % 4 = 1 := by omega
    have e3 : (4 * q + 2 + 1) % 4 = 3 := by omega
    have hA : a (4 * q + 2) = a (4 * q) := by linarith [(p342_cf q).1, (p342_cf q).2.2.1]
    simp only [e0, e1, e2, e3]
    rw [p342_fA q, p342_fB q, hA]
    norm_num
  · have e0 : (4 * q + 3) / 4 = q := by omega
    have e1 : (4 * q + 3 + 1) % 2 = 0 := by omega
    have e2 : (4 * q + 3 + 3) % 4 = 2 := by omega
    have e3 : (4 * q + 3 + 1) % 4 = 0 := by omega
    have hA : a (4 * q + 3) = 7 * a (4 * q) := by linarith [(p342_cf q).1, (p342_cf q).2.2.2]
    simp only [e0, e1, e2, e3]
    rw [p342_fA q, p342_fB q, hA]
    norm_num

