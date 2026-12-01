import OMAStatements.S_oeis_a288761

import Mathlib

/-!
# OEIS A288761 (2D Rule 501, diagonal): closed forms, g.f. and recurrence for n > 9

The whole pattern is described for every `n`: a cross of ON cells at even times and a cross of OFF cells (plus the
3 x 3 block at the origin) at odd times, proved by induction with a case split relative to `k = n / 2`. The diagonal
is read off this description.
-/

namespace A288761Corrected
open OMA.S_oeis_a288761 PowerSeries

def q_nx (c l r d u : Bool) : Bool :=
  Nat.testBit 501 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma q_succ (n : ℕ) (x y : ℤ) : state (n + 1) x y =
    q_nx (state n x y) (state n (x - 1) y) (state n (x + 1) y) (state n x (y - 1))
      (state n x (y + 1)) := rfl

lemma q_zero (x y : ℤ) : state 0 x y = decide (x = 0 ∧ y = 0) := rfl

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

/-- The ON cells at the time `2 k`. -/
def q_PE (k : ℕ) (x y : ℤ) : Prop :=
  (-1 ≤ x ∧ x ≤ 1 ∧ -((k : ℤ) - 1) ≤ y ∧ y ≤ (k : ℤ) - 1) ∨
  (-1 ≤ y ∧ y ≤ 1 ∧ -((k : ℤ) - 1) ≤ x ∧ x ≤ (k : ℤ) - 1) ∨
  (x = 0 ∧ -(k : ℤ) ≤ y ∧ y ≤ (k : ℤ)) ∨ (y = 0 ∧ -(k : ℤ) ≤ x ∧ x ≤ (k : ℤ))

/-- The OFF cells at the time `2 k + 1`. -/
def q_PO (k : ℕ) (x y : ℤ) : Prop :=
  (x = 0 ∧ -(k : ℤ) ≤ y ∧ y ≤ (k : ℤ)) ∨ (y = 0 ∧ -(k : ℤ) ≤ x ∧ x ≤ (k : ℤ)) ∨
  (-1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 ∧ 3 ≤ k)

instance (k : ℕ) (x y : ℤ) : Decidable (q_PE k x y) := by
  unfold q_PE
  infer_instance

instance (k : ℕ) (x y : ℤ) : Decidable (q_PO k x y) := by
  unfold q_PO
  infer_instance

lemma q_PE_nx (k : ℕ) (x y : ℤ) : q_PE k (-x) y ↔ q_PE k x y := by
  unfold q_PE
  omega
lemma q_PE_ny (k : ℕ) (x y : ℤ) : q_PE k x (-y) ↔ q_PE k x y := by
  unfold q_PE
  omega
lemma q_PO_nx (k : ℕ) (x y : ℤ) : q_PO k (-x) y ↔ q_PO k x y := by
  unfold q_PO
  omega
lemma q_PO_ny (k : ℕ) (x y : ℤ) : q_PO k x (-y) ↔ q_PO k x y := by
  unfold q_PO
  omega

lemma q_E0_0 (k : ℕ) (hk : k = 0) (x y : ℤ) (hx : x = 0) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (2 ≤ y)) with hy | hy | hy
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_E0_1 (k : ℕ) (hk : k = 0) (x y : ℤ) (hx : x = 1) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (2 ≤ y)) with hy | hy | hy
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_E0_2 (k : ℕ) (hk : k = 0) (x y : ℤ) (hx : 2 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (2 ≤ y)) with hy | hy | hy
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_E0 (k : ℕ) (hk : k = 0) (x y : ℤ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (x = 0) ∨ (x = 1) ∨ (2 ≤ x)) with hx | hx | hx
  · exact q_E0_0 k hk x y hx hy0
  · exact q_E0_1 k hk x y hx hy0
  · exact q_E0_2 k hk x y hx hy0

lemma q_E1_0 (k : ℕ) (hk : k = 1) (x y : ℤ) (hx : x = 0) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y)) with hy | hy | hy | hy
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_E1_1 (k : ℕ) (hk : k = 1) (x y : ℤ) (hx : x = 1) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y)) with hy | hy | hy | hy
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_E1_2 (k : ℕ) (hk : k = 1) (x y : ℤ) (hx : x = 2) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y)) with hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_E1_3 (k : ℕ) (hk : k = 1) (x y : ℤ) (hx : 3 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y)) with hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_E1 (k : ℕ) (hk : k = 1) (x y : ℤ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (x = 0) ∨ (x = 1) ∨ (x = 2) ∨ (3 ≤ x)) with hx | hx | hx | hx
  · exact q_E1_0 k hk x y hx hy0
  · exact q_E1_1 k hk x y hx hy0
  · exact q_E1_2 k hk x y hx hy0
  · exact q_E1_3 k hk x y hx hy0

lemma q_E2_0 (k : ℕ) (hk : k = 2) (x y : ℤ) (hx : x = 0) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (4 ≤ y)) with hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_E2_1 (k : ℕ) (hk : k = 2) (x y : ℤ) (hx : x = 1) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (4 ≤ y)) with hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_E2_2 (k : ℕ) (hk : k = 2) (x y : ℤ) (hx : x = 2) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (4 ≤ y)) with hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_E2_3 (k : ℕ) (hk : k = 2) (x y : ℤ) (hx : x = 3) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (4 ≤ y)) with hy | hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_E2_4 (k : ℕ) (hk : k = 2) (x y : ℤ) (hx : 4 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (4 ≤ y)) with hy | hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_E2 (k : ℕ) (hk : k = 2) (x y : ℤ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (x = 0) ∨ (x = 1) ∨ (x = 2) ∨ (x = 3) ∨ (4 ≤ x)) with hx | hx | hx | hx | hx
  · exact q_E2_0 k hk x y hx hy0
  · exact q_E2_1 k hk x y hx hy0
  · exact q_E2_2 k hk x y hx hy0
  · exact q_E2_3 k hk x y hx hy0
  · exact q_E2_4 k hk x y hx hy0

lemma q_E3_0 (k : ℕ) (hk : k = 3) (x y : ℤ) (hx : x = 0) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (y = 4) ∨ (5 ≤ y)) with hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_E3_1 (k : ℕ) (hk : k = 3) (x y : ℤ) (hx : x = 1) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (y = 4) ∨ (5 ≤ y)) with hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_E3_2 (k : ℕ) (hk : k = 3) (x y : ℤ) (hx : x = 2) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (y = 4) ∨ (5 ≤ y)) with hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_E3_3 (k : ℕ) (hk : k = 3) (x y : ℤ) (hx : x = 3) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (y = 4) ∨ (5 ≤ y)) with hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_E3_4 (k : ℕ) (hk : k = 3) (x y : ℤ) (hx : x = 4) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (y = 4) ∨ (5 ≤ y)) with hy | hy | hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_E3_5 (k : ℕ) (hk : k = 3) (x y : ℤ) (hx : 5 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (y = 4) ∨ (5 ≤ y)) with hy | hy | hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_E3 (k : ℕ) (hk : k = 3) (x y : ℤ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (x = 0) ∨ (x = 1) ∨ (x = 2) ∨ (x = 3) ∨ (x = 4) ∨ (5 ≤ x)) with hx | hx | hx | hx | hx | hx
  · exact q_E3_0 k hk x y hx hy0
  · exact q_E3_1 k hk x y hx hy0
  · exact q_E3_2 k hk x y hx hy0
  · exact q_E3_3 k hk x y hx hy0
  · exact q_E3_4 k hk x y hx hy0
  · exact q_E3_5 k hk x y hx hy0

lemma q_Eg_0 (k : ℕ) (hk : 4 ≤ k) (x y : ℤ) (hx : x = 0) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y ∧ y ≤ (k : ℤ) - 2) ∨ (y = (k : ℤ) - 1) ∨ (y = (k : ℤ)) ∨ (y = (k : ℤ) + 1) ∨ ((k : ℤ) + 2 ≤ y)) with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_Eg_1 (k : ℕ) (hk : 4 ≤ k) (x y : ℤ) (hx : x = 1) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y ∧ y ≤ (k : ℤ) - 2) ∨ (y = (k : ℤ) - 1) ∨ (y = (k : ℤ)) ∨ (y = (k : ℤ) + 1) ∨ ((k : ℤ) + 2 ≤ y)) with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_Eg_2 (k : ℕ) (hk : 4 ≤ k) (x y : ℤ) (hx : x = 2) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y ∧ y ≤ (k : ℤ) - 2) ∨ (y = (k : ℤ) - 1) ∨ (y = (k : ℤ)) ∨ (y = (k : ℤ) + 1) ∨ ((k : ℤ) + 2 ≤ y)) with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_Eg_3 (k : ℕ) (hk : 4 ≤ k) (x y : ℤ) (hx : 3 ≤ x ∧ x ≤ (k : ℤ) - 2) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y ∧ y ≤ (k : ℤ) - 2) ∨ (y = (k : ℤ) - 1) ∨ (y = (k : ℤ)) ∨ (y = (k : ℤ) + 1) ∨ ((k : ℤ) + 2 ≤ y)) with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_Eg_4 (k : ℕ) (hk : 4 ≤ k) (x y : ℤ) (hx : x = (k : ℤ) - 1) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y ∧ y ≤ (k : ℤ) - 2) ∨ (y = (k : ℤ) - 1) ∨ (y = (k : ℤ)) ∨ (y = (k : ℤ) + 1) ∨ ((k : ℤ) + 2 ≤ y)) with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_Eg_5 (k : ℕ) (hk : 4 ≤ k) (x y : ℤ) (hx : x = (k : ℤ)) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y ∧ y ≤ (k : ℤ) - 2) ∨ (y = (k : ℤ) - 1) ∨ (y = (k : ℤ)) ∨ (y = (k : ℤ) + 1) ∨ ((k : ℤ) + 2 ≤ y)) with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_true (show q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_true (show q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_Eg_6 (k : ℕ) (hk : 4 ≤ k) (x y : ℤ) (hx : x = (k : ℤ) + 1) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y ∧ y ≤ (k : ℤ) - 2) ∨ (y = (k : ℤ) - 1) ∨ (y = (k : ℤ)) ∨ (y = (k : ℤ) + 1) ∨ ((k : ℤ) + 2 ≤ y)) with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_true (show q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_Eg_7 (k : ℕ) (hk : 4 ≤ k) (x y : ℤ) (hx : (k : ℤ) + 2 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y ∧ y ≤ (k : ℤ) - 2) ∨ (y = (k : ℤ) - 1) ∨ (y = (k : ℤ)) ∨ (y = (k : ℤ) + 1) ∨ ((k : ℤ) + 2 ≤ y)) with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PE k x y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x - 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k (x + 1) y by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y - 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PE k x (y + 1) by unfold q_PE; omega),
      decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega)]
    decide

lemma q_Eg (k : ℕ) (hk : 4 ≤ k) (x y : ℤ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : (x = 0) ∨ (x = 1) ∨ (x = 2) ∨ (3 ≤ x ∧ x ≤ (k : ℤ) - 2) ∨ (x = (k : ℤ) - 1) ∨ (x = (k : ℤ)) ∨ (x = (k : ℤ) + 1) ∨ ((k : ℤ) + 2 ≤ x)) with hx | hx | hx | hx | hx | hx | hx | hx
  · exact q_Eg_0 k hk x y hx hy0
  · exact q_Eg_1 k hk x y hx hy0
  · exact q_Eg_2 k hk x y hx hy0
  · exact q_Eg_3 k hk x y hx hy0
  · exact q_Eg_4 k hk x y hx hy0
  · exact q_Eg_5 k hk x y hx hy0
  · exact q_Eg_6 k hk x y hx hy0
  · exact q_Eg_7 k hk x y hx hy0

lemma q_Epos (k : ℕ) (x y : ℤ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (decide (q_PE k x y)) (decide (q_PE k (x - 1) y)) (decide (q_PE k (x + 1) y))
      (decide (q_PE k x (y - 1))) (decide (q_PE k x (y + 1))) = !decide (q_PO k x y) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with hk | hk | hk | hk | hk
  · exact q_E0 k hk x y hx0 hy0
  · exact q_E1 k hk x y hx0 hy0
  · exact q_E2 k hk x y hx0 hy0
  · exact q_E3 k hk x y hx0 hy0
  · exact q_Eg k hk x y hx0 hy0

lemma q_O0_0 (k : ℕ) (hk : k = 0) (x y : ℤ) (hx : x = 0) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (2 ≤ y)) with hy | hy | hy
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_O0_1 (k : ℕ) (hk : k = 0) (x y : ℤ) (hx : x = 1) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (2 ≤ y)) with hy | hy | hy
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_O0_2 (k : ℕ) (hk : k = 0) (x y : ℤ) (hx : 2 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (2 ≤ y)) with hy | hy | hy
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_O0 (k : ℕ) (hk : k = 0) (x y : ℤ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (x = 0) ∨ (x = 1) ∨ (2 ≤ x)) with hx | hx | hx
  · exact q_O0_0 k hk x y hx hy0
  · exact q_O0_1 k hk x y hx hy0
  · exact q_O0_2 k hk x y hx hy0

lemma q_O1_0 (k : ℕ) (hk : k = 1) (x y : ℤ) (hx : x = 0) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y)) with hy | hy | hy | hy
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_O1_1 (k : ℕ) (hk : k = 1) (x y : ℤ) (hx : x = 1) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y)) with hy | hy | hy | hy
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_O1_2 (k : ℕ) (hk : k = 1) (x y : ℤ) (hx : x = 2) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y)) with hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_O1_3 (k : ℕ) (hk : k = 1) (x y : ℤ) (hx : 3 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y)) with hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_O1 (k : ℕ) (hk : k = 1) (x y : ℤ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (x = 0) ∨ (x = 1) ∨ (x = 2) ∨ (3 ≤ x)) with hx | hx | hx | hx
  · exact q_O1_0 k hk x y hx hy0
  · exact q_O1_1 k hk x y hx hy0
  · exact q_O1_2 k hk x y hx hy0
  · exact q_O1_3 k hk x y hx hy0

lemma q_O2_0 (k : ℕ) (hk : k = 2) (x y : ℤ) (hx : x = 0) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (4 ≤ y)) with hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_O2_1 (k : ℕ) (hk : k = 2) (x y : ℤ) (hx : x = 1) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (4 ≤ y)) with hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_O2_2 (k : ℕ) (hk : k = 2) (x y : ℤ) (hx : x = 2) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (4 ≤ y)) with hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_O2_3 (k : ℕ) (hk : k = 2) (x y : ℤ) (hx : x = 3) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (4 ≤ y)) with hy | hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_O2_4 (k : ℕ) (hk : k = 2) (x y : ℤ) (hx : 4 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (4 ≤ y)) with hy | hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_O2 (k : ℕ) (hk : k = 2) (x y : ℤ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (x = 0) ∨ (x = 1) ∨ (x = 2) ∨ (x = 3) ∨ (4 ≤ x)) with hx | hx | hx | hx | hx
  · exact q_O2_0 k hk x y hx hy0
  · exact q_O2_1 k hk x y hx hy0
  · exact q_O2_2 k hk x y hx hy0
  · exact q_O2_3 k hk x y hx hy0
  · exact q_O2_4 k hk x y hx hy0

lemma q_O3_0 (k : ℕ) (hk : k = 3) (x y : ℤ) (hx : x = 0) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (y = 4) ∨ (5 ≤ y)) with hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_O3_1 (k : ℕ) (hk : k = 3) (x y : ℤ) (hx : x = 1) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (y = 4) ∨ (5 ≤ y)) with hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_O3_2 (k : ℕ) (hk : k = 3) (x y : ℤ) (hx : x = 2) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (y = 4) ∨ (5 ≤ y)) with hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_O3_3 (k : ℕ) (hk : k = 3) (x y : ℤ) (hx : x = 3) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (y = 4) ∨ (5 ≤ y)) with hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_O3_4 (k : ℕ) (hk : k = 3) (x y : ℤ) (hx : x = 4) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (y = 4) ∨ (5 ≤ y)) with hy | hy | hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_O3_5 (k : ℕ) (hk : k = 3) (x y : ℤ) (hx : 5 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (y = 4) ∨ (5 ≤ y)) with hy | hy | hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_O3 (k : ℕ) (hk : k = 3) (x y : ℤ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (x = 0) ∨ (x = 1) ∨ (x = 2) ∨ (x = 3) ∨ (x = 4) ∨ (5 ≤ x)) with hx | hx | hx | hx | hx | hx
  · exact q_O3_0 k hk x y hx hy0
  · exact q_O3_1 k hk x y hx hy0
  · exact q_O3_2 k hk x y hx hy0
  · exact q_O3_3 k hk x y hx hy0
  · exact q_O3_4 k hk x y hx hy0
  · exact q_O3_5 k hk x y hx hy0

lemma q_Og_0 (k : ℕ) (hk : 4 ≤ k) (x y : ℤ) (hx : x = 0) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y ∧ y ≤ (k : ℤ) - 2) ∨ (y = (k : ℤ) - 1) ∨ (y = (k : ℤ)) ∨ (y = (k : ℤ) + 1) ∨ ((k : ℤ) + 2 ≤ y)) with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_Og_1 (k : ℕ) (hk : 4 ≤ k) (x y : ℤ) (hx : x = 1) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y ∧ y ≤ (k : ℤ) - 2) ∨ (y = (k : ℤ) - 1) ∨ (y = (k : ℤ)) ∨ (y = (k : ℤ) + 1) ∨ ((k : ℤ) + 2 ≤ y)) with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_Og_2 (k : ℕ) (hk : 4 ≤ k) (x y : ℤ) (hx : x = 2) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y ∧ y ≤ (k : ℤ) - 2) ∨ (y = (k : ℤ) - 1) ∨ (y = (k : ℤ)) ∨ (y = (k : ℤ) + 1) ∨ ((k : ℤ) + 2 ≤ y)) with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_Og_3 (k : ℕ) (hk : 4 ≤ k) (x y : ℤ) (hx : 3 ≤ x ∧ x ≤ (k : ℤ) - 2) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y ∧ y ≤ (k : ℤ) - 2) ∨ (y = (k : ℤ) - 1) ∨ (y = (k : ℤ)) ∨ (y = (k : ℤ) + 1) ∨ ((k : ℤ) + 2 ≤ y)) with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_Og_4 (k : ℕ) (hk : 4 ≤ k) (x y : ℤ) (hx : x = (k : ℤ) - 1) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y ∧ y ≤ (k : ℤ) - 2) ∨ (y = (k : ℤ) - 1) ∨ (y = (k : ℤ)) ∨ (y = (k : ℤ) + 1) ∨ ((k : ℤ) + 2 ≤ y)) with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_Og_5 (k : ℕ) (hk : 4 ≤ k) (x y : ℤ) (hx : x = (k : ℤ)) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y ∧ y ≤ (k : ℤ) - 2) ∨ (y = (k : ℤ) - 1) ∨ (y = (k : ℤ)) ∨ (y = (k : ℤ) + 1) ∨ ((k : ℤ) + 2 ≤ y)) with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_true (show q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_Og_6 (k : ℕ) (hk : 4 ≤ k) (x y : ℤ) (hx : x = (k : ℤ) + 1) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y ∧ y ≤ (k : ℤ) - 2) ∨ (y = (k : ℤ) - 1) ∨ (y = (k : ℤ)) ∨ (y = (k : ℤ) + 1) ∨ ((k : ℤ) + 2 ≤ y)) with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_true (show q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_true (show q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_Og_7 (k : ℕ) (hk : 4 ≤ k) (x y : ℤ) (hx : (k : ℤ) + 2 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (3 ≤ y ∧ y ≤ (k : ℤ) - 2) ∨ (y = (k : ℤ) - 1) ∨ (y = (k : ℤ)) ∨ (y = (k : ℤ) + 1) ∨ ((k : ℤ) + 2 ≤ y)) with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ q_PO k x y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x - 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k (x + 1) y by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y - 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PO k x (y + 1) by unfold q_PO; omega),
      decide_eq_false (show ¬ q_PE (k + 1) x y by unfold q_PE; omega)]
    decide

lemma q_Og (k : ℕ) (hk : 4 ≤ k) (x y : ℤ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : (x = 0) ∨ (x = 1) ∨ (x = 2) ∨ (3 ≤ x ∧ x ≤ (k : ℤ) - 2) ∨ (x = (k : ℤ) - 1) ∨ (x = (k : ℤ)) ∨ (x = (k : ℤ) + 1) ∨ ((k : ℤ) + 2 ≤ x)) with hx | hx | hx | hx | hx | hx | hx | hx
  · exact q_Og_0 k hk x y hx hy0
  · exact q_Og_1 k hk x y hx hy0
  · exact q_Og_2 k hk x y hx hy0
  · exact q_Og_3 k hk x y hx hy0
  · exact q_Og_4 k hk x y hx hy0
  · exact q_Og_5 k hk x y hx hy0
  · exact q_Og_6 k hk x y hx hy0
  · exact q_Og_7 k hk x y hx hy0

lemma q_Opos (k : ℕ) (x y : ℤ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    q_nx (!decide (q_PO k x y)) (!decide (q_PO k (x - 1) y)) (!decide (q_PO k (x + 1) y))
      (!decide (q_PO k x (y - 1))) (!decide (q_PO k x (y + 1))) = decide (q_PE (k + 1) x y) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with hk | hk | hk | hk | hk
  · exact q_O0 k hk x y hx0 hy0
  · exact q_O1 k hk x y hx0 hy0
  · exact q_O2 k hk x y hx0 hy0
  · exact q_O3 k hk x y hx0 hy0
  · exact q_Og k hk x y hx0 hy0

lemma q_stepE (k n : ℕ) (H : ∀ x y : ℤ, state n x y = decide (q_PE k x y)) :
    ∀ x y : ℤ, state (n + 1) x y = !decide (q_PO k x y) := by
  have pos : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → state (n + 1) x y = !decide (q_PO k x y) := by
    intro x y hx hy
    rw [q_succ, H, H, H, H, H]
    exact q_Epos k x y hx hy
  have hy : ∀ x y : ℤ, 0 ≤ x → state (n + 1) x y = !decide (q_PO k x y) := by
    intro x y hx
    rcases le_total 0 y with h | h
    · exact pos x y hx h
    · rw [← q_symY (n + 1) x y, pos x (-y) hx (by omega), decide_eq_decide.mpr (q_PO_ny k x y)]
  intro x y
  rcases le_total 0 x with h | h
  · exact hy x y h
  · rw [← q_symX (n + 1) x y, hy (-x) y (by omega), decide_eq_decide.mpr (q_PO_nx k x y)]

lemma q_stepO (k n : ℕ) (H : ∀ x y : ℤ, state n x y = !decide (q_PO k x y)) :
    ∀ x y : ℤ, state (n + 1) x y = decide (q_PE (k + 1) x y) := by
  have pos : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → state (n + 1) x y = decide (q_PE (k + 1) x y) := by
    intro x y hx hy
    rw [q_succ, H, H, H, H, H]
    exact q_Opos k x y hx hy
  have hy : ∀ x y : ℤ, 0 ≤ x → state (n + 1) x y = decide (q_PE (k + 1) x y) := by
    intro x y hx
    rcases le_total 0 y with h | h
    · exact pos x y hx h
    · rw [← q_symY (n + 1) x y, pos x (-y) hx (by omega), decide_eq_decide.mpr (q_PE_ny (k + 1) x y)]
  intro x y
  rcases le_total 0 x with h | h
  · exact hy x y h
  · rw [← q_symX (n + 1) x y, hy (-x) y (by omega), decide_eq_decide.mpr (q_PE_nx (k + 1) x y)]

/-- The whole pattern at every time. -/
lemma q_rows (k : ℕ) : (∀ x y : ℤ, state (2 * k) x y = decide (q_PE k x y)) ∧
    (∀ x y : ℤ, state (2 * k + 1) x y = !decide (q_PO k x y)) := by
  induction k with
  | zero =>
    have h0 : ∀ x y : ℤ, state (2 * 0) x y = decide (q_PE 0 x y) := by
      intro x y
      show state 0 x y = _
      rw [q_zero, decide_eq_decide]
      unfold q_PE
      push_cast
      omega
    exact ⟨h0, q_stepE 0 (2 * 0) h0⟩
  | succ k ih =>
    have hE : ∀ x y : ℤ, state (2 * (k + 1)) x y = decide (q_PE (k + 1) x y) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
      exact q_stepO k (2 * k + 1) ih.2
    exact ⟨hE, q_stepE (k + 1) (2 * (k + 1)) hE⟩

lemma q_geo (N : ℕ) : 9 * ∑ k ∈ Finset.range N, 10 ^ k + 1 = 10 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma q_low (n M : ℕ) (h : M ≤ n + 1) :
    ∑ k ∈ Finset.range (n + 1), (if k < M then 10 ^ k else 0) = ∑ k ∈ Finset.range M, 10 ^ k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma q_high (n M : ℕ) (h : M ≤ n + 1) :
    ∑ k ∈ Finset.range (n + 1), (if k < M then 0 else 10 ^ k) + ∑ k ∈ Finset.range M, 10 ^ k =
      ∑ k ∈ Finset.range (n + 1), 10 ^ k := by
  rw [← q_low n M h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

lemma q_lowd (n M : ℕ) (h : M ≤ n + 1) :
    9 * ∑ i ∈ Finset.range (n + 1), (if n - i < M then 10 ^ (n - i) else 0) + 1 = 10 ^ M := by
  have h1 : ∑ i ∈ Finset.range (n + 1), (if n - i < M then 10 ^ (n - i) else 0) =
      ∑ k ∈ Finset.range (n + 1), (if k < M then 10 ^ k else 0) := by
    rw [← Finset.sum_range_reflect (fun k => if k < M then 10 ^ k else 0) (n + 1)]
    rfl
  rw [h1, q_low n M h]
  exact q_geo M

lemma q_highd (n M : ℕ) (h : M ≤ n + 1) :
    9 * ∑ i ∈ Finset.range (n + 1), (if n - i < M then 0 else 10 ^ (n - i)) + 10 ^ M = 10 ^ (n + 1) := by
  have h1 : ∑ i ∈ Finset.range (n + 1), (if n - i < M then 0 else 10 ^ (n - i)) =
      ∑ k ∈ Finset.range (n + 1), (if k < M then 0 else 10 ^ k) := by
    rw [← Finset.sum_range_reflect (fun k => if k < M then 0 else 10 ^ k) (n + 1)]
    rfl
  rw [h1]
  have h2 := q_high n M h
  have h3 := q_geo M
  have h4 := q_geo (n + 1)
  omega

def dN (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n (i : ℤ) (i : ℤ)).toNat * 10 ^ (n - i)

lemma a_eq (n : ℕ) : a n = dN n := rfl

lemma q_digE (n k M : ℕ) (hn : n = 2 * k) (hk : 3 ≤ k) (hM : M + 1 = n) : 9 * dN n + 10 ^ M = 10 ^ (n + 1) := by
  have H := (q_rows k).1
  rw [← hn] at H
  have e : ∀ i ∈ Finset.range (n + 1),
      (state n (i : ℤ) (i : ℤ)).toNat * 10 ^ (n - i) =
        (if n - i < M then 0 else 10 ^ (n - i)) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    by_cases hc : n - i < M
    · rw [H, if_pos hc, decide_eq_false (show ¬ q_PE k (i : ℤ) (i : ℤ) by unfold q_PE; omega)]
      simp
    · rw [H, if_neg hc, decide_eq_true (show q_PE k (i : ℤ) (i : ℤ) by unfold q_PE; omega)]
      simp
  unfold dN
  rw [Finset.sum_congr rfl e]
  exact q_highd n M (by omega)

lemma q_digO (n k M : ℕ) (hn : n = 2 * k + 1) (hk : 3 ≤ k) (hM : M + 1 = n) : 9 * dN n + 1 = 10 ^ M := by
  have H := (q_rows k).2
  rw [← hn] at H
  have e : ∀ i ∈ Finset.range (n + 1),
      (state n (i : ℤ) (i : ℤ)).toNat * 10 ^ (n - i) =
        (if n - i < M then 10 ^ (n - i) else 0) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    by_cases hc : n - i < M
    · rw [H, if_pos hc, decide_eq_false (show ¬ q_PO k (i : ℤ) (i : ℤ) by unfold q_PO; omega)]
      simp
    · rw [H, if_neg hc, decide_eq_true (show q_PO k (i : ℤ) (i : ℤ) by unfold q_PO; omega)]
      simp
  unfold dN
  rw [Finset.sum_congr rfl e]
  exact q_lowd n M (by omega)

lemma q_d_0 : dN 0 = 1 := by
  have H : ∀ x y : ℤ, state 0 x y = decide (q_PE 0 x y) := (q_rows 0).1
  unfold dN
  simp only [H]
  decide
lemma q_d_1 : dN 1 = 1 := by
  have H : ∀ x y : ℤ, state 1 x y = !decide (q_PO 0 x y) := (q_rows 0).2
  unfold dN
  simp only [H]
  decide
lemma q_d_2 : dN 2 = 100 := by
  have H : ∀ x y : ℤ, state 2 x y = decide (q_PE 1 x y) := (q_rows 1).1
  unfold dN
  simp only [H]
  decide
lemma q_d_3 : dN 3 = 111 := by
  have H : ∀ x y : ℤ, state 3 x y = !decide (q_PO 1 x y) := (q_rows 1).2
  unfold dN
  simp only [H]
  decide
lemma q_d_4 : dN 4 = 11000 := by
  have H : ∀ x y : ℤ, state 4 x y = decide (q_PE 2 x y) := (q_rows 2).1
  unfold dN
  simp only [H]
  decide
lemma q_d_5 : dN 5 = 11111 := by
  have H : ∀ x y : ℤ, state 5 x y = !decide (q_PO 2 x y) := (q_rows 2).2
  unfold dN
  simp only [H]
  decide
lemma q_d_6 : dN 6 = 1100000 := by
  have h := q_digE 6 3 5 (by norm_num) (by norm_num) (by norm_num)
  rw [show (10 : ℕ) ^ 5 = 100000 by norm_num, show (10 : ℕ) ^ (6 + 1) = 10000000 by norm_num] at h
  generalize dN 6 = d at h ⊢
  omega
lemma q_d_7 : dN 7 = 111111 := by
  have h := q_digO 7 3 6 (by norm_num) (by norm_num) (by norm_num)
  rw [show (10 : ℕ) ^ 6 = 1000000 by norm_num] at h
  generalize dN 7 = d at h ⊢
  omega
lemma q_d_8 : dN 8 = 110000000 := by
  have h := q_digE 8 4 7 (by norm_num) (by norm_num) (by norm_num)
  rw [show (10 : ℕ) ^ 7 = 10000000 by norm_num, show (10 : ℕ) ^ (8 + 1) = 1000000000 by norm_num] at h
  generalize dN 8 = d at h ⊢
  omega
lemma q_d_9 : dN 9 = 11111111 := by
  have h := q_digO 9 4 8 (by norm_num) (by norm_num) (by norm_num)
  rw [show (10 : ℕ) ^ 8 = 100000000 by norm_num] at h
  generalize dN 9 = d at h ⊢
  omega
lemma a0 : a 0 = 1 := by
  rw [a_eq]
  exact q_d_0
lemma a1 : a 1 = 1 := by
  rw [a_eq]
  exact q_d_1
lemma a2 : a 2 = 100 := by
  rw [a_eq]
  exact q_d_2
lemma a3 : a 3 = 111 := by
  rw [a_eq]
  exact q_d_3
lemma a4 : a 4 = 11000 := by
  rw [a_eq]
  exact q_d_4
lemma a5 : a 5 = 11111 := by
  rw [a_eq]
  exact q_d_5
lemma a6 : a 6 = 1100000 := by
  rw [a_eq]
  exact q_d_6
lemma a7 : a 7 = 111111 := by
  rw [a_eq]
  exact q_d_7
lemma a8 : a 8 = 110000000 := by
  rw [a_eq]
  exact q_d_8
lemma a9 : a 9 = 11111111 := by
  rw [a_eq]
  exact q_d_9

lemma q_rec (j : ℕ) : (a (j + 10) : ℤ) = 101 * a (j + 8) - 100 * a (j + 6) := by
  rw [a_eq, a_eq, a_eq]
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
  · have h10 : 9 * dN (2 * i + 10) + 1000000000 * 10 ^ (2 * i) = 100000000000 * 10 ^ (2 * i) := by
      have h := q_digE (2 * i + 10) (i + 5) (2 * i + 9) (by omega) (by omega) (by omega)
      rw [show (10 : ℕ) ^ (2 * i + 9) = 1000000000 * 10 ^ (2 * i) by ring, show (10 : ℕ) ^ (2 * i + 10 + 1) = 100000000000 * 10 ^ (2 * i) by ring] at h
      exact h
    have h8 : 9 * dN (2 * i + 8) + 10000000 * 10 ^ (2 * i) = 1000000000 * 10 ^ (2 * i) := by
      have h := q_digE (2 * i + 8) (i + 4) (2 * i + 7) (by omega) (by omega) (by omega)
      rw [show (10 : ℕ) ^ (2 * i + 7) = 10000000 * 10 ^ (2 * i) by ring, show (10 : ℕ) ^ (2 * i + 8 + 1) = 1000000000 * 10 ^ (2 * i) by ring] at h
      exact h
    have h6 : 9 * dN (2 * i + 6) + 100000 * 10 ^ (2 * i) = 10000000 * 10 ^ (2 * i) := by
      have h := q_digE (2 * i + 6) (i + 3) (2 * i + 5) (by omega) (by omega) (by omega)
      rw [show (10 : ℕ) ^ (2 * i + 5) = 100000 * 10 ^ (2 * i) by ring, show (10 : ℕ) ^ (2 * i + 6 + 1) = 10000000 * 10 ^ (2 * i) by ring] at h
      exact h
    generalize (10 : ℕ) ^ (2 * i) = P at h10 h8 h6
    generalize dN (2 * i + 10) = d10 at h10 ⊢
    generalize dN (2 * i + 8) = d8 at h8 ⊢
    generalize dN (2 * i + 6) = d6 at h6 ⊢
    linarith
  · have h10 : 9 * dN (2 * i + 1 + 10) + 1 = 10000000000 * 10 ^ (2 * i) := by
      have h := q_digO (2 * i + 1 + 10) (i + 5) (2 * i + 1 + 9) (by omega) (by omega) (by omega)
      rw [show (10 : ℕ) ^ (2 * i + 1 + 9) = 10000000000 * 10 ^ (2 * i) by ring] at h
      exact h
    have h8 : 9 * dN (2 * i + 1 + 8) + 1 = 100000000 * 10 ^ (2 * i) := by
      have h := q_digO (2 * i + 1 + 8) (i + 4) (2 * i + 1 + 7) (by omega) (by omega) (by omega)
      rw [show (10 : ℕ) ^ (2 * i + 1 + 7) = 100000000 * 10 ^ (2 * i) by ring] at h
      exact h
    have h6 : 9 * dN (2 * i + 1 + 6) + 1 = 1000000 * 10 ^ (2 * i) := by
      have h := q_digO (2 * i + 1 + 6) (i + 3) (2 * i + 1 + 5) (by omega) (by omega) (by omega)
      rw [show (10 : ℕ) ^ (2 * i + 1 + 5) = 1000000 * 10 ^ (2 * i) by ring] at h
      exact h
    generalize (10 : ℕ) ^ (2 * i) = P at h10 h8 h6
    generalize dN (2 * i + 1 + 10) = d10 at h10 ⊢
    generalize dN (2 * i + 1 + 8) = d8 at h8 ⊢
    generalize dN (2 * i + 1 + 6) = d6 at h6 ⊢
    linarith

end A288761Corrected

open OMA.S_oeis_a288761 A288761Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a288761.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have el : ∀ S : PowerSeries ℤ, S * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) : PowerSeries ℤ) =
        C (1 : ℤ) * (S * X ^ 0) + C (-101 : ℤ) * (S * X ^ 2) + C (100 : ℤ) * (S * X ^ 4) := by
      intro S
      simp only [map_neg, map_one, map_ofNat]
      ring
    have er : (1 + X - X ^ 2 + 10 * X ^ 3 + 1000 * X ^ 4 - 1000 * X ^ 6 - 1000000 * X ^ 7 + 1000000 * X ^ 9 : PowerSeries ℤ) =
        C (1 : ℤ) * X ^ 0 + C (1 : ℤ) * X ^ 1 + C (-1 : ℤ) * X ^ 2 + C (10 : ℤ) * X ^ 3 + C (1000 : ℤ) * X ^ 4 + C (-1000 : ℤ) * X ^ 6 + C (-1000000 : ℤ) * X ^ 7 + C (1000000 : ℤ) * X ^ 9 := by
      simp only [map_neg, map_one, map_ofNat]
      ring
    rw [el, er]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
    rcases Nat.lt_or_ge n 10 with h | h
    · interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      have e1 : m + 10 - 1 = m + 9 := by omega
      have e2 : m + 10 - 2 = m + 8 := by omega
      have e3 : m + 10 - 3 = m + 7 := by omega
      have e4 : m + 10 - 4 = m + 6 := by omega
      have e6 : m + 10 - 6 = m + 4 := by omega
      have e7 : m + 10 - 7 = m + 3 := by omega
      have e9 : m + 10 - 9 = m + 1 := by omega
      simp only [e1, e2, e3, e4, e6, e7, e9]
      have hr := q_rec m
      norm_num [coeff_C]
      linarith
  · intro n hn he
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := q_digE (m + 1) ((m + 1) / 2) m (by omega) (by omega) rfl
    have e : (10 : ℕ) ^ (m + 1 + 1) = 100 * 10 ^ m := by ring
    rw [e] at h
    rw [Nat.add_sub_cancel, a_eq]
    generalize (10 : ℕ) ^ m = P at h ⊢
    omega
  · intro n hn he
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := q_digO (m + 1) ((m + 1) / 2) m (by omega) (by omega) rfl
    rw [a_eq]
    have h3 : (9 * (dN (m + 1) : ℤ) + 1 : ℤ) = 10 ^ m := by exact_mod_cast h
    have e : (10 : ℤ) ^ (m + 1) = 10 * 10 ^ m := by ring
    have h2 : (10 : ℤ) ^ (m + 1) - 10 = 90 * (dN (m + 1) : ℤ) := by linarith
    rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 10 := ⟨n - 10, by omega⟩
    have e2 : j + 10 - 2 = j + 8 := by omega
    have e4 : j + 10 - 4 = j + 6 := by omega
    rw [e2, e4]
    exact q_rec j

