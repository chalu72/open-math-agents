import OMAStatements.S_oeis_a272567

import Mathlib

/-!
# OEIS A272567 (2D Rule 501, the first differences of the number of ON cells): closed forms, g.f. and recurrence for n > 10

The whole pattern of Rule 501 is described for every `n` and proved by induction; the ON cells of the square are
counted with indicator functions of intervals.
-/

namespace A272567Corrected
open OMA.S_oeis_a272567 PowerSeries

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

/-- Indicator of the indices `i` of the window `[0, 2t]` with `|i - t| ≤ k`. -/
def q_wI (t k i : ℕ) : ℤ := if t ≤ i + k ∧ i ≤ t + k then 1 else 0

lemma q_sum_wI (t k : ℕ) (hk : k ≤ t) :
    ∑ i ∈ Finset.range (2 * t + 1), q_wI t k i = 2 * (k : ℤ) + 1 := by
  unfold q_wI
  rw [Finset.sum_boole]
  have e : (Finset.range (2 * t + 1)).filter (fun i => t ≤ i + k ∧ i ≤ t + k) =
      Finset.Icc (t - k) (t + k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [e, Nat.card_Icc]
  have e2 : t + k + 1 - (t - k) = 2 * k + 1 := by omega
  rw [e2]
  push_cast
  ring

lemma q_dbl (t k l : ℕ) (hk : k ≤ t) (hl : l ≤ t) :
    ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1), q_wI t k i * q_wI t l j =
      (2 * (k : ℤ) + 1) * (2 * (l : ℤ) + 1) := by
  rw [← Finset.sum_mul_sum, q_sum_wI t k hk, q_sum_wI t l hl]

lemma q_dbl_one (m : ℕ) :
    ∑ _i ∈ Finset.range m, ∑ _j ∈ Finset.range m, (1 : ℤ) = (m : ℤ) * (m : ℤ) := by
  simp

/-- The count as a double sum of indicators. -/
lemma q_card (t : ℕ) : onCount t = ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
    (if state t ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) = true then (1 : ℤ) else 0) := by
  unfold onCount
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  rfl

/-- A plus sign with arms of length `k`. -/
def q_PL (k : ℕ) (x y : ℤ) : Prop :=
  (x = 0 ∧ -(k : ℤ) ≤ y ∧ y ≤ (k : ℤ)) ∨ (y = 0 ∧ -(k : ℤ) ≤ x ∧ x ≤ (k : ℤ))

instance (k : ℕ) (x y : ℤ) : Decidable (q_PL k x y) := by
  unfold q_PL
  infer_instance

lemma q_PE_small (k : ℕ) (hk : k ≤ 1) (x y : ℤ) : q_PE k x y ↔ q_PL k x y := by
  unfold q_PE q_PL
  omega

lemma q_PO_small (k : ℕ) (hk : k ≤ 2) (x y : ℤ) : q_PO k x y ↔ q_PL k x y := by
  unfold q_PO q_PL
  omega

lemma q_indPon (t k i j : ℕ) :
    (if decide (q_PL k ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ))) = true then (1 : ℤ) else 0) =
      q_wI t 0 i * q_wI t k j + q_wI t k i * q_wI t 0 j - q_wI t 0 i * q_wI t 0 j := by
  have hx : ((i : ℤ) - (t : ℤ)) ≤ -(k : ℤ) - 1 ∨ (-(k : ℤ) ≤ ((i : ℤ) - (t : ℤ)) ∧ ((i : ℤ) - (t : ℤ)) ≤ -1) ∨ ((i : ℤ) - (t : ℤ)) = 0 ∨ (1 ≤ ((i : ℤ) - (t : ℤ)) ∧ ((i : ℤ) - (t : ℤ)) ≤ (k : ℤ)) ∨ (k : ℤ) + 1 ≤ ((i : ℤ) - (t : ℤ)) := by omega
  have hy : ((j : ℤ) - (t : ℤ)) ≤ -(k : ℤ) - 1 ∨ (-(k : ℤ) ≤ ((j : ℤ) - (t : ℤ)) ∧ ((j : ℤ) - (t : ℤ)) ≤ -1) ∨ ((j : ℤ) - (t : ℤ)) = 0 ∨ (1 ≤ ((j : ℤ) - (t : ℤ)) ∧ ((j : ℤ) - (t : ℤ)) ≤ (k : ℤ)) ∨ (k : ℤ) + 1 ≤ ((j : ℤ) - (t : ℤ)) := by omega
  unfold q_wI
  rcases hx with hx | hx | hx | hx | hx <;>
   ((first | rw [if_pos (show t ≤ i + 0 ∧ i ≤ t + 0 by omega)] | rw [if_neg (show ¬ (t ≤ i + 0 ∧ i ≤ t + 0) by omega)])
    (first | rw [if_pos (show t ≤ i + k ∧ i ≤ t + k by omega)] | rw [if_neg (show ¬ (t ≤ i + k ∧ i ≤ t + k) by omega)])) <;>
  rcases hy with hy | hy | hy | hy | hy <;>
    ((first | rw [if_pos (show t ≤ j + 0 ∧ j ≤ t + 0 by omega)] | rw [if_neg (show ¬ (t ≤ j + 0 ∧ j ≤ t + 0) by omega)])
     (first | rw [if_pos (show t ≤ j + k ∧ j ≤ t + k by omega)] | rw [if_neg (show ¬ (t ≤ j + k ∧ j ≤ t + k) by omega)])
     (first | rw [decide_eq_true (show q_PL k ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) by unfold q_PL; omega)] | rw [decide_eq_false (show ¬ q_PL k ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) by unfold q_PL; omega)])
     (first | rw [if_pos (by decide)] | rw [if_neg (by decide)])
     first | done | omega)

lemma q_indPoff (t k i j : ℕ) :
    (if (!decide (q_PL k ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)))) = true then (1 : ℤ) else 0) =
      1 - (q_wI t 0 i * q_wI t k j + q_wI t k i * q_wI t 0 j - q_wI t 0 i * q_wI t 0 j) := by
  have hx : ((i : ℤ) - (t : ℤ)) ≤ -(k : ℤ) - 1 ∨ (-(k : ℤ) ≤ ((i : ℤ) - (t : ℤ)) ∧ ((i : ℤ) - (t : ℤ)) ≤ -1) ∨ ((i : ℤ) - (t : ℤ)) = 0 ∨ (1 ≤ ((i : ℤ) - (t : ℤ)) ∧ ((i : ℤ) - (t : ℤ)) ≤ (k : ℤ)) ∨ (k : ℤ) + 1 ≤ ((i : ℤ) - (t : ℤ)) := by omega
  have hy : ((j : ℤ) - (t : ℤ)) ≤ -(k : ℤ) - 1 ∨ (-(k : ℤ) ≤ ((j : ℤ) - (t : ℤ)) ∧ ((j : ℤ) - (t : ℤ)) ≤ -1) ∨ ((j : ℤ) - (t : ℤ)) = 0 ∨ (1 ≤ ((j : ℤ) - (t : ℤ)) ∧ ((j : ℤ) - (t : ℤ)) ≤ (k : ℤ)) ∨ (k : ℤ) + 1 ≤ ((j : ℤ) - (t : ℤ)) := by omega
  unfold q_wI
  rcases hx with hx | hx | hx | hx | hx <;>
   ((first | rw [if_pos (show t ≤ i + 0 ∧ i ≤ t + 0 by omega)] | rw [if_neg (show ¬ (t ≤ i + 0 ∧ i ≤ t + 0) by omega)])
    (first | rw [if_pos (show t ≤ i + k ∧ i ≤ t + k by omega)] | rw [if_neg (show ¬ (t ≤ i + k ∧ i ≤ t + k) by omega)])) <;>
  rcases hy with hy | hy | hy | hy | hy <;>
    ((first | rw [if_pos (show t ≤ j + 0 ∧ j ≤ t + 0 by omega)] | rw [if_neg (show ¬ (t ≤ j + 0 ∧ j ≤ t + 0) by omega)])
     (first | rw [if_pos (show t ≤ j + k ∧ j ≤ t + k by omega)] | rw [if_neg (show ¬ (t ≤ j + k ∧ j ≤ t + k) by omega)])
     (first | rw [decide_eq_true (show q_PL k ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) by unfold q_PL; omega)] | rw [decide_eq_false (show ¬ q_PL k ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) by unfold q_PL; omega)])
     (first | rw [if_pos (by decide)] | rw [if_neg (by decide)])
     first | done | omega)

lemma q_indE (t k i j : ℕ) (hk : 1 ≤ k) :
    (if decide (q_PE (k + 1) ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ))) = true then (1 : ℤ) else 0) =
      q_wI t 1 i * q_wI t k j + q_wI t k i * q_wI t 1 j - q_wI t 1 i * q_wI t 1 j
        + q_wI t 0 i * q_wI t (k + 1) j - q_wI t 0 i * q_wI t k j + q_wI t (k + 1) i * q_wI t 0 j - q_wI t k i * q_wI t 0 j := by
  have hx : ((i : ℤ) - (t : ℤ)) ≤ -(k : ℤ) - 2 ∨ ((i : ℤ) - (t : ℤ)) = -(k : ℤ) - 1 ∨ (-(k : ℤ) ≤ ((i : ℤ) - (t : ℤ)) ∧ ((i : ℤ) - (t : ℤ)) ≤ -2) ∨ ((i : ℤ) - (t : ℤ)) = -1 ∨ ((i : ℤ) - (t : ℤ)) = 0 ∨ ((i : ℤ) - (t : ℤ)) = 1 ∨ (2 ≤ ((i : ℤ) - (t : ℤ)) ∧ ((i : ℤ) - (t : ℤ)) ≤ (k : ℤ)) ∨ ((i : ℤ) - (t : ℤ)) = (k : ℤ) + 1 ∨ (k : ℤ) + 2 ≤ ((i : ℤ) - (t : ℤ)) := by omega
  have hy : ((j : ℤ) - (t : ℤ)) ≤ -(k : ℤ) - 2 ∨ ((j : ℤ) - (t : ℤ)) = -(k : ℤ) - 1 ∨ (-(k : ℤ) ≤ ((j : ℤ) - (t : ℤ)) ∧ ((j : ℤ) - (t : ℤ)) ≤ -2) ∨ ((j : ℤ) - (t : ℤ)) = -1 ∨ ((j : ℤ) - (t : ℤ)) = 0 ∨ ((j : ℤ) - (t : ℤ)) = 1 ∨ (2 ≤ ((j : ℤ) - (t : ℤ)) ∧ ((j : ℤ) - (t : ℤ)) ≤ (k : ℤ)) ∨ ((j : ℤ) - (t : ℤ)) = (k : ℤ) + 1 ∨ (k : ℤ) + 2 ≤ ((j : ℤ) - (t : ℤ)) := by omega
  unfold q_wI
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
   ((first | rw [if_pos (show t ≤ i + 0 ∧ i ≤ t + 0 by omega)] | rw [if_neg (show ¬ (t ≤ i + 0 ∧ i ≤ t + 0) by omega)])
    (first | rw [if_pos (show t ≤ i + 1 ∧ i ≤ t + 1 by omega)] | rw [if_neg (show ¬ (t ≤ i + 1 ∧ i ≤ t + 1) by omega)])
    (first | rw [if_pos (show t ≤ i + k ∧ i ≤ t + k by omega)] | rw [if_neg (show ¬ (t ≤ i + k ∧ i ≤ t + k) by omega)])
    (first | rw [if_pos (show t ≤ i + (k + 1) ∧ i ≤ t + (k + 1) by omega)] | rw [if_neg (show ¬ (t ≤ i + (k + 1) ∧ i ≤ t + (k + 1)) by omega)])) <;>
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
    ((first | rw [if_pos (show t ≤ j + 0 ∧ j ≤ t + 0 by omega)] | rw [if_neg (show ¬ (t ≤ j + 0 ∧ j ≤ t + 0) by omega)])
     (first | rw [if_pos (show t ≤ j + 1 ∧ j ≤ t + 1 by omega)] | rw [if_neg (show ¬ (t ≤ j + 1 ∧ j ≤ t + 1) by omega)])
     (first | rw [if_pos (show t ≤ j + k ∧ j ≤ t + k by omega)] | rw [if_neg (show ¬ (t ≤ j + k ∧ j ≤ t + k) by omega)])
     (first | rw [if_pos (show t ≤ j + (k + 1) ∧ j ≤ t + (k + 1) by omega)] | rw [if_neg (show ¬ (t ≤ j + (k + 1) ∧ j ≤ t + (k + 1)) by omega)])
     (first | rw [decide_eq_true (show q_PE (k + 1) ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) by unfold q_PE; omega)] | rw [decide_eq_false (show ¬ q_PE (k + 1) ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) by unfold q_PE; omega)])
     (first | rw [if_pos (by decide)] | rw [if_neg (by decide)])
     first | done | omega)

lemma q_indO (t k i j : ℕ) (hk : 3 ≤ k) :
    (if (!decide (q_PO k ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)))) = true then (1 : ℤ) else 0) =
      1 - (q_wI t 0 i * q_wI t k j + q_wI t k i * q_wI t 0 j + q_wI t 1 i * q_wI t 1 j
        - q_wI t 0 i * q_wI t 1 j - q_wI t 1 i * q_wI t 0 j) := by
  have hx : ((i : ℤ) - (t : ℤ)) ≤ -(k : ℤ) - 1 ∨ (-(k : ℤ) ≤ ((i : ℤ) - (t : ℤ)) ∧ ((i : ℤ) - (t : ℤ)) ≤ -2) ∨ ((i : ℤ) - (t : ℤ)) = -1 ∨ ((i : ℤ) - (t : ℤ)) = 0 ∨ ((i : ℤ) - (t : ℤ)) = 1 ∨ (2 ≤ ((i : ℤ) - (t : ℤ)) ∧ ((i : ℤ) - (t : ℤ)) ≤ (k : ℤ)) ∨ (k : ℤ) + 1 ≤ ((i : ℤ) - (t : ℤ)) := by omega
  have hy : ((j : ℤ) - (t : ℤ)) ≤ -(k : ℤ) - 1 ∨ (-(k : ℤ) ≤ ((j : ℤ) - (t : ℤ)) ∧ ((j : ℤ) - (t : ℤ)) ≤ -2) ∨ ((j : ℤ) - (t : ℤ)) = -1 ∨ ((j : ℤ) - (t : ℤ)) = 0 ∨ ((j : ℤ) - (t : ℤ)) = 1 ∨ (2 ≤ ((j : ℤ) - (t : ℤ)) ∧ ((j : ℤ) - (t : ℤ)) ≤ (k : ℤ)) ∨ (k : ℤ) + 1 ≤ ((j : ℤ) - (t : ℤ)) := by omega
  unfold q_wI
  rcases hx with hx | hx | hx | hx | hx | hx | hx <;>
   ((first | rw [if_pos (show t ≤ i + 0 ∧ i ≤ t + 0 by omega)] | rw [if_neg (show ¬ (t ≤ i + 0 ∧ i ≤ t + 0) by omega)])
    (first | rw [if_pos (show t ≤ i + 1 ∧ i ≤ t + 1 by omega)] | rw [if_neg (show ¬ (t ≤ i + 1 ∧ i ≤ t + 1) by omega)])
    (first | rw [if_pos (show t ≤ i + k ∧ i ≤ t + k by omega)] | rw [if_neg (show ¬ (t ≤ i + k ∧ i ≤ t + k) by omega)])) <;>
  rcases hy with hy | hy | hy | hy | hy | hy | hy <;>
    ((first | rw [if_pos (show t ≤ j + 0 ∧ j ≤ t + 0 by omega)] | rw [if_neg (show ¬ (t ≤ j + 0 ∧ j ≤ t + 0) by omega)])
     (first | rw [if_pos (show t ≤ j + 1 ∧ j ≤ t + 1 by omega)] | rw [if_neg (show ¬ (t ≤ j + 1 ∧ j ≤ t + 1) by omega)])
     (first | rw [if_pos (show t ≤ j + k ∧ j ≤ t + k by omega)] | rw [if_neg (show ¬ (t ≤ j + k ∧ j ≤ t + k) by omega)])
     (first | rw [decide_eq_true (show q_PO k ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) by unfold q_PO; omega)] | rw [decide_eq_false (show ¬ q_PO k ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) by unfold q_PO; omega)])
     (first | rw [if_pos (by decide)] | rw [if_neg (by decide)])
     first | done | omega)

lemma q_cPon (t k : ℕ) (ht : k ≤ t)
    (H : ∀ x y : ℤ, state t x y = decide (q_PL k x y)) : onCount t = 4 * (k : ℤ) + 1 := by
  have e : ∀ i ∈ Finset.range (2 * t + 1), ∀ j ∈ Finset.range (2 * t + 1),
      (if state t ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) = true then (1 : ℤ) else 0) =
        q_wI t 0 i * q_wI t k j + q_wI t k i * q_wI t 0 j - q_wI t 0 i * q_wI t 0 j := by
    intro i _ j _
    rw [H]
    exact q_indPon t k i j
  rw [q_card, Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => e i hi j hj))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [q_dbl t 0 k (by omega) (by omega), q_dbl t k 0 (by omega) (by omega), q_dbl t 0 0 (by omega) (by omega)]
  push_cast
  ring

lemma q_cPoff (t k : ℕ) (ht : k ≤ t)
    (H : ∀ x y : ℤ, state t x y = !decide (q_PL k x y)) : onCount t = (2 * (t : ℤ) + 1) * (2 * (t : ℤ) + 1) - (4 * (k : ℤ) + 1) := by
  have e : ∀ i ∈ Finset.range (2 * t + 1), ∀ j ∈ Finset.range (2 * t + 1),
      (if state t ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) = true then (1 : ℤ) else 0) =
        1 - (q_wI t 0 i * q_wI t k j + q_wI t k i * q_wI t 0 j - q_wI t 0 i * q_wI t 0 j) := by
    intro i _ j _
    rw [H]
    exact q_indPoff t k i j
  rw [q_card, Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => e i hi j hj))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [q_dbl_one, q_dbl t 0 k (by omega) (by omega), q_dbl t k 0 (by omega) (by omega), q_dbl t 0 0 (by omega) (by omega)]
  push_cast
  ring

lemma q_cE (t k : ℕ) (ht : k + 1 ≤ t) (hk : 1 ≤ k)
    (H : ∀ x y : ℤ, state t x y = decide (q_PE (k + 1) x y)) : onCount t = 12 * (k : ℤ) + 1 := by
  have e : ∀ i ∈ Finset.range (2 * t + 1), ∀ j ∈ Finset.range (2 * t + 1),
      (if state t ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) = true then (1 : ℤ) else 0) =
        q_wI t 1 i * q_wI t k j + q_wI t k i * q_wI t 1 j - q_wI t 1 i * q_wI t 1 j
        + q_wI t 0 i * q_wI t (k + 1) j - q_wI t 0 i * q_wI t k j + q_wI t (k + 1) i * q_wI t 0 j - q_wI t k i * q_wI t 0 j := by
    intro i _ j _
    rw [H]
    exact q_indE t k i j hk
  rw [q_card, Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => e i hi j hj))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [q_dbl t 1 k (by omega) (by omega), q_dbl t k 1 (by omega) (by omega), q_dbl t 1 1 (by omega) (by omega), q_dbl t 0 (k + 1) (by omega) (by omega), q_dbl t 0 k (by omega) (by omega), q_dbl t (k + 1) 0 (by omega) (by omega), q_dbl t k 0 (by omega) (by omega)]
  push_cast
  ring

lemma q_cO (t k : ℕ) (ht : k + 1 ≤ t) (hk : 3 ≤ k)
    (H : ∀ x y : ℤ, state t x y = !decide (q_PO k x y)) : onCount t = (2 * (t : ℤ) + 1) * (2 * (t : ℤ) + 1) - (4 * (k : ℤ) + 5) := by
  have e : ∀ i ∈ Finset.range (2 * t + 1), ∀ j ∈ Finset.range (2 * t + 1),
      (if state t ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) = true then (1 : ℤ) else 0) =
        1 - (q_wI t 0 i * q_wI t k j + q_wI t k i * q_wI t 0 j + q_wI t 1 i * q_wI t 1 j
        - q_wI t 0 i * q_wI t 1 j - q_wI t 1 i * q_wI t 0 j) := by
    intro i _ j _
    rw [H]
    exact q_indO t k i j hk
  rw [q_card, Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => e i hi j hj))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [q_dbl_one, q_dbl t 0 k (by omega) (by omega), q_dbl t k 0 (by omega) (by omega), q_dbl t 1 1 (by omega) (by omega), q_dbl t 0 1 (by omega) (by omega), q_dbl t 1 0 (by omega) (by omega)]
  push_cast
  ring

/-- Even stages from 4 on. -/
lemma q_cntE (n : ℕ) (hn : 4 ≤ n) (he : n % 2 = 0) : onCount n = 6 * (n : ℤ) - 11 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * (k + 1) := ⟨n / 2 - 1, by omega⟩
  rw [q_cE (2 * (k + 1)) k (by omega) (by omega) (q_rows (k + 1)).1]
  push_cast
  ring

/-- Odd stages from 7 on. -/
lemma q_cntO (n : ℕ) (hn : 7 ≤ n) (ho : n % 2 = 1) : onCount n = 4 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rw [q_cO (2 * k + 1) k (by omega) (by omega) (q_rows k).2]
  push_cast
  ring

lemma q_c0 : onCount 0 = 1 := by
  have h := q_cPon 0 0 (by norm_num) (by
    intro x y
    rw [(q_rows 0).1, decide_eq_decide]
    exact q_PE_small 0 (by norm_num) x y)
  rw [h]
  norm_num
lemma q_c1 : onCount 1 = 8 := by
  have h := q_cPoff 1 0 (by norm_num) (by
    intro x y
    rw [(q_rows 0).2, decide_eq_decide.mpr (q_PO_small 0 (by norm_num) x y)])
  rw [h]
  norm_num
lemma q_c2 : onCount 2 = 5 := by
  have h := q_cPon 2 1 (by norm_num) (by
    intro x y
    rw [(q_rows 1).1, decide_eq_decide]
    exact q_PE_small 1 (by norm_num) x y)
  rw [h]
  norm_num
lemma q_c3 : onCount 3 = 44 := by
  have h := q_cPoff 3 1 (by norm_num) (by
    intro x y
    rw [(q_rows 1).2, decide_eq_decide.mpr (q_PO_small 1 (by norm_num) x y)])
  rw [h]
  norm_num
lemma q_c4 : onCount 4 = 13 := by
  rw [q_cntE 4 (by norm_num) (by norm_num)]
  norm_num
lemma q_c5 : onCount 5 = 112 := by
  have h := q_cPoff 5 2 (by norm_num) (by
    intro x y
    rw [(q_rows 2).2, decide_eq_decide.mpr (q_PO_small 2 (by norm_num) x y)])
  rw [h]
  norm_num
lemma q_c6 : onCount 6 = 25 := by
  rw [q_cntE 6 (by norm_num) (by norm_num)]
  norm_num
lemma q_c7 : onCount 7 = 208 := by
  rw [q_cntO 7 (by norm_num) (by norm_num)]
  norm_num
lemma q_c8 : onCount 8 = 37 := by
  rw [q_cntE 8 (by norm_num) (by norm_num)]
  norm_num
lemma q_c9 : onCount 9 = 340 := by
  rw [q_cntO 9 (by norm_num) (by norm_num)]
  norm_num
lemma q_c10 : onCount 10 = 49 := by
  rw [q_cntE 10 (by norm_num) (by norm_num)]
  norm_num
lemma q_c11 : onCount 11 = 504 := by
  rw [q_cntO 11 (by norm_num) (by norm_num)]
  norm_num
lemma q_c12 : onCount 12 = 61 := by
  rw [q_cntE 12 (by norm_num) (by norm_num)]
  norm_num

lemma q_v0 : a 0 = 7 := by
  unfold a
  rw [q_c1, q_c0]
  norm_num
lemma q_v1 : a 1 = -3 := by
  unfold a
  rw [q_c2, q_c1]
  norm_num
lemma q_v2 : a 2 = 39 := by
  unfold a
  rw [q_c3, q_c2]
  norm_num
lemma q_v3 : a 3 = -31 := by
  unfold a
  rw [q_c4, q_c3]
  norm_num
lemma q_v4 : a 4 = 99 := by
  unfold a
  rw [q_c5, q_c4]
  norm_num
lemma q_v5 : a 5 = -87 := by
  unfold a
  rw [q_c6, q_c5]
  norm_num
lemma q_v6 : a 6 = 183 := by
  unfold a
  rw [q_c7, q_c6]
  norm_num
lemma q_v7 : a 7 = -171 := by
  unfold a
  rw [q_c8, q_c7]
  norm_num
lemma q_v8 : a 8 = 303 := by
  unfold a
  rw [q_c9, q_c8]
  norm_num
lemma q_v9 : a 9 = -291 := by
  unfold a
  rw [q_c10, q_c9]
  norm_num
lemma q_v10 : a 10 = 455 := by
  unfold a
  rw [q_c11, q_c10]
  norm_num

lemma q_aE (n : ℕ) (hn : 5 < n) (he : n % 2 = 0) : a n = 4 * (n : ℤ) ^ 2 + 4 * (n : ℤ) + 15 := by
  unfold a
  rw [q_cntO (n + 1) (by omega) (by omega), q_cntE n (by omega) he]
  push_cast
  ring

lemma q_aO (n : ℕ) (hn : 5 < n) (ho : n % 2 = 1) : a n = (-4) * (n : ℤ) ^ 2 + 4 * (n : ℤ) - 3 := by
  unfold a
  rw [q_cntE (n + 1) (by omega) (by omega), q_cntO n (by omega) ho]
  push_cast
  ring

lemma q_rec5 (m : ℕ) : a (m + 11) = (-a (m + 10)) + 2 * a (m + 9) + 2 * a (m + 8) - a (m + 7) - a (m + 6) := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [q_aO (m + 11) (by omega) (by omega), q_aE (m + 10) (by omega) (by omega), q_aO (m + 9) (by omega) (by omega), q_aE (m + 8) (by omega) (by omega), q_aO (m + 7) (by omega) (by omega), q_aE (m + 6) (by omega) (by omega)]
    push_cast
    ring
  · rw [q_aE (m + 11) (by omega) (by omega), q_aO (m + 10) (by omega) (by omega), q_aE (m + 9) (by omega) (by omega), q_aO (m + 8) (by omega) (by omega), q_aE (m + 7) (by omega) (by omega), q_aO (m + 6) (by omega) (by omega)]
    push_cast
    ring

end A272567Corrected

open OMA.S_oeis_a272567 A272567Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a272567.main := by
  refine ⟨?_, q_aE, q_aO, ?_, ?_⟩
  · intro n hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [q_aE n hn h, Even.neg_one_pow (Nat.even_iff.mpr h)]
      ring
    · rw [q_aO n hn h, Odd.neg_one_pow (Nat.odd_iff.mpr h)]
      ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    have e1 : m + 11 - 1 = m + 10 := by omega
    have e2 : m + 11 - 2 = m + 9 := by omega
    have e3 : m + 11 - 3 = m + 8 := by omega
    have e4 : m + 11 - 4 = m + 7 := by omega
    have e5 : m + 11 - 5 = m + 6 := by omega
    rw [e1, e2, e3, e4, e5]
    exact q_rec5 m
  · have el : ∀ S : PowerSeries ℤ, S * ((1 - X) ^ 2 * (1 + X) ^ 3 : PowerSeries ℤ) =
        C (1 : ℤ) * (S * X ^ 0) + C (1 : ℤ) * (S * X ^ 1) + C (-2 : ℤ) * (S * X ^ 2) + C (-2 : ℤ) * (S * X ^ 3) + C (1 : ℤ) * (S * X ^ 4) + C (1 : ℤ) * (S * X ^ 5) := by
      intro S
      simp only [map_neg, map_one, map_ofNat]
      ring
    have er : (7 + 4 * X + 22 * X ^ 2 + 3 * X ^ 4 - 4 * X ^ 6 - 4 * X ^ 7 + 8 * X ^ 8 - 4 * X ^ 10 : PowerSeries ℤ) =
        C (7 : ℤ) * X ^ 0 + C (4 : ℤ) * X ^ 1 + C (22 : ℤ) * X ^ 2 + C (3 : ℤ) * X ^ 4 + C (-4 : ℤ) * X ^ 6 + C (-4 : ℤ) * X ^ 7 + C (8 : ℤ) * X ^ 8 + C (-4 : ℤ) * X ^ 10 := by
      simp only [map_neg, map_one, map_ofNat]
      ring
    rw [el, er]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
    rcases Nat.lt_or_ge n 11 with h | h
    · interval_cases n <;> norm_num [q_v0, q_v1, q_v2, q_v3, q_v4, q_v5, q_v6, q_v7, q_v8, q_v9, q_v10]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
      have e1 : m + 11 - 1 = m + 10 := by omega
      have e2 : m + 11 - 2 = m + 9 := by omega
      have e3 : m + 11 - 3 = m + 8 := by omega
      have e4 : m + 11 - 4 = m + 7 := by omega
      have e5 : m + 11 - 5 = m + 6 := by omega
      have e6 : m + 11 - 6 = m + 5 := by omega
      have e7 : m + 11 - 7 = m + 4 := by omega
      have e8 : m + 11 - 8 = m + 3 := by omega
      have e10 : m + 11 - 10 = m + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7, e8, e10]
      have hr := q_rec5 m
      norm_num [coeff_C]
      linarith

