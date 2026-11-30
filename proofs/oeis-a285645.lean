import OMAStatements.S_oeis_a285645

import Mathlib

/-!
# OEIS A285645 (2D Rule 65, diagonal from the corner to the origin, base 2)

Rows 1 to 6 are computed directly (`st1`, ..., `st6`). From row 6 on the pattern is a growing
cross (`rows`, with the steps `stepEO`, `stepOE` for every `k ≥ 3`): `PE k` describes the ON cells of
row `2k` and `PO k` the OFF cells of row `2k + 1`. On the diagonal exactly the three cells with
`|c| ≤ 1` differ from the background (`dN_even`, `dN_odd`); `dN` is the digit sum in the natural
numbers (`a_eq`).
-/

namespace A285645Corrected
open OMA.S_oeis_a285645 PowerSeries

/-- The local rule: bit `c + 2 s` of 65, where `s` is the number of ON neighbours. -/
def nx (c l r d u : Bool) : Bool :=
  Nat.testBit 65 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma state_succ (n : ℕ) (x y : ℤ) : state 65 (n + 1) x y =
    nx (state 65 n x y) (state 65 n (x - 1) y) (state 65 n (x + 1) y) (state 65 n x (y - 1))
      (state 65 n x (y + 1)) := rfl

/-- Row 0: ON exactly at (0, 0). -/
def s0 (x y : ℤ) : Bool := decide (x = 0 ∧ y = 0)
/-- Row 1: all cells ON except (-1, 0), (0, -1), (0, 0), (0, 1), (1, 0). -/
def s1 (x y : ℤ) : Bool := decide (¬ ((x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))
/-- Row 2: ON exactly at (-1, 0), (0, -1), (0, 0), (0, 1), (1, 0). -/
def s2 (x y : ℤ) : Bool := decide ((x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))
/-- Row 3: all cells ON except (-2, 0), (-1, -1), (-1, 0), (-1, 1), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (2, 0). -/
def s3 (x y : ℤ) : Bool := decide (¬ ((x = -2 ∧ y = 0) ∨ (x = -1 ∧ y = -1) ∨ (x = -1 ∧ y = 0) ∨ (x = -1 ∧ y = 1) ∨ (x = 0 ∧ y = -2) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = -1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 0)))
/-- Row 4: ON exactly at (-2, 0), (-1, 0), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (1, 0), (2, 0). -/
def s4 (x y : ℤ) : Bool := decide ((x = -2 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = -2) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 0))
/-- Row 5: all cells ON except (-3, 0), (-2, -1), (-2, 0), (-2, 1), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (0, -3), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (0, 3), (1, -2), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 0), (2, 1), (3, 0). -/
def s5 (x y : ℤ) : Bool := decide (¬ ((x = -3 ∧ y = 0) ∨ (x = -2 ∧ y = -1) ∨ (x = -2 ∧ y = 0) ∨ (x = -2 ∧ y = 1) ∨ (x = -1 ∧ y = -2) ∨ (x = -1 ∧ y = -1) ∨ (x = -1 ∧ y = 0) ∨ (x = -1 ∧ y = 1) ∨ (x = -1 ∧ y = 2) ∨ (x = 0 ∧ y = -3) ∨ (x = 0 ∧ y = -2) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = -2) ∨ (x = 1 ∧ y = -1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = -1) ∨ (x = 2 ∧ y = 0) ∨ (x = 2 ∧ y = 1) ∨ (x = 3 ∧ y = 0)))
/-- Row 6: ON exactly at (-3, 0), (-2, 0), (-1, -1), (-1, 0), (-1, 1), (0, -3), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (0, 3), (1, -1), (1, 0), (1, 1), (2, 0), (3, 0). -/
def s6 (x y : ℤ) : Bool := decide ((x = -3 ∧ y = 0) ∨ (x = -2 ∧ y = 0) ∨ (x = -1 ∧ y = -1) ∨ (x = -1 ∧ y = 0) ∨ (x = -1 ∧ y = 1) ∨ (x = 0 ∧ y = -3) ∨ (x = 0 ∧ y = -2) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = -1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 0) ∨ (x = 3 ∧ y = 0))

lemma far_s0 (x y : ℤ) (h : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) : s0 x y = false :=
  decide_eq_false (by omega)

lemma far_s1 (x y : ℤ) (h : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) : s1 x y = true :=
  decide_eq_true (by omega)

lemma far_s2 (x y : ℤ) (h : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) : s2 x y = false :=
  decide_eq_false (by omega)

lemma far_s3 (x y : ℤ) (h : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) : s3 x y = true :=
  decide_eq_true (by omega)

lemma far_s4 (x y : ℤ) (h : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) : s4 x y = false :=
  decide_eq_false (by omega)

lemma far_s5 (x y : ℤ) (h : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) : s5 x y = true :=
  decide_eq_true (by omega)

lemma far_s6 (x y : ℤ) (h : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) : s6 x y = false :=
  decide_eq_false (by omega)

lemma step_s0_s1 (x y : ℤ) :
    nx (s0 x y) (s0 (x - 1) y) (s0 (x + 1) y) (s0 x (y - 1)) (s0 x (y + 1)) = s1 x y := by
  rcases (by omega : (x ≤ -5 ∨ 5 ≤ x ∨ y ≤ -5 ∨ 5 ≤ y) ∨
      (-4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s0 x y (by omega), far_s0 (x - 1) y (by omega), far_s0 (x + 1) y (by omega),
      far_s0 x (y - 1) (by omega), far_s0 x (y + 1) (by omega), far_s1 x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma step_s1_s2 (x y : ℤ) :
    nx (s1 x y) (s1 (x - 1) y) (s1 (x + 1) y) (s1 x (y - 1)) (s1 x (y + 1)) = s2 x y := by
  rcases (by omega : (x ≤ -5 ∨ 5 ≤ x ∨ y ≤ -5 ∨ 5 ≤ y) ∨
      (-4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s1 x y (by omega), far_s1 (x - 1) y (by omega), far_s1 (x + 1) y (by omega),
      far_s1 x (y - 1) (by omega), far_s1 x (y + 1) (by omega), far_s2 x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma step_s2_s3 (x y : ℤ) :
    nx (s2 x y) (s2 (x - 1) y) (s2 (x + 1) y) (s2 x (y - 1)) (s2 x (y + 1)) = s3 x y := by
  rcases (by omega : (x ≤ -5 ∨ 5 ≤ x ∨ y ≤ -5 ∨ 5 ≤ y) ∨
      (-4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s2 x y (by omega), far_s2 (x - 1) y (by omega), far_s2 (x + 1) y (by omega),
      far_s2 x (y - 1) (by omega), far_s2 x (y + 1) (by omega), far_s3 x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma step_s3_s4 (x y : ℤ) :
    nx (s3 x y) (s3 (x - 1) y) (s3 (x + 1) y) (s3 x (y - 1)) (s3 x (y + 1)) = s4 x y := by
  rcases (by omega : (x ≤ -5 ∨ 5 ≤ x ∨ y ≤ -5 ∨ 5 ≤ y) ∨
      (-4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s3 x y (by omega), far_s3 (x - 1) y (by omega), far_s3 (x + 1) y (by omega),
      far_s3 x (y - 1) (by omega), far_s3 x (y + 1) (by omega), far_s4 x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma step_s4_s5 (x y : ℤ) :
    nx (s4 x y) (s4 (x - 1) y) (s4 (x + 1) y) (s4 x (y - 1)) (s4 x (y + 1)) = s5 x y := by
  rcases (by omega : (x ≤ -5 ∨ 5 ≤ x ∨ y ≤ -5 ∨ 5 ≤ y) ∨
      (-4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s4 x y (by omega), far_s4 (x - 1) y (by omega), far_s4 (x + 1) y (by omega),
      far_s4 x (y - 1) (by omega), far_s4 x (y + 1) (by omega), far_s5 x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma step_s5_s6 (x y : ℤ) :
    nx (s5 x y) (s5 (x - 1) y) (s5 (x + 1) y) (s5 x (y - 1)) (s5 x (y + 1)) = s6 x y := by
  rcases (by omega : (x ≤ -5 ∨ 5 ≤ x ∨ y ≤ -5 ∨ 5 ≤ y) ∨
      (-4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s5 x y (by omega), far_s5 (x - 1) y (by omega), far_s5 (x + 1) y (by omega),
      far_s5 x (y - 1) (by omega), far_s5 x (y + 1) (by omega), far_s6 x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma st0 : state 65 0 = s0 := by
  funext x y
  rfl

lemma st1 : state 65 1 = s1 := by
  funext x y
  rw [state_succ, st0]
  exact step_s0_s1 x y

lemma st2 : state 65 2 = s2 := by
  funext x y
  rw [state_succ, st1]
  exact step_s1_s2 x y

lemma st3 : state 65 3 = s3 := by
  funext x y
  rw [state_succ, st2]
  exact step_s2_s3 x y

lemma st4 : state 65 4 = s4 := by
  funext x y
  rw [state_succ, st3]
  exact step_s3_s4 x y

lemma st5 : state 65 5 = s5 := by
  funext x y
  rw [state_succ, st4]
  exact step_s4_s5 x y

lemma st6 : state 65 6 = s6 := by
  funext x y
  rw [state_succ, st5]
  exact step_s5_s6 x y

/-- Even rows `2k`, `k ≥ 3`: the ON cells form a cross with arms of length `k` and a 3 × 3 centre. -/
def PE (k x y : ℤ) : Prop :=
  (x = 0 ∧ -k ≤ y ∧ y ≤ k) ∨ (y = 0 ∧ -k ≤ x ∧ x ≤ k) ∨ (-1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1)
/-- Odd rows `2k + 1`, `k ≥ 3`: the OFF cells form a thick cross. -/
def PO (k x y : ℤ) : Prop :=
  (-1 ≤ x ∧ x ≤ 1 ∧ -k ≤ y ∧ y ≤ k) ∨ (-1 ≤ y ∧ y ≤ 1 ∧ -k ≤ x ∧ x ≤ k) ∨
    (x = 0 ∧ -k - 1 ≤ y ∧ y ≤ k + 1) ∨ (y = 0 ∧ -k - 1 ≤ x ∧ x ≤ k + 1)
instance (k x y : ℤ) : Decidable (PE k x y) := by unfold PE; infer_instance
instance (k x y : ℤ) : Decidable (PO k x y) := by unfold PO; infer_instance
def sE (k x y : ℤ) : Bool := decide (PE k x y)
def sO (k x y : ℤ) : Bool := decide (¬ PO k x y)

lemma stepEO (k x y : ℤ) (hk : 3 ≤ k) :
    nx (sE k x y) (sE k (x - 1) y) (sE k (x + 1) y) (sE k x (y - 1))
      (sE k x (y + 1)) = sO k x y := by
  unfold sE sO
  have hx : x ≤ -k - 3 ∨ x = -k - 2 ∨ x = -k - 1 ∨ x = -k ∨ (-k < x ∧ x ≤ -3) ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x < k) ∨ x = k ∨ x = k + 1 ∨ x = k + 2 ∨ k + 3 ≤ x := by omega
  have hy : y ≤ -k - 3 ∨ y = -k - 2 ∨ y = -k - 1 ∨ y = -k ∨ (-k < y ∧ y ≤ -3) ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ (3 ≤ y ∧ y < k) ∨ y = k ∨ y = k + 1 ∨ y = k + 2 ∨ k + 3 ≤ y := by omega
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
  first
    | (exfalso; omega)
    | ((first | rw [decide_eq_true (show PE k x y by unfold PE; omega)] | rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega)])
       (first | rw [decide_eq_true (show PE k (x - 1) y by unfold PE; omega)] | rw [decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega)])
       (first | rw [decide_eq_true (show PE k (x + 1) y by unfold PE; omega)] | rw [decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega)])
       (first | rw [decide_eq_true (show PE k x (y - 1) by unfold PE; omega)] | rw [decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega)])
       (first | rw [decide_eq_true (show PE k x (y + 1) by unfold PE; omega)] | rw [decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega)])
       (first | rw [decide_eq_true (show ¬ PO k x y by unfold PO; omega)] | rw [decide_eq_false (show ¬ ¬ PO k x y by unfold PO; omega)])
       decide)

lemma stepOE (k x y : ℤ) (hk : 3 ≤ k) :
    nx (sO k x y) (sO k (x - 1) y) (sO k (x + 1) y) (sO k x (y - 1))
      (sO k x (y + 1)) = sE (k + 1) x y := by
  unfold sO sE
  have hx : x ≤ -k - 3 ∨ x = -k - 2 ∨ x = -k - 1 ∨ x = -k ∨ (-k < x ∧ x ≤ -3) ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x < k) ∨ x = k ∨ x = k + 1 ∨ x = k + 2 ∨ k + 3 ≤ x := by omega
  have hy : y ≤ -k - 3 ∨ y = -k - 2 ∨ y = -k - 1 ∨ y = -k ∨ (-k < y ∧ y ≤ -3) ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ (3 ≤ y ∧ y < k) ∨ y = k ∨ y = k + 1 ∨ y = k + 2 ∨ k + 3 ≤ y := by omega
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
  first
    | (exfalso; omega)
    | ((first | rw [decide_eq_true (show ¬ PO k x y by unfold PO; omega)] | rw [decide_eq_false (show ¬ ¬ PO k x y by unfold PO; omega)])
       (first | rw [decide_eq_true (show ¬ PO k (x - 1) y by unfold PO; omega)] | rw [decide_eq_false (show ¬ ¬ PO k (x - 1) y by unfold PO; omega)])
       (first | rw [decide_eq_true (show ¬ PO k (x + 1) y by unfold PO; omega)] | rw [decide_eq_false (show ¬ ¬ PO k (x + 1) y by unfold PO; omega)])
       (first | rw [decide_eq_true (show ¬ PO k x (y - 1) by unfold PO; omega)] | rw [decide_eq_false (show ¬ ¬ PO k x (y - 1) by unfold PO; omega)])
       (first | rw [decide_eq_true (show ¬ PO k x (y + 1) by unfold PO; omega)] | rw [decide_eq_false (show ¬ ¬ PO k x (y + 1) by unfold PO; omega)])
       (first | rw [decide_eq_true (show PE (k + 1) x y by unfold PE; omega)] | rw [decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)])
       decide)

lemma s6_eq (x y : ℤ) : s6 x y = sE 3 x y := by
  rcases (by omega : (x ≤ -5 ∨ 5 ≤ x ∨ y ≤ -5 ∨ 5 ≤ y) ∨
      (-4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s6 x y (by omega)]
    exact (decide_eq_false (by unfold PE; omega)).symm
  · interval_cases x <;> interval_cases y <;> decide

/-- From row 6 on: the cross grows by one cell every two rows. -/
lemma rows (j : ℕ) : (∀ x y : ℤ, state 65 (2 * j + 6) x y = sE ((j : ℤ) + 3) x y) ∧
    (∀ x y : ℤ, state 65 (2 * j + 6 + 1) x y = sO ((j : ℤ) + 3) x y) := by
  induction j with
  | zero =>
    have hE : ∀ x y : ℤ, state 65 (2 * 0 + 6) x y = sE (((0 : ℕ) : ℤ) + 3) x y := by
      intro x y
      show state 65 6 x y = _
      rw [st6, s6_eq]
      norm_num
    refine ⟨hE, ?_⟩
    intro x y
    rw [state_succ, hE, hE, hE, hE, hE]
    exact stepEO _ x y (by norm_num)
  | succ j ih =>
    have hE : ∀ x y : ℤ, state 65 (2 * (j + 1) + 6) x y = sE (((j + 1 : ℕ) : ℤ) + 3) x y := by
      intro x y
      have e : 2 * (j + 1) + 6 = (2 * j + 6 + 1) + 1 := by ring
      rw [e, state_succ, ih.2, ih.2, ih.2, ih.2, ih.2]
      have e2 : ((j + 1 : ℕ) : ℤ) + 3 = ((j : ℤ) + 3) + 1 := by push_cast; ring
      rw [e2]
      exact stepOE _ x y (by omega)
    refine ⟨hE, ?_⟩
    intro x y
    rw [state_succ, hE, hE, hE, hE, hE]
    exact stepEO _ x y (by push_cast; omega)

lemma geo (N : ℕ) : ∑ k ∈ Finset.range N, 2 ^ k + 1 = 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma geo_rev (n : ℕ) : ∑ i ∈ Finset.range (n + 1), 2 ^ (n - i) + 1 = 2 ^ (n + 1) := by
  have h : ∑ i ∈ Finset.range (n + 1), 2 ^ (n - i) = ∑ k ∈ Finset.range (n + 1), 2 ^ k := by
    rw [← Finset.sum_range_reflect (fun k => 2 ^ k) (n + 1)]
    rfl
  rw [h]
  exact geo (n + 1)

/-- A digit string with a single 1, at place `c`. -/
lemma only_on (n c : ℕ) (hc : c ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (if i = c then 2 ^ (n - i) else 0) = 2 ^ (n - c) := by
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]

/-- A digit string with exactly two 1s, at the places `c` and `d`. -/
lemma two_on (n c d : ℕ) (hc : c ≤ n) (hd : d ≤ n) (hcd : c ≠ d) :
    ∑ i ∈ Finset.range (n + 1), (if i = c ∨ i = d then 2 ^ (n - i) else 0) =
      2 ^ (n - c) + 2 ^ (n - d) := by
  have h : ∀ i ∈ Finset.range (n + 1), (if i = c ∨ i = d then 2 ^ (n - i) else 0) =
      (if i = c then 2 ^ (n - i) else 0) + (if i = d then 2 ^ (n - i) else 0) := by
    intro i _
    by_cases h1 : i = c
    · have h2 : ¬ i = d := fun hh => hcd (h1.symm.trans hh)
      rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, add_zero]
    · by_cases h2 : i = d
      · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, zero_add]
      · rw [if_neg (by tauto), if_neg h1, if_neg h2]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, only_on n c hc, only_on n d hd]

/-- A digit string of 1s with a single 0, at place `c`. -/
lemma all_but (n c : ℕ) (hc : c ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (if i = c then 0 else 2 ^ (n - i)) + 2 ^ (n - c) + 1 =
      2 ^ (n + 1) := by
  have h : ∑ i ∈ Finset.range (n + 1), (if i = c then 0 else 2 ^ (n - i)) +
      ∑ i ∈ Finset.range (n + 1), (if i = c then 2 ^ (n - i) else 0) =
      ∑ i ∈ Finset.range (n + 1), 2 ^ (n - i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [only_on n c hc] at h
  have h2 := geo_rev n
  omega

/-- A digit string of 1s with exactly two 0s, at the places `c` and `d`. -/
lemma all_but_two (n c d : ℕ) (hc : c ≤ n) (hd : d ≤ n) (hcd : c ≠ d) :
    ∑ i ∈ Finset.range (n + 1), (if i = c ∨ i = d then 0 else 2 ^ (n - i)) +
      2 ^ (n - c) + 2 ^ (n - d) + 1 = 2 ^ (n + 1) := by
  have h : ∑ i ∈ Finset.range (n + 1), (if i = c ∨ i = d then 0 else 2 ^ (n - i)) +
      ∑ i ∈ Finset.range (n + 1), (if i = c ∨ i = d then 2 ^ (n - i) else 0) =
      ∑ i ∈ Finset.range (n + 1), 2 ^ (n - i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [two_on n c d hc hd hcd] at h
  have h2 := geo_rev n
  omega

/-- The same digit sum in the natural numbers. -/
def dN (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state 65 n ((i : ℤ) - n) ((i : ℤ) - n)).toNat * 2 ^ (n - i)

lemma a_eq (n : ℕ) : a n = (dN n : ℤ) := by
  unfold a digits dN
  push_cast
  rfl

/-- Even rows from row 6 on: on the diagonal exactly the cells with `|c| ≤ 1` are ON. -/
lemma dN_even (j : ℕ) : dN (2 * j + 6) = 3 := by
  unfold dN
  have e : ∀ i ∈ Finset.range (2 * j + 6 + 1),
      (state 65 (2 * j + 6) ((i : ℤ) - ((2 * j + 6 : ℕ) : ℤ)) ((i : ℤ) - ((2 * j + 6 : ℕ) : ℤ))).toNat * 2 ^ (2 * j + 6 - i) = (if i = 2 * j + 6 ∨ i = 2 * j + 6 - 1 then 2 ^ (2 * j + 6 - i) else 0) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [(rows j).1 _ _]
    have hd : sE ((j : ℤ) + 3) ((i : ℤ) - ((2 * j + 6 : ℕ) : ℤ)) ((i : ℤ) - ((2 * j + 6 : ℕ) : ℤ)) = decide (i = 2 * j + 6 ∨ i = 2 * j + 6 - 1) := by
      unfold sE
      rw [decide_eq_decide]
      unfold PE
      omega
    rw [hd]
    by_cases hc : i = 2 * j + 6 ∨ i = 2 * j + 6 - 1
    · rw [if_pos hc, decide_eq_true hc]
      simp
    · rw [if_neg hc, decide_eq_false hc]
      simp
  rw [Finset.sum_congr rfl e, two_on _ _ _ le_rfl (by omega) (by omega)]
  have x1 : 2 * j + 6 - (2 * j + 6) = 0 := by omega
  have x2 : 2 * j + 6 - (2 * j + 6 - 1) = 1 := by omega
  rw [x1, x2]
  norm_num

/-- Odd rows from row 7 on: on the diagonal exactly the cells with `|c| ≤ 1` are OFF. -/
lemma dN_odd (j : ℕ) : dN (2 * j + 6 + 1) + 4 = 2 ^ (2 * j + 6 + 1 + 1) := by
  unfold dN
  have e : ∀ i ∈ Finset.range (2 * j + 6 + 1 + 1),
      (state 65 (2 * j + 6 + 1) ((i : ℤ) - ((2 * j + 6 + 1 : ℕ) : ℤ)) ((i : ℤ) - ((2 * j + 6 + 1 : ℕ) : ℤ))).toNat * 2 ^ (2 * j + 6 + 1 - i) = (if i = 2 * j + 6 + 1 ∨ i = 2 * j + 6 + 1 - 1 then 0 else 2 ^ (2 * j + 6 + 1 - i)) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [(rows j).2 _ _]
    have hd : sO ((j : ℤ) + 3) ((i : ℤ) - ((2 * j + 6 + 1 : ℕ) : ℤ)) ((i : ℤ) - ((2 * j + 6 + 1 : ℕ) : ℤ)) = decide (¬ (i = 2 * j + 6 + 1 ∨ i = 2 * j + 6 + 1 - 1)) := by
      unfold sO
      rw [decide_eq_decide]
      unfold PO
      omega
    rw [hd]
    by_cases hc : i = 2 * j + 6 + 1 ∨ i = 2 * j + 6 + 1 - 1
    · rw [if_pos hc, decide_eq_false (not_not.mpr hc)]
      simp
    · rw [if_neg hc, decide_eq_true hc]
      simp
  rw [Finset.sum_congr rfl e]
  have h := all_but_two (2 * j + 6 + 1) (2 * j + 6 + 1) (2 * j + 6 + 1 - 1) le_rfl (by omega) (by omega)
  have x1 : 2 * j + 6 + 1 - (2 * j + 6 + 1) = 0 := by omega
  have x2 : 2 * j + 6 + 1 - (2 * j + 6 + 1 - 1) = 1 := by omega
  rw [x1, x2] at h
  omega

lemma d0 : dN 0 = 1 := by decide
lemma d1 : dN 1 = 2 := by
  unfold dN
  rw [st1]
  decide
lemma d2 : dN 2 = 1 := by
  unfold dN
  rw [st2]
  decide
lemma d3 : dN 3 = 12 := by
  unfold dN
  rw [st3]
  decide
lemma d4 : dN 4 = 1 := by
  unfold dN
  rw [st4]
  decide
lemma d5 : dN 5 = 60 := by
  unfold dN
  rw [st5]
  decide
lemma d6 : dN 6 = 3 := by
  have h := dN_even 0
  norm_num at h
  exact h
lemma d7 : dN 7 = 252 := by
  have h := dN_odd 0
  norm_num at h
  omega
lemma d8 : dN 8 = 3 := by
  have h := dN_even 1
  norm_num at h
  exact h

/-- The odd rows from row 5 on. -/
lemma dN_odd' (j : ℕ) : dN (2 * j + 5) + 4 = 2 ^ (2 * j + 5 + 1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · show dN (5) + 4 = 2 ^ (5 + 1)
    rw [d5]
    norm_num
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h := dN_odd i
    have e : 2 * (i + 1) + 5 = 2 * i + 6 + 1 := by ring
    rw [e]
    exact h

lemma a0 : a 0 = 1 := by
  rw [a_eq, d0]
  norm_num
lemma a1 : a 1 = 2 := by
  rw [a_eq, d1]
  norm_num
lemma a2 : a 2 = 1 := by
  rw [a_eq, d2]
  norm_num
lemma a3 : a 3 = 12 := by
  rw [a_eq, d3]
  norm_num
lemma a4 : a 4 = 1 := by
  rw [a_eq, d4]
  norm_num
lemma a5 : a 5 = 60 := by
  rw [a_eq, d5]
  norm_num
lemma a6 : a 6 = 3 := by
  rw [a_eq, d6]
  norm_num
lemma a7 : a 7 = 252 := by
  rw [a_eq, d7]
  norm_num
lemma a8 : a 8 = 3 := by
  rw [a_eq, d8]
  norm_num

lemma rec_big (m : ℕ) : a (m + 9) = 5 * a (m + 7) - 4 * a (m + 5) := by
  rw [a_eq, a_eq, a_eq]
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · have h1 : dN (2 * (i + 2) + 5) + 4 = 2 ^ (2 * (i + 2) + 5 + 1) := dN_odd' (i + 2)
    have h2 : dN (2 * (i + 1) + 5) + 4 = 2 ^ (2 * (i + 1) + 5 + 1) := dN_odd' (i + 1)
    have h3 : dN (2 * i + 5) + 4 = 2 ^ (2 * i + 5 + 1) := dN_odd' i
    have z1 : 2 * i + 9 = 2 * (i + 2) + 5 := by ring
    have z2 : 2 * i + 7 = 2 * (i + 1) + 5 := by ring
    rw [z1, z2]
    have e1 : (2 : ℕ) ^ (2 * (i + 2) + 5 + 1) = 16 * 2 ^ (2 * i + 5 + 1) := by ring
    have e2 : (2 : ℕ) ^ (2 * (i + 1) + 5 + 1) = 4 * 2 ^ (2 * i + 5 + 1) := by ring
    rw [e1] at h1
    rw [e2] at h2
    omega
  · have h1 : dN (2 * (i + 2) + 6) = 3 := dN_even (i + 2)
    have h2 : dN (2 * (i + 1) + 6) = 3 := dN_even (i + 1)
    have h3 : dN (2 * i + 6) = 3 := dN_even i
    have z1 : 2 * i + 1 + 9 = 2 * (i + 2) + 6 := by ring
    have z2 : 2 * i + 1 + 7 = 2 * (i + 1) + 6 := by ring
    have z3 : 2 * i + 1 + 5 = 2 * i + 6 := by ring
    rw [z1, z2, z3]
    rw [h1, h2, h3]
    norm_num

end A285645Corrected

open OMA.S_oeis_a285645 A285645Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a285645.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) : ℤ⟦X⟧) =
        1 - C 5 * X ^ 2 + C 4 * X ^ 4 := by
      rw [← hC 5, ← hC 4]
      ring
    have h2 : (1 + 2 * X - 4 * X ^ 2 + 2 * X ^ 3 + 8 * X ^ 5 + 2 * X ^ 6 - 8 * X ^ 8 : ℤ⟦X⟧) =
        1 + C 2 * X ^ 1 - C 4 * X ^ 2 + C 2 * X ^ 3 + C 8 * X ^ 5 + C 2 * X ^ 6 - C 8 * X ^ 8 := by
      rw [← hC 2, ← hC 4, ← hC 8]
      ring
    rw [h1, h2, mul_add, mul_sub, mul_one,
      mul_left_comm (mk a) (C 5) (X ^ 2), mul_left_comm (mk a) (C 4) (X ^ 4)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
      coeff_mk]
    rcases Nat.lt_or_ge n 9 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5, a6, a7, a8]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
      have e1 : m + 9 - 2 = m + 7 := by omega
      have e2 : m + 9 - 4 = m + 5 := by omega
      simp only [e1, e2]
      have hr := rec_big m
      simp
      linarith
  · intro n hn he
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 6 := ⟨(n - 6) / 2, by omega⟩
    rw [a_eq, dN_even]
    first
      | (push_cast; ring)
      | push_cast
  · intro n hn ho
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 5 := ⟨(n - 5) / 2, by omega⟩
    have h := dN_odd' j
    have e : 2 ^ (2 * j + 5 + 1) = 2 * 2 ^ (2 * j + 5) := by ring
    have hpos : 2 ≤ 2 ^ (2 * j + 5) := by
      have : 2 ^ (2 * j + 5) = 2 * 2 ^ (2 * j + 4) := by ring
      have h1 : 1 ≤ 2 ^ (2 * j + 4) := Nat.one_le_pow _ _ (by norm_num)
      omega
    rw [e] at h
    rw [a_eq]
    have hz : ((2 : ℤ) ^ (2 * j + 5)) = ((2 ^ (2 * j + 5) : ℕ) : ℤ) := by push_cast; rfl
    rw [hz]
    omega
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have e1 : m + 9 - 2 = m + 7 := by omega
    have e2 : m + 9 - 4 = m + 5 := by omega
    rw [e1, e2]
    exact rec_big m

