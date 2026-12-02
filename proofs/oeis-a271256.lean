import OMAStatements.S_oeis_a271256

import Mathlib

/-!
# OEIS A271256 (2D Rule 323, first differences of the ON count): recurrence for n > 9

From stage 2 on the configuration equals that of Rule 65: a cross that grows by one cell every two
steps on a blinking background. Stages 0 to 6 are listed explicitly, two step lemmas prove the
growth, and the ON cells of the square are counted with indicator functions. This gives the closed
forms, the generating function and the recurrence for `n > 9`.
-/

namespace A271256Corrected
open OMA.S_oeis_a271256 PowerSeries

/-- The local rule: bit `c + 2 s` of 323, where `s` is the number of ON neighbours. -/
def nx (c l r d u : Bool) : Bool :=
  Nat.testBit 323 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma state_succ (n : ℕ) (x y : ℤ) : state 323 (n + 1) x y =
    nx (state 323 n x y) (state 323 n (x - 1) y) (state 323 n (x + 1) y) (state 323 n x (y - 1))
      (state 323 n x (y + 1)) := rfl

/-- Row 0: ON exactly at (0, 0). -/
def s0 (x y : ℤ) : Bool := decide (x = 0 ∧ y = 0)
/-- Row 1: all cells ON except (-1, 0), (0, -1), (0, 1), (1, 0). -/
def s1 (x y : ℤ) : Bool := decide (¬ ((x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))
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

lemma st0 : state 323 0 = s0 := by
  funext x y
  rfl

lemma st1 : state 323 1 = s1 := by
  funext x y
  rw [state_succ, st0]
  exact step_s0_s1 x y

lemma st2 : state 323 2 = s2 := by
  funext x y
  rw [state_succ, st1]
  exact step_s1_s2 x y

lemma st3 : state 323 3 = s3 := by
  funext x y
  rw [state_succ, st2]
  exact step_s2_s3 x y

lemma st4 : state 323 4 = s4 := by
  funext x y
  rw [state_succ, st3]
  exact step_s3_s4 x y

lemma st5 : state 323 5 = s5 := by
  funext x y
  rw [state_succ, st4]
  exact step_s4_s5 x y

lemma st6 : state 323 6 = s6 := by
  funext x y
  rw [state_succ, st5]
  exact step_s5_s6 x y

/-- Even rows `2k`, `k ≥ 3`: the ON cells form a cross with arms of length `k` and a 3 × 3 centre. -/
def PE (k x y : ℤ) : Prop :=
  (x = 0 ∧ -k ≤ y ∧ y ≤ k) ∨ (y = 0 ∧ -k ≤ x ∧ x ≤ k) ∨ (-1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1)
/-- Odd rows `2k + 1`, `k ≥ 2`: the OFF cells form a thick cross. -/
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

/-- Row 5 already has the shape of the odd rows. -/
lemma s5_eq (x y : ℤ) : s5 x y = sO 2 x y := by
  rcases (by omega : (x ≤ -5 ∨ 5 ≤ x ∨ y ≤ -5 ∨ 5 ≤ y) ∨
      (-4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s5 x y (by omega)]
    exact (decide_eq_true (by unfold PO; omega)).symm
  · interval_cases x <;> interval_cases y <;> decide

/-- From row 6 on: the cross grows by one cell every two rows. -/
lemma rows (j : ℕ) : (∀ x y : ℤ, state 323 (2 * j + 6) x y = sE ((j : ℤ) + 3) x y) ∧
    (∀ x y : ℤ, state 323 (2 * j + 6 + 1) x y = sO ((j : ℤ) + 3) x y) := by
  induction j with
  | zero =>
    have hE : ∀ x y : ℤ, state 323 (2 * 0 + 6) x y = sE (((0 : ℕ) : ℤ) + 3) x y := by
      intro x y
      show state 323 6 x y = _
      rw [st6, s6_eq]
      norm_num
    refine ⟨hE, ?_⟩
    intro x y
    rw [state_succ, hE, hE, hE, hE, hE]
    exact stepEO _ x y (by norm_num)
  | succ j ih =>
    have hE : ∀ x y : ℤ, state 323 (2 * (j + 1) + 6) x y = sE (((j + 1 : ℕ) : ℤ) + 3) x y := by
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

/-- Indicator of the indices `i` of the window `[0, 2t]` with `|i - t| ≤ k`. -/
def wI (t k i : ℕ) : ℤ := if t ≤ i + k ∧ i ≤ t + k then 1 else 0

lemma sum_wI (t k : ℕ) (hk : k ≤ t) :
    ∑ i ∈ Finset.range (2 * t + 1), wI t k i = 2 * (k : ℤ) + 1 := by
  unfold wI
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

lemma dbl_wI (t k l : ℕ) (hk : k ≤ t) (hl : l ≤ t) :
    ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1), wI t k i * wI t l j =
      (2 * (k : ℤ) + 1) * (2 * (l : ℤ) + 1) := by
  rw [← Finset.sum_mul_sum, sum_wI t k hk, sum_wI t l hl]

lemma toNat_dec323 (p : Prop) [Decidable p] : (((decide p).toNat : ℕ) : ℤ) = if p then 1 else 0 := by
  by_cases h : p
  · rw [if_pos h, decide_eq_true h]
    rfl
  · rw [if_neg h, decide_eq_false h]
    rfl

lemma dbl_one65 (m : ℕ) :
    ∑ _i ∈ Finset.range m, ∑ _j ∈ Finset.range m, (1 : ℤ) = (m : ℤ) * (m : ℤ) := by
  simp

/-- Pointwise inclusion and exclusion for the thin cross with a 3 × 3 centre. -/
lemma indE (t k i j : ℕ) (hk : 1 ≤ k) :
    (if PE (k : ℤ) ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) then (1 : ℤ) else 0) =
      wI t 0 i * wI t k j + wI t k i * wI t 0 j + wI t 1 i * wI t 1 j
        - wI t 0 i * wI t 1 j - wI t 1 i * wI t 0 j := by
  have hx : ((i : ℤ) - (t : ℤ)) ≤ -(k : ℤ) - 1 ∨ (-(k : ℤ) ≤ ((i : ℤ) - (t : ℤ)) ∧ ((i : ℤ) - (t : ℤ)) ≤ -2) ∨ ((i : ℤ) - (t : ℤ)) = -1 ∨ ((i : ℤ) - (t : ℤ)) = 0 ∨ ((i : ℤ) - (t : ℤ)) = 1 ∨ (2 ≤ ((i : ℤ) - (t : ℤ)) ∧ ((i : ℤ) - (t : ℤ)) ≤ (k : ℤ)) ∨ (k : ℤ) + 1 ≤ ((i : ℤ) - (t : ℤ)) := by omega
  have hy : ((j : ℤ) - (t : ℤ)) ≤ -(k : ℤ) - 1 ∨ (-(k : ℤ) ≤ ((j : ℤ) - (t : ℤ)) ∧ ((j : ℤ) - (t : ℤ)) ≤ -2) ∨ ((j : ℤ) - (t : ℤ)) = -1 ∨ ((j : ℤ) - (t : ℤ)) = 0 ∨ ((j : ℤ) - (t : ℤ)) = 1 ∨ (2 ≤ ((j : ℤ) - (t : ℤ)) ∧ ((j : ℤ) - (t : ℤ)) ≤ (k : ℤ)) ∨ (k : ℤ) + 1 ≤ ((j : ℤ) - (t : ℤ)) := by omega
  unfold wI
  rcases hx with hx | hx | hx | hx | hx | hx | hx <;>
   ((first | rw [if_pos (show t ≤ i + 0 ∧ i ≤ t + 0 by omega)] | rw [if_neg (show ¬ (t ≤ i + 0 ∧ i ≤ t + 0) by omega)])
    (first | rw [if_pos (show t ≤ i + 1 ∧ i ≤ t + 1 by omega)] | rw [if_neg (show ¬ (t ≤ i + 1 ∧ i ≤ t + 1) by omega)])
    (first | rw [if_pos (show t ≤ i + k ∧ i ≤ t + k by omega)] | rw [if_neg (show ¬ (t ≤ i + k ∧ i ≤ t + k) by omega)])) <;>
  rcases hy with hy | hy | hy | hy | hy | hy | hy <;>
    ((first | rw [if_pos (show t ≤ j + 0 ∧ j ≤ t + 0 by omega)] | rw [if_neg (show ¬ (t ≤ j + 0 ∧ j ≤ t + 0) by omega)])
     (first | rw [if_pos (show t ≤ j + 1 ∧ j ≤ t + 1 by omega)] | rw [if_neg (show ¬ (t ≤ j + 1 ∧ j ≤ t + 1) by omega)])
     (first | rw [if_pos (show t ≤ j + k ∧ j ≤ t + k by omega)] | rw [if_neg (show ¬ (t ≤ j + k ∧ j ≤ t + k) by omega)])
     (first | rw [if_pos (show PE (k : ℤ) ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) by unfold PE; omega)] | rw [if_neg (show ¬ PE (k : ℤ) ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) by unfold PE; omega)])
     first | done | omega)

/-- Pointwise inclusion and exclusion for the thick cross of the odd rows. -/
lemma indO (t k i j : ℕ) (hk : 1 ≤ k) :
    (if ¬ PO (k : ℤ) ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) then (1 : ℤ) else 0) =
      1 - (wI t 1 i * wI t k j + wI t k i * wI t 1 j + wI t 0 i * wI t (k + 1) j
        + wI t (k + 1) i * wI t 0 j - wI t 1 i * wI t 1 j - wI t 0 i * wI t k j
        - wI t k i * wI t 0 j) := by
  have hx : ((i : ℤ) - (t : ℤ)) ≤ -(k : ℤ) - 2 ∨ ((i : ℤ) - (t : ℤ)) = -(k : ℤ) - 1 ∨ (-(k : ℤ) ≤ ((i : ℤ) - (t : ℤ)) ∧ ((i : ℤ) - (t : ℤ)) ≤ -2) ∨ ((i : ℤ) - (t : ℤ)) = -1 ∨ ((i : ℤ) - (t : ℤ)) = 0 ∨ ((i : ℤ) - (t : ℤ)) = 1 ∨ (2 ≤ ((i : ℤ) - (t : ℤ)) ∧ ((i : ℤ) - (t : ℤ)) ≤ (k : ℤ)) ∨ ((i : ℤ) - (t : ℤ)) = (k : ℤ) + 1 ∨ (k : ℤ) + 2 ≤ ((i : ℤ) - (t : ℤ)) := by omega
  have hy : ((j : ℤ) - (t : ℤ)) ≤ -(k : ℤ) - 2 ∨ ((j : ℤ) - (t : ℤ)) = -(k : ℤ) - 1 ∨ (-(k : ℤ) ≤ ((j : ℤ) - (t : ℤ)) ∧ ((j : ℤ) - (t : ℤ)) ≤ -2) ∨ ((j : ℤ) - (t : ℤ)) = -1 ∨ ((j : ℤ) - (t : ℤ)) = 0 ∨ ((j : ℤ) - (t : ℤ)) = 1 ∨ (2 ≤ ((j : ℤ) - (t : ℤ)) ∧ ((j : ℤ) - (t : ℤ)) ≤ (k : ℤ)) ∨ ((j : ℤ) - (t : ℤ)) = (k : ℤ) + 1 ∨ (k : ℤ) + 2 ≤ ((j : ℤ) - (t : ℤ)) := by omega
  unfold wI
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
     (first | rw [if_pos (show ¬ PO (k : ℤ) ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) by unfold PO; omega)] | rw [if_neg (show ¬ ¬ PO (k : ℤ) ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) by unfold PO; omega)])
     first | done | omega)

/-- The number of ON cells of a thin cross with a 3 × 3 centre (inclusion and exclusion). -/
lemma cnt_E (t k : ℕ) (ht : t = 2 * k) (hk : 1 ≤ k)
    (h : ∀ x y : ℤ, state 323 t x y = sE (k : ℤ) x y) : countOn 323 t = 4 * (k : ℤ) + 5 := by
  unfold countOn
  have e : ∀ i ∈ Finset.range (2 * t + 1), ∀ j ∈ Finset.range (2 * t + 1),
      (((state 323 t ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ))).toNat : ℕ) : ℤ) =
        wI t 0 i * wI t k j + wI t k i * wI t 0 j + wI t 1 i * wI t 1 j
          - wI t 0 i * wI t 1 j - wI t 1 i * wI t 0 j := by
    intro i _ j _
    rw [h]
    unfold sE
    rw [toNat_dec323]
    exact indE t k i j hk
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => e i hi j hj))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [dbl_wI t 0 k (by omega) (by omega), dbl_wI t k 0 (by omega) (by omega),
    dbl_wI t 1 1 (by omega) (by omega), dbl_wI t 0 1 (by omega) (by omega),
    dbl_wI t 1 0 (by omega) (by omega)]
  push_cast
  ring

/-- The number of ON cells of an odd row: the whole square without the thick cross. -/
lemma cnt_O (t k : ℕ) (ht : t = 2 * k + 1) (hk : 1 ≤ k)
    (h : ∀ x y : ℤ, state 323 t x y = sO (k : ℤ) x y) :
    countOn 323 t = (2 * (t : ℤ) + 1) * (2 * (t : ℤ) + 1) - (12 * (k : ℤ) + 1) := by
  unfold countOn
  have e : ∀ i ∈ Finset.range (2 * t + 1), ∀ j ∈ Finset.range (2 * t + 1),
      (((state 323 t ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ))).toNat : ℕ) : ℤ) =
        1 - (wI t 1 i * wI t k j + wI t k i * wI t 1 j + wI t 0 i * wI t (k + 1) j
          + wI t (k + 1) i * wI t 0 j - wI t 1 i * wI t 1 j - wI t 0 i * wI t k j
          - wI t k i * wI t 0 j) := by
    intro i _ j _
    rw [h]
    unfold sO
    rw [toNat_dec323]
    exact indO t k i j hk
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => e i hi j hj))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [dbl_one65, dbl_wI t 1 k (by omega) (by omega), dbl_wI t k 1 (by omega) (by omega),
    dbl_wI t 0 (k + 1) (by omega) (by omega), dbl_wI t (k + 1) 0 (by omega) (by omega),
    dbl_wI t 1 1 (by omega) (by omega), dbl_wI t 0 k (by omega) (by omega),
    dbl_wI t k 0 (by omega) (by omega)]
  push_cast
  ring

/-- The odd rows from row 5 on. -/
lemma rowsO (j : ℕ) (x y : ℤ) : state 323 (2 * j + 5) x y = sO ((j : ℤ) + 2) x y := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have e : ((0 : ℕ) : ℤ) + 2 = 2 := by norm_num
    rw [e]
    show state 323 5 x y = _
    rw [st5]
    exact s5_eq x y
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e : ((i + 1 : ℕ) : ℤ) + 2 = (i : ℤ) + 3 := by omega
    rw [e]
    exact (rows i).2 x y

/-- Even rows from row 6 on. -/
lemma cntE (j : ℕ) : countOn 323 (2 * j + 6) = 4 * (j : ℤ) + 17 := by
  have e : ((j + 3 : ℕ) : ℤ) = (j : ℤ) + 3 := by omega
  have h := cnt_E (2 * j + 6) (j + 3) (by ring) (by omega) (by
    intro x y
    rw [e]
    exact (rows j).1 x y)
  omega

/-- Odd rows from row 5 on. -/
lemma cntO (j : ℕ) : countOn 323 (2 * j + 5) = 16 * (j : ℤ) ^ 2 + 76 * (j : ℤ) + 96 := by
  have e : ((j + 2 : ℕ) : ℤ) = (j : ℤ) + 2 := by omega
  have h := cnt_O (2 * j + 5) (j + 2) (by ring) (by omega) (by
    intro x y
    rw [e]
    exact rowsO j x y)
  rw [h]
  push_cast
  ring

lemma c0 : countOn 323 0 = 1 := by decide
lemma c1 : countOn 323 1 = 5 := by
  unfold countOn
  rw [st1]
  decide
lemma c2 : countOn 323 2 = 5 := by
  unfold countOn
  rw [st2]
  decide
lemma c3 : countOn 323 3 = 36 := by
  unfold countOn
  rw [st3]
  decide
lemma c4 : countOn 323 4 = 9 := by
  unfold countOn
  rw [st4]
  decide
lemma c5 : countOn 323 5 = 96 := by
  have h := cntO 0
  norm_num at h
  exact h
lemma c6 : countOn 323 6 = 17 := by
  have h := cntE 0
  norm_num at h
  exact h
lemma c7 : countOn 323 7 = 188 := by
  have h := cntO 1
  norm_num at h
  exact h
lemma c8 : countOn 323 8 = 21 := by
  have h := cntE 1
  norm_num at h
  exact h
lemma c9 : countOn 323 9 = 312 := by
  have h := cntO 2
  norm_num at h
  exact h
lemma c10 : countOn 323 10 = 25 := by
  have h := cntE 2
  norm_num at h
  exact h
lemma c11 : countOn 323 11 = 468 := by
  have h := cntO 3
  norm_num at h
  exact h

/-- Even indices from 6 on. -/
lemma aE (j : ℕ) :
    a (2 * j + 6) = 4 * ((2 * j + 6 : ℕ) : ℤ) ^ 2 + 4 * ((2 * j + 6 : ℕ) : ℤ) + 3 := by
  unfold a
  have h1 : countOn 323 (2 * j + 6 + 1) = 16 * ((j + 1 : ℕ) : ℤ) ^ 2 + 76 * ((j + 1 : ℕ) : ℤ) + 96 :=
    cntO (j + 1)
  rw [h1, cntE]
  push_cast
  ring

/-- Odd indices from 5 on. -/
lemma aO (j : ℕ) :
    a (2 * j + 5) = -4 * ((2 * j + 5 : ℕ) : ℤ) ^ 2 + 4 * ((2 * j + 5 : ℕ) : ℤ) + 1 := by
  unfold a
  have h1 : countOn 323 (2 * j + 5 + 1) = 4 * (j : ℤ) + 17 := cntE j
  rw [h1, cntO]
  push_cast
  ring

lemma a0 : a 0 = 4 := by
  have h : a 0 = countOn 323 1 - countOn 323 0 := rfl
  have h1 := c1
  have h2 := c0
  omega
lemma a1 : a 1 = 0 := by
  have h : a 1 = countOn 323 2 - countOn 323 1 := rfl
  have h1 := c2
  have h2 := c1
  omega
lemma a2 : a 2 = 31 := by
  have h : a 2 = countOn 323 3 - countOn 323 2 := rfl
  have h1 := c3
  have h2 := c2
  omega
lemma a3 : a 3 = -27 := by
  have h : a 3 = countOn 323 4 - countOn 323 3 := rfl
  have h1 := c4
  have h2 := c3
  omega
lemma a4 : a 4 = 87 := by
  have h : a 4 = countOn 323 5 - countOn 323 4 := rfl
  have h1 := c5
  have h2 := c4
  omega
lemma a5 : a 5 = -79 := by
  have h : a 5 = countOn 323 6 - countOn 323 5 := rfl
  have h1 := c6
  have h2 := c5
  omega
lemma a6 : a 6 = 171 := by
  have h : a 6 = countOn 323 7 - countOn 323 6 := rfl
  have h1 := c7
  have h2 := c6
  omega
lemma a7 : a 7 = -167 := by
  have h : a 7 = countOn 323 8 - countOn 323 7 := rfl
  have h1 := c8
  have h2 := c7
  omega
lemma a8 : a 8 = 291 := by
  have h : a 8 = countOn 323 9 - countOn 323 8 := rfl
  have h1 := c9
  have h2 := c8
  omega
lemma a9 : a 9 = -287 := by
  have h : a 9 = countOn 323 10 - countOn 323 9 := rfl
  have h1 := c10
  have h2 := c9
  omega

end A271256Corrected

open OMA.S_oeis_a271256 A271256Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a271256.main := by
  have hE : ∀ n : ℕ, 4 < n → n % 2 = 0 → a n = 4 * (n : ℤ) ^ 2 + 4 * (n : ℤ) + 3 := by
    intro n hn he
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 6 := ⟨(n - 6) / 2, by omega⟩
    exact aE j
  have hO : ∀ n : ℕ, 4 < n → n % 2 = 1 → a n = -4 * (n : ℤ) ^ 2 + 4 * (n : ℤ) + 1 := by
    intro n hn ho
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 5 := ⟨(n - 5) / 2, by omega⟩
    exact aO j
  have hcf : ∀ n : ℕ, 4 < n → a n = 2 + (-1) ^ n + 4 * (n : ℤ) + 4 * (-1) ^ n * (n : ℤ) ^ 2 := by
    intro n hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [hE n hn h, Even.neg_one_pow (Nat.even_iff.mpr h)]
      ring
    · rw [hO n hn h, Odd.neg_one_pow (Nat.odd_iff.mpr h)]
      ring
  have hrec : ∀ m : ℕ, a (m + 10) =
      -a (m + 9) + 2 * a (m + 8) + 2 * a (m + 7) - a (m + 6) - a (m + 5) := by
    intro m
    rw [hcf (m + 10) (by omega), hcf (m + 9) (by omega), hcf (m + 8) (by omega), hcf (m + 7) (by omega), hcf (m + 6) (by omega), hcf (m + 5) (by omega)]
    push_cast
    ring
  refine ⟨hcf, hE, hO, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    have e1 : m + 10 - 1 = m + 9 := by omega
    have e2 : m + 10 - 2 = m + 8 := by omega
    have e3 : m + 10 - 3 = m + 7 := by omega
    have e4 : m + 10 - 4 = m + 6 := by omega
    have e5 : m + 10 - 5 = m + 5 := by omega
    rw [e1, e2, e3, e4, e5]
    exact hrec m
  · have el : ∀ S : PowerSeries ℤ, S * ((1 - X) ^ 2 * (1 + X) ^ 3 : PowerSeries ℤ) =
        C (1 : ℤ) * (S * X ^ 0) + C (1 : ℤ) * (S * X ^ 1) + C (-2 : ℤ) * (S * X ^ 2) + C (-2 : ℤ) * (S * X ^ 3) + C (1 : ℤ) * (S * X ^ 4) + C (1 : ℤ) * (S * X ^ 5) := by
      intro S
      simp only [map_neg, map_one, map_ofNat]
      ring
    have er : (4 + 4 * X + 23 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 + 4 * X ^ 5 + 3 * X ^ 6 - 8 * X ^ 7 + 4 * X ^ 9 : PowerSeries ℤ) =
        C (4 : ℤ) * X ^ 0 + C (4 : ℤ) * X ^ 1 + C (23 : ℤ) * X ^ 2 + C (-4 : ℤ) * X ^ 3 + C (2 : ℤ) * X ^ 4 + C (4 : ℤ) * X ^ 5 + C (3 : ℤ) * X ^ 6 + C (-8 : ℤ) * X ^ 7 + C (4 : ℤ) * X ^ 9 := by
      simp only [map_neg, map_one, map_ofNat]
      ring
    rw [el, er]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
    rcases Nat.lt_or_ge n 10 with h | h
    · interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      have e1 : m + 10 - 1 = m + 9 := by omega
      have e2 : m + 10 - 2 = m + 8 := by omega
      have e3 : m + 10 - 3 = m + 7 := by omega
      have e4 : m + 10 - 4 = m + 6 := by omega
      have e5 : m + 10 - 5 = m + 5 := by omega
      have e6 : m + 10 - 6 = m + 4 := by omega
      have e7 : m + 10 - 7 = m + 3 := by omega
      have e9 : m + 10 - 9 = m + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7, e9]
      have hr := hrec m
      norm_num [coeff_C]
      linarith

