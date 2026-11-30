import OMAStatements.S_oeis_a267156

import Mathlib

/-!
# OEIS A267156 (Rule 107, middle column in base 10): closed form, recurrence for n > 10 and g.f.

Rows 1 to 6 of Rule 107 are computed directly. From row 7 on the pattern has period 4 and moves
four cells to the right in each period (`rows`, in the coordinate `y = x - t`). So the middle
cells of rows 0, ..., 8 are 1, 0, 0, 1, 1, 1, 1, 1, 1, and from row 9 on the middle cell is ON
exactly in the odd rows (`mid_odd`, `mid_even`). With
`a (n + 1) = 10 a n + (middle cell of row n + 1)` the three conjuncts follow.
-/

namespace A267156Corrected
open OMA.S_oeis_a267156 PowerSeries

/-- Row 0: only the cell 0 is ON. -/
def s0 (y : ℤ) : Bool := decide (y = 0)
/-- Row 1: all cells ON except 0, 1. -/
def s1 (y : ℤ) : Bool := decide (y ≠ 0 ∧ y ≠ 1)
/-- Row 2: ON exactly at -1, 1, 2. -/
def s2 (y : ℤ) : Bool := decide (y = -1 ∨ y = 1 ∨ y = 2)
/-- Row 3: all cells ON except -1, 3. -/
def s3 (y : ℤ) : Bool := decide (y ≠ -1 ∧ y ≠ 3)
/-- Row 4: ON exactly at -2, -1, 0, 2, 3, 4. -/
def s4 (y : ℤ) : Bool := decide (y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 2 ∨ y = 3 ∨ y = 4)
/-- Row 5: all cells ON except -1, 3, 5. -/
def s5 (y : ℤ) : Bool := decide (y ≠ -1 ∧ y ≠ 3 ∧ y ≠ 5)
/-- Row 6: ON exactly at -2, -1, 0, 2, 3, 5, 6. -/
def s6 (y : ℤ) : Bool := decide (y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 2 ∨ y = 3 ∨ y = 5 ∨ y = 6)
/-- Rows `t = 4k + 7`, in the coordinate `y = x - t`: all cells ON except -8, 0. -/
def p3 (y : ℤ) : Bool := decide (y ≠ -8 ∧ y ≠ 0)
/-- Rows `t = 4k + 8`, `y = x - t`: ON exactly at -10, -9, -8, -2, -1, 0. -/
def p0 (y : ℤ) : Bool := decide (y = -10 ∨ y = -9 ∨ y = -8 ∨ y = -2 ∨ y = -1 ∨ y = 0)
/-- Rows `t = 4k + 9`, `y = x - t`: all cells ON except -10, -8, -2, 0. -/
def p1 (y : ℤ) : Bool := decide (y ≠ -10 ∧ y ≠ -8 ∧ y ≠ -2 ∧ y ≠ 0)
/-- Rows `t = 4k + 10`, `y = x - t`: ON exactly at -12, -11, -9, -8, -4, -3, -1, 0. -/
def p2 (y : ℤ) : Bool := decide (y = -12 ∨ y = -11 ∨ y = -9 ∨ y = -8 ∨ y = -4 ∨ y = -3 ∨ y = -1 ∨ y = 0)

lemma step01 (y : ℤ) : rule (s0 (y - 1)) (s0 y) (s0 (y + 1)) = s1 y := by
  rcases (by omega : (y ≤ -9 ∨ 13 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 12)) with h | ⟨h1, h2⟩
  · rw [show s0 (y - 1) = false from decide_eq_false (by omega),
      show s0 y = false from decide_eq_false (by omega),
      show s0 (y + 1) = false from decide_eq_false (by omega),
      show s1 y = true from decide_eq_true (by omega)]
    decide
  · interval_cases y <;> decide

lemma step12 (y : ℤ) : rule (s1 (y - 1)) (s1 y) (s1 (y + 1)) = s2 y := by
  rcases (by omega : (y ≤ -9 ∨ 13 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 12)) with h | ⟨h1, h2⟩
  · rw [show s1 (y - 1) = true from decide_eq_true (by omega),
      show s1 y = true from decide_eq_true (by omega),
      show s1 (y + 1) = true from decide_eq_true (by omega),
      show s2 y = false from decide_eq_false (by omega)]
    decide
  · interval_cases y <;> decide

lemma step23 (y : ℤ) : rule (s2 (y - 1)) (s2 y) (s2 (y + 1)) = s3 y := by
  rcases (by omega : (y ≤ -9 ∨ 13 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 12)) with h | ⟨h1, h2⟩
  · rw [show s2 (y - 1) = false from decide_eq_false (by omega),
      show s2 y = false from decide_eq_false (by omega),
      show s2 (y + 1) = false from decide_eq_false (by omega),
      show s3 y = true from decide_eq_true (by omega)]
    decide
  · interval_cases y <;> decide

lemma step34 (y : ℤ) : rule (s3 (y - 1)) (s3 y) (s3 (y + 1)) = s4 y := by
  rcases (by omega : (y ≤ -9 ∨ 13 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 12)) with h | ⟨h1, h2⟩
  · rw [show s3 (y - 1) = true from decide_eq_true (by omega),
      show s3 y = true from decide_eq_true (by omega),
      show s3 (y + 1) = true from decide_eq_true (by omega),
      show s4 y = false from decide_eq_false (by omega)]
    decide
  · interval_cases y <;> decide

lemma step45 (y : ℤ) : rule (s4 (y - 1)) (s4 y) (s4 (y + 1)) = s5 y := by
  rcases (by omega : (y ≤ -9 ∨ 13 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 12)) with h | ⟨h1, h2⟩
  · rw [show s4 (y - 1) = false from decide_eq_false (by omega),
      show s4 y = false from decide_eq_false (by omega),
      show s4 (y + 1) = false from decide_eq_false (by omega),
      show s5 y = true from decide_eq_true (by omega)]
    decide
  · interval_cases y <;> decide

lemma step56 (y : ℤ) : rule (s5 (y - 1)) (s5 y) (s5 (y + 1)) = s6 y := by
  rcases (by omega : (y ≤ -9 ∨ 13 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 12)) with h | ⟨h1, h2⟩
  · rw [show s5 (y - 1) = true from decide_eq_true (by omega),
      show s5 y = true from decide_eq_true (by omega),
      show s5 (y + 1) = true from decide_eq_true (by omega),
      show s6 y = false from decide_eq_false (by omega)]
    decide
  · interval_cases y <;> decide

lemma step6p (y : ℤ) : rule (s6 (y - 1)) (s6 y) (s6 (y + 1)) = p3 (y - 7) := by
  rcases (by omega : (y ≤ -9 ∨ 15 ≤ y) ∨ (-8 ≤ y ∧ y ≤ 14)) with h | ⟨h1, h2⟩
  · rw [show s6 (y - 1) = false from decide_eq_false (by omega),
      show s6 y = false from decide_eq_false (by omega),
      show s6 (y + 1) = false from decide_eq_false (by omega),
      show p3 (y - 7) = true from decide_eq_true (by omega)]
    decide
  · interval_cases y <;> decide

lemma stepp3 (y : ℤ) : rule (p3 (y - 1)) (p3 y) (p3 (y + 1)) = p0 (y - 1) := by
  rcases (by omega : (y ≤ -17 ∨ 5 ≤ y) ∨ (-16 ≤ y ∧ y ≤ 4)) with h | ⟨h1, h2⟩
  · rw [show p3 (y - 1) = true from decide_eq_true (by omega),
      show p3 y = true from decide_eq_true (by omega),
      show p3 (y + 1) = true from decide_eq_true (by omega),
      show p0 (y - 1) = false from decide_eq_false (by omega)]
    decide
  · interval_cases y <;> decide

lemma stepp0 (y : ℤ) : rule (p0 (y - 1)) (p0 y) (p0 (y + 1)) = p1 (y - 1) := by
  rcases (by omega : (y ≤ -17 ∨ 5 ≤ y) ∨ (-16 ≤ y ∧ y ≤ 4)) with h | ⟨h1, h2⟩
  · rw [show p0 (y - 1) = false from decide_eq_false (by omega),
      show p0 y = false from decide_eq_false (by omega),
      show p0 (y + 1) = false from decide_eq_false (by omega),
      show p1 (y - 1) = true from decide_eq_true (by omega)]
    decide
  · interval_cases y <;> decide

lemma stepp1 (y : ℤ) : rule (p1 (y - 1)) (p1 y) (p1 (y + 1)) = p2 (y - 1) := by
  rcases (by omega : (y ≤ -17 ∨ 5 ≤ y) ∨ (-16 ≤ y ∧ y ≤ 4)) with h | ⟨h1, h2⟩
  · rw [show p1 (y - 1) = true from decide_eq_true (by omega),
      show p1 y = true from decide_eq_true (by omega),
      show p1 (y + 1) = true from decide_eq_true (by omega),
      show p2 (y - 1) = false from decide_eq_false (by omega)]
    decide
  · interval_cases y <;> decide

lemma stepp2 (y : ℤ) : rule (p2 (y - 1)) (p2 y) (p2 (y + 1)) = p3 (y - 1) := by
  rcases (by omega : (y ≤ -17 ∨ 5 ≤ y) ∨ (-16 ≤ y ∧ y ≤ 4)) with h | ⟨h1, h2⟩
  · rw [show p2 (y - 1) = false from decide_eq_false (by omega),
      show p2 y = false from decide_eq_false (by omega),
      show p2 (y + 1) = false from decide_eq_false (by omega),
      show p3 (y - 1) = true from decide_eq_true (by omega)]
    decide
  · interval_cases y <;> decide

lemma row_succ (n : ℕ) (x : ℤ) :
    row (n + 1) x = rule (row n (x - 1)) (row n x) (row n (x + 1)) := rfl

lemma row0 : row 0 = s0 := rfl

lemma row1 : row 1 = s1 := by
  funext x
  rw [row_succ, row0]
  exact step01 x

lemma row2 : row 2 = s2 := by
  funext x
  rw [row_succ, row1]
  exact step12 x

lemma row3 : row 3 = s3 := by
  funext x
  rw [row_succ, row2]
  exact step23 x

lemma row4 : row 4 = s4 := by
  funext x
  rw [row_succ, row3]
  exact step34 x

lemma row5 : row 5 = s5 := by
  funext x
  rw [row_succ, row4]
  exact step45 x

lemma row6 : row 6 = s6 := by
  funext x
  rw [row_succ, row5]
  exact step56 x

/-- One step of a shape that is described in the moving coordinate `y = x - t`. -/
lemma shift_step (P Q : ℤ → Bool)
    (h : ∀ y, rule (P (y - 1)) (P y) (P (y + 1)) = Q (y - 1)) (t : ℕ)
    (ht : ∀ x : ℤ, row t x = P (x - (t : ℤ))) :
    ∀ x : ℤ, row (t + 1) x = Q (x - ((t + 1 : ℕ) : ℤ)) := by
  intro x
  rw [row_succ, ht, ht, ht]
  have e1 : x - 1 - (t : ℤ) = (x - t) - 1 := by ring
  have e3 : x + 1 - (t : ℤ) = (x - t) + 1 := by ring
  have e4 : x - ((t + 1 : ℕ) : ℤ) = (x - t) - 1 := by push_cast; ring
  rw [e1, e3, e4]
  exact h _

lemma row7 : ∀ x : ℤ, row 7 x = p3 (x - ((7 : ℕ) : ℤ)) := by
  intro x
  show row (6 + 1) x = p3 (x - 7)
  rw [row_succ, row6]
  exact step6p x

/-- From row 7 on the pattern has period 4 and moves four cells to the right in each period. -/
lemma rows (k : ℕ) : (∀ x : ℤ, row (4 * k + 7) x = p3 (x - ((4 * k + 7 : ℕ) : ℤ))) ∧
    (∀ x : ℤ, row (4 * k + 7 + 1) x = p0 (x - ((4 * k + 7 + 1 : ℕ) : ℤ))) ∧
    (∀ x : ℤ, row (4 * k + 7 + 1 + 1) x = p1 (x - ((4 * k + 7 + 1 + 1 : ℕ) : ℤ))) ∧
    (∀ x : ℤ, row (4 * k + 7 + 1 + 1 + 1) x = p2 (x - ((4 * k + 7 + 1 + 1 + 1 : ℕ) : ℤ))) := by
  have chain : ∀ t : ℕ, (∀ x : ℤ, row t x = p3 (x - (t : ℤ))) →
      (∀ x : ℤ, row (t + 1) x = p0 (x - ((t + 1 : ℕ) : ℤ))) ∧
      (∀ x : ℤ, row (t + 1 + 1) x = p1 (x - ((t + 1 + 1 : ℕ) : ℤ))) ∧
      (∀ x : ℤ, row (t + 1 + 1 + 1) x = p2 (x - ((t + 1 + 1 + 1 : ℕ) : ℤ))) ∧
      (∀ x : ℤ, row (t + 1 + 1 + 1 + 1) x = p3 (x - ((t + 1 + 1 + 1 + 1 : ℕ) : ℤ))) := by
    intro t ht
    have h0 := shift_step p3 p0 stepp3 t ht
    have h1 := shift_step p0 p1 stepp0 (t + 1) h0
    have h2 := shift_step p1 p2 stepp1 (t + 1 + 1) h1
    have h3 := shift_step p2 p3 stepp2 (t + 1 + 1 + 1) h2
    exact ⟨h0, h1, h2, h3⟩
  have base : ∀ k : ℕ, ∀ x : ℤ, row (4 * k + 7) x = p3 (x - ((4 * k + 7 : ℕ) : ℤ)) := by
    intro k
    induction k with
    | zero => exact row7
    | succ k ih => exact (chain (4 * k + 7) ih).2.2.2
  obtain ⟨h0, h1, h2, _⟩ := chain (4 * k + 7) (base k)
  exact ⟨base k, h0, h1, h2⟩

lemma mid0 : row 0 0 = true := by decide
lemma mid1 : row 1 0 = false := by rw [row1]; decide
lemma mid2 : row 2 0 = false := by rw [row2]; decide
lemma mid3 : row 3 0 = true := by rw [row3]; decide
lemma mid4 : row 4 0 = true := by rw [row4]; decide
lemma mid5 : row 5 0 = true := by rw [row5]; decide
lemma mid6 : row 6 0 = true := by rw [row6]; decide
lemma mid7 : row 7 0 = true := by rw [row7]; decide
lemma mid8 : row 8 0 = true := by
  have h := (rows 0).2.1 0
  rw [show (8 : ℕ) = 4 * 0 + 7 + 1 from rfl, h]
  decide

/-- From row 9 on the middle cell is ON in the odd rows. -/
lemma mid_odd (j : ℕ) (hj : 4 ≤ j) : row (2 * j + 1) 0 = true := by
  obtain ⟨k, q, hq, rfl⟩ : ∃ k q, q < 2 ∧ j = 2 * k + 4 + q :=
    ⟨(j - 4) / 2, (j - 4) % 2, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases q
  · have e : 2 * (2 * k + 4 + 0) + 1 = 4 * k + 7 + 1 + 1 := by ring
    rw [e, (rows k).2.2.1 0]
    exact decide_eq_true (by omega)
  · have e : 2 * (2 * k + 4 + 1) + 1 = 4 * (k + 1) + 7 := by ring
    rw [e, (rows (k + 1)).1 0]
    exact decide_eq_true (by omega)

/-- From row 10 on the middle cell is OFF in the even rows. -/
lemma mid_even (j : ℕ) (hj : 5 ≤ j) : row (2 * j) 0 = false := by
  obtain ⟨k, q, hq, rfl⟩ : ∃ k q, q < 2 ∧ j = 2 * k + 5 + q :=
    ⟨(j - 5) / 2, (j - 5) % 2, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases q
  · have e : 2 * (2 * k + 5 + 0) = 4 * k + 7 + 1 + 1 + 1 := by ring
    rw [e, (rows k).2.2.2 0]
    exact decide_eq_false (by omega)
  · have e : 2 * (2 * k + 5 + 1) = 4 * (k + 1) + 7 + 1 := by ring
    rw [e, (rows (k + 1)).2.1 0]
    exact decide_eq_false (by omega)

lemma mid_period (t : ℕ) (ht : 9 ≤ t) : row (t + 2) 0 = row t 0 := by
  rcases Nat.even_or_odd' t with ⟨i, rfl | rfl⟩
  · have e : 2 * i + 2 = 2 * (i + 1) := by ring
    rw [e, mid_even (i + 1) (by omega), mid_even i (by omega)]
  · have e : 2 * i + 1 + 2 = 2 * (i + 1) + 1 := by ring
    rw [e, mid_odd (i + 1) (by omega), mid_odd i (by omega)]

lemma a_succ (n : ℕ) : a (n + 1) = 10 * a n + (if row (n + 1) 0 then 1 else 0) := by
  unfold a
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    have h := Finset.mem_range.mp ht
    have e : n + 1 - t = (n - t) + 1 := by omega
    rw [e, pow_succ]
    split_ifs <;> ring
  · simp

lemma a0 : a 0 = 1 := by decide
lemma a1 : a 1 = 10 := by rw [a_succ, a0, mid1]; rfl
lemma a2 : a 2 = 100 := by rw [a_succ, a1, mid2]; rfl
lemma a3 : a 3 = 1001 := by rw [a_succ, a2, mid3]; rfl
lemma a4 : a 4 = 10011 := by rw [a_succ, a3, mid4]; rfl
lemma a5 : a 5 = 100111 := by rw [a_succ, a4, mid5]; rfl
lemma a6 : a 6 = 1001111 := by rw [a_succ, a5, mid6]; rfl
lemma a7 : a 7 = 10011111 := by rw [a_succ, a6, mid7]; rfl
lemma a8 : a 8 = 100111111 := by rw [a_succ, a7, mid8]; rfl
lemma a9 : a 9 = 1001111111 := by rw [a_succ, a8, mid_odd 4 le_rfl]; rfl
lemma a10 : a 10 = 10011111110 := by rw [a_succ, a9, mid_even 5 le_rfl]; rfl

lemma rec_big (m : ℕ) :
    (a (m + 11) : ℤ) = 10 * a (m + 10) + a (m + 9) - 10 * a (m + 8) := by
  have h1 := a_succ (m + 10)
  have h2 := a_succ (m + 8)
  have hp : row (m + 9 + 2) 0 = row (m + 9) 0 := mid_period (m + 9) (by omega)
  have e1 : m + 10 + 1 = m + 11 := rfl
  have e2 : m + 8 + 1 = m + 9 := rfl
  have e3 : m + 9 + 2 = m + 11 := rfl
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at hp
  rw [hp] at h1
  rw [h1, h2]
  push_cast
  ring

/-- Barker's closed form, in the integers. -/
lemma closed (m : ℕ) :
    198 * (a (m + 8) : ℤ) = -9 * (-1) ^ (m + 8) + 9910999999 * 2 ^ (m + 1) * 5 ^ m - 11 := by
  induction m with
  | zero => rw [a8]; norm_num
  | succ m ih =>
    have hs := a_succ (m + 8)
    have e0 : m + 8 + 1 = m + 1 + 8 := by ring
    rw [e0] at hs
    rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
    · have hb : row (2 * i + 1 + 8) 0 = true := by
        have e : 2 * i + 1 + 8 = 2 * (i + 4) + 1 := by ring
        rw [e]
        exact mid_odd (i + 4) (by omega)
      have p1 : (-1 : ℤ) ^ (2 * i + 8) = 1 := Even.neg_one_pow ⟨i + 4, by ring⟩
      have p2 : (-1 : ℤ) ^ (2 * i + 1 + 8) = -1 := Odd.neg_one_pow ⟨i + 4, by ring⟩
      rw [p1] at ih
      rw [hs, hb, p2]
      push_cast
      rw [pow_succ (2 : ℤ) (2 * i + 1), pow_succ (5 : ℤ) (2 * i)]
      simp only [if_true]
      linarith
    · have hb : row (2 * i + 1 + 1 + 8) 0 = false := by
        have e : 2 * i + 1 + 1 + 8 = 2 * (i + 5) := by ring
        rw [e]
        exact mid_even (i + 5) (by omega)
      have p1 : (-1 : ℤ) ^ (2 * i + 1 + 8) = -1 := Odd.neg_one_pow ⟨i + 4, by ring⟩
      have p2 : (-1 : ℤ) ^ (2 * i + 1 + 1 + 8) = 1 := Even.neg_one_pow ⟨i + 5, by ring⟩
      rw [p1] at ih
      rw [hs, hb, p2]
      push_cast
      rw [pow_succ (2 : ℤ) (2 * i + 1 + 1), pow_succ (5 : ℤ) (2 * i + 1)]
      linarith

end A267156Corrected

open OMA.S_oeis_a267156 A267156Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267156.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have e1 : m + 8 - 7 = m + 1 := by omega
    have e2 : m + 8 - 8 = m := by omega
    rw [e1, e2, eq_div_iff (by norm_num)]
    have h := closed m
    have h' : ((198 * (a (m + 8) : ℤ) : ℤ) : ℚ) =
        ((-9 * (-1) ^ (m + 8) + 9910999999 * 2 ^ (m + 1) * 5 ^ m - 11 : ℤ) : ℚ) := by rw [h]
    push_cast at h'
    linarith
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    have e1 : m + 11 - 1 = m + 10 := by omega
    have e2 : m + 11 - 2 = m + 9 := by omega
    have e3 : m + 11 - 3 = m + 8 := by omega
    rw [e1, e2, e3]
    exact rec_big m
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) * (1 + X) * (1 - 10 * X) : ℤ⟦X⟧) =
        1 - C 10 * X ^ 1 - X ^ 2 + C 10 * X ^ 3 := by
      rw [← hC 10]
      ring
    rw [h1, mul_add, mul_sub, mul_sub, mul_one,
      mul_left_comm (mk fun n => (a n : ℤ)) (C 10) (X ^ 1),
      mul_left_comm (mk fun n => (a n : ℤ)) (C 10) (X ^ 3)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_X_pow, coeff_mk]
    rcases Nat.lt_or_ge n 11 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
      have e1 : m + 11 - 1 = m + 10 := by omega
      have e2 : m + 11 - 2 = m + 9 := by omega
      have e3 : m + 11 - 3 = m + 8 := by omega
      simp only [e1, e2, e3]
      have hr := rec_big m
      simp
      linarith

