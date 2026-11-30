import OMAStatements.S_oeis_a270008

import Mathlib

/-!
# OEIS A270008 (2D Rule 5, total number of ON cells): closed forms, recurrence for n > 7 and g.f.

Row 1 is ON except at the origin; from row 2 on the even rows are all OFF and the odd rows are all
ON (`rows`). Hence `countOn 5 t = 0` for even `t ≥ 2` and `(2t + 1)^2` for odd `t ≥ 3`, with
`countOn 5 0 = 1` and `countOn 5 1 = 8`, and the partial sums satisfy
`6 a n = 4n^3 + 6n^2 - n` for even `n ≥ 2` and `6 a n = 4n^3 + 18n^2 + 23n + 9` for odd `n`
(`closed`, `oddQ`).
-/

namespace A270008Corrected
open OMA.S_oeis_a270008 PowerSeries

/-- The local rule: bit `c + 2 s` of 5, where `s` is the number of ON neighbours. -/
def nx (c l r d u : Bool) : Bool :=
  Nat.testBit 5 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma state_succ (n : ℕ) (x y : ℤ) : state 5 (n + 1) x y =
    nx (state 5 n x y) (state 5 n (x - 1) y) (state 5 n (x + 1) y) (state 5 n x (y - 1))
      (state 5 n x (y + 1)) := rfl

/-- Row 0: ON exactly at (0, 0). -/
def s0 (x y : ℤ) : Bool := decide (x = 0 ∧ y = 0)
/-- Row 1: all cells ON except (0, 0). -/
def s1 (x y : ℤ) : Bool := decide (¬ ((x = 0 ∧ y = 0)))
/-- Rows `2 + 2j`: all cells OFF. -/
def sA (_x _y : ℤ) : Bool := false
/-- Rows `3 + 2j`: all cells ON. -/
def sB (_x _y : ℤ) : Bool := true

lemma far_s0 (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : s0 x y = false :=
  decide_eq_false (by omega)

lemma far_s1 (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : s1 x y = true :=
  decide_eq_true (by omega)

lemma far_sA (x y : ℤ) (_h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : sA x y = false :=
  rfl

lemma far_sB (x y : ℤ) (_h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : sB x y = true :=
  rfl

lemma step_s0_s1 (x y : ℤ) :
    nx (s0 x y) (s0 (x - 1) y) (s0 (x + 1) y) (s0 x (y - 1)) (s0 x (y + 1)) = s1 x y := by
  rcases (by omega : (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨
      (-3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s0 x y (by omega), far_s0 (x - 1) y (by omega), far_s0 (x + 1) y (by omega),
      far_s0 x (y - 1) (by omega), far_s0 x (y + 1) (by omega), far_s1 x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma step_s1_sA (x y : ℤ) :
    nx (s1 x y) (s1 (x - 1) y) (s1 (x + 1) y) (s1 x (y - 1)) (s1 x (y + 1)) = sA x y := by
  rcases (by omega : (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨
      (-3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s1 x y (by omega), far_s1 (x - 1) y (by omega), far_s1 (x + 1) y (by omega),
      far_s1 x (y - 1) (by omega), far_s1 x (y + 1) (by omega), far_sA x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma step_sA_sB (x y : ℤ) :
    nx (sA x y) (sA (x - 1) y) (sA (x + 1) y) (sA x (y - 1)) (sA x (y + 1)) = sB x y := by
  rcases (by omega : (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨
      (-3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_sA x y (by omega), far_sA (x - 1) y (by omega), far_sA (x + 1) y (by omega),
      far_sA x (y - 1) (by omega), far_sA x (y + 1) (by omega), far_sB x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma step_sB_sA (x y : ℤ) :
    nx (sB x y) (sB (x - 1) y) (sB (x + 1) y) (sB x (y - 1)) (sB x (y + 1)) = sA x y := by
  rcases (by omega : (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨
      (-3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_sB x y (by omega), far_sB (x - 1) y (by omega), far_sB (x + 1) y (by omega),
      far_sB x (y - 1) (by omega), far_sB x (y + 1) (by omega), far_sA x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma st0 : state 5 0 = s0 := by
  funext x y
  rfl

lemma st1 : state 5 1 = s1 := by
  funext x y
  rw [state_succ, st0]
  exact step_s0_s1 x y

lemma st2 : state 5 2 = sA := by
  funext x y
  rw [state_succ, st1]
  exact step_s1_sA x y

/-- From row 2 on the pattern has period 2. -/
lemma rows (j : ℕ) : state 5 (2 * j + 2) = sA ∧ state 5 (2 * j + 2 + 1) = sB := by
  induction j with
  | zero =>
    have hA : state 5 (2 * 0 + 2) = sA := st2
    refine ⟨hA, ?_⟩
    funext x y
    rw [state_succ, hA]
    exact step_sA_sB x y
  | succ j ih =>
    have hA : state 5 (2 * (j + 1) + 2) = sA := by
      funext x y
      have e : 2 * (j + 1) + 2 = (2 * j + 2 + 1) + 1 := by ring
      rw [e, state_succ, ih.2]
      exact step_sB_sA x y
    refine ⟨hA, ?_⟩
    funext x y
    rw [state_succ, hA]
    exact step_sA_sB x y

/-- Even rows from row 2 on: all cells are OFF. -/
lemma cnt_even (j : ℕ) : countOn 5 (2 * j + 2) = 0 := by
  unfold countOn
  rw [(rows j).1]
  simp [sA]

/-- Odd rows from row 3 on: all cells are ON. -/
lemma cnt_odd (j : ℕ) : countOn 5 (2 * j + 2 + 1) = (4 * (j : ℤ) + 7) ^ 2 := by
  unfold countOn
  rw [(rows j).2]
  simp [sB]
  ring

lemma cnt0 : countOn 5 0 = 1 := by decide
lemma cnt1 : countOn 5 1 = 8 := by
  unfold countOn
  rw [st1]
  decide

lemma a_succ (n : ℕ) : a (n + 1) = a n + countOn 5 (n + 1) := by
  unfold a
  rw [Finset.sum_range_succ]

lemma a0 : a 0 = 1 := by
  unfold a
  rw [Finset.sum_range_one, cnt0]
lemma a1 : a 1 = 9 := by rw [a_succ, a0, cnt1]; norm_num

/-- The closed forms, in the integers. -/
lemma closed (j : ℕ) :
    6 * a (2 * j + 2) = 4 * (2 * (j : ℤ) + 2) ^ 3 + 6 * (2 * (j : ℤ) + 2) ^ 2 - (2 * (j : ℤ) + 2) ∧
    6 * a (2 * j + 2 + 1) = 4 * (2 * (j : ℤ) + 3) ^ 3 + 18 * (2 * (j : ℤ) + 3) ^ 2 +
      23 * (2 * (j : ℤ) + 3) + 9 := by
  induction j with
  | zero =>
    have h2 : a 2 = a 1 + countOn 5 (2 * 0 + 2) := a_succ 1
    have h3 : a 3 = a 2 + countOn 5 (2 * 0 + 2 + 1) := a_succ 2
    rw [cnt_even 0, a1] at h2
    rw [cnt_odd 0, h2] at h3
    constructor
    · show 6 * a 2 = _
      rw [h2]
      norm_num
    · show 6 * a 3 = _
      rw [h3]
      norm_num
  | succ j ih =>
    have h2 : a (2 * (j + 1) + 2) = a (2 * j + 2 + 1) + countOn 5 (2 * (j + 1) + 2) :=
      a_succ (2 * j + 2 + 1)
    have h3 : a (2 * (j + 1) + 2 + 1) = a (2 * (j + 1) + 2) + countOn 5 (2 * (j + 1) + 2 + 1) :=
      a_succ (2 * (j + 1) + 2)
    rw [cnt_even (j + 1)] at h2
    rw [cnt_odd (j + 1), h2] at h3
    obtain ⟨_, i2⟩ := ih
    constructor
    · rw [h2]
      push_cast
      linarith
    · rw [h3]
      push_cast
      linarith

lemma evenQ (j : ℕ) :
    6 * a (2 * j + 2) = 4 * (2 * (j : ℤ) + 2) ^ 3 + 6 * (2 * (j : ℤ) + 2) ^ 2 - (2 * (j : ℤ) + 2) :=
  (closed j).1

lemma oddQ (j : ℕ) : 6 * a (2 * j + 1) = 4 * (2 * (j : ℤ) + 1) ^ 3 + 18 * (2 * (j : ℤ) + 1) ^ 2 +
    23 * (2 * (j : ℤ) + 1) + 9 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · show 6 * a 1 = _
    rw [a1]
    norm_num
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h := (closed i).2
    have e : 2 * (i + 1) + 1 = 2 * i + 2 + 1 := by ring
    rw [e, h]
    push_cast
    ring

lemma a2 : a 2 = 9 := by
  have h := evenQ 0
  norm_num at h
  omega
lemma a3 : a 3 = 58 := by
  have h : 6 * a 3 = _ := oddQ 1
  norm_num at h
  omega
lemma a4 : a 4 = 58 := by
  have h : 6 * a 4 = _ := evenQ 1
  norm_num at h
  omega
lemma a5 : a 5 = 179 := by
  have h : 6 * a 5 = _ := oddQ 2
  norm_num at h
  omega
lemma a6 : a 6 = 179 := by
  have h : 6 * a 6 = _ := evenQ 2
  norm_num at h
  omega
lemma a7 : a 7 = 404 := by
  have h : 6 * a 7 = _ := oddQ 3
  norm_num at h
  omega

lemma rec_big (m : ℕ) : a (m + 8) = a (m + 7) + 3 * a (m + 6) - 3 * a (m + 5) - 3 * a (m + 4) +
    3 * a (m + 3) + a (m + 2) - a (m + 1) := by
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · have h8 : 6 * a (2 * i + 8) = _ := evenQ (i + 3)
    have h7 : 6 * a (2 * i + 7) = _ := oddQ (i + 3)
    have h6 : 6 * a (2 * i + 6) = _ := evenQ (i + 2)
    have h5 : 6 * a (2 * i + 5) = _ := oddQ (i + 2)
    have h4 : 6 * a (2 * i + 4) = _ := evenQ (i + 1)
    have h3 : 6 * a (2 * i + 3) = _ := oddQ (i + 1)
    have h2 : 6 * a (2 * i + 2) = _ := evenQ i
    have h1 : 6 * a (2 * i + 1) = _ := oddQ i
    push_cast at h8 h7 h6 h5 h4 h3 h2 h1
    linarith
  · have h8 : 6 * a (2 * i + 1 + 8) = _ := oddQ (i + 4)
    have h7 : 6 * a (2 * i + 1 + 7) = _ := evenQ (i + 3)
    have h6 : 6 * a (2 * i + 1 + 6) = _ := oddQ (i + 3)
    have h5 : 6 * a (2 * i + 1 + 5) = _ := evenQ (i + 2)
    have h4 : 6 * a (2 * i + 1 + 4) = _ := oddQ (i + 2)
    have h3 : 6 * a (2 * i + 1 + 3) = _ := evenQ (i + 1)
    have h2 : 6 * a (2 * i + 1 + 2) = _ := oddQ (i + 1)
    have h1 : 6 * a (2 * i + 1 + 1) = _ := evenQ i
    push_cast at h8 h7 h6 h5 h4 h3 h2 h1
    linarith

end A270008Corrected

open OMA.S_oeis_a270008 A270008Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a270008.main := by
  have hE : ∀ n : ℕ, 0 < n → n % 2 = 0 →
      (a n : ℚ) = (4 * (n : ℚ) ^ 3 + 6 * (n : ℚ) ^ 2 - (n : ℚ)) / 6 := by
    intro n hn he
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 2 := ⟨(n - 2) / 2, by omega⟩
    have h := evenQ j
    have hq : ((6 * a (2 * j + 2) : ℤ) : ℚ) = ((4 * (2 * (j : ℤ) + 2) ^ 3 +
        6 * (2 * (j : ℤ) + 2) ^ 2 - (2 * (j : ℤ) + 2) : ℤ) : ℚ) := by rw [h]
    push_cast at hq ⊢
    linarith
  have hO : ∀ n : ℕ, 0 < n → n % 2 = 1 →
      (a n : ℚ) = (4 * (n : ℚ) ^ 3 + 18 * (n : ℚ) ^ 2 + 23 * (n : ℚ) + 9) / 6 := by
    intro n hn ho
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨(n - 1) / 2, by omega⟩
    have h := oddQ j
    have hq : ((6 * a (2 * j + 1) : ℤ) : ℚ) = ((4 * (2 * (j : ℤ) + 1) ^ 3 +
        18 * (2 * (j : ℤ) + 1) ^ 2 + 23 * (2 * (j : ℤ) + 1) + 9 : ℤ) : ℚ) := by rw [h]
    push_cast at hq ⊢
    linarith
  refine ⟨?_, hE, hO, ?_, ?_⟩
  · intro n hn
    rcases Nat.even_or_odd n with h | h
    · have h2 : n % 2 = 0 := Nat.even_iff.mp h
      rw [hE n hn h2, Even.neg_one_pow h]
      ring
    · have h2 : n % 2 = 1 := Nat.odd_iff.mp h
      rw [hO n hn h2, Odd.neg_one_pow h]
      ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have e1 : m + 8 - 1 = m + 7 := by omega
    have e2 : m + 8 - 2 = m + 6 := by omega
    have e3 : m + 8 - 3 = m + 5 := by omega
    have e4 : m + 8 - 4 = m + 4 := by omega
    have e5 : m + 8 - 5 = m + 3 := by omega
    have e6 : m + 8 - 6 = m + 2 := by omega
    have e7 : m + 8 - 7 = m + 1 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7]
    exact rec_big m
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) ^ 4 * (1 + X) ^ 3 : ℤ⟦X⟧) =
        1 - X ^ 1 - C 3 * X ^ 2 + C 3 * X ^ 3 + C 3 * X ^ 4 - C 3 * X ^ 5 - X ^ 6 + X ^ 7 := by
      rw [← hC 3]
      ring
    have h2 : (1 + 8 * X - 3 * X ^ 2 + 25 * X ^ 3 + 3 * X ^ 4 - 2 * X ^ 5 - X ^ 6 + X ^ 7 : ℤ⟦X⟧) =
        1 + C 8 * X ^ 1 - C 3 * X ^ 2 + C 25 * X ^ 3 + C 3 * X ^ 4 - C 2 * X ^ 5 - X ^ 6 + X ^ 7 := by
      rw [← hC 8, ← hC 3, ← hC 25, ← hC 2]
      ring
    rw [h1, h2, mul_add, mul_sub, mul_sub, mul_add, mul_add, mul_sub, mul_sub, mul_one,
      mul_left_comm (mk a) (C 3) (X ^ 2), mul_left_comm (mk a) (C 3) (X ^ 3),
      mul_left_comm (mk a) (C 3) (X ^ 4), mul_left_comm (mk a) (C 3) (X ^ 5)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
      coeff_mk]
    rcases Nat.lt_or_ge n 8 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5, a6, a7]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      have e1 : m + 8 - 1 = m + 7 := by omega
      have e2 : m + 8 - 2 = m + 6 := by omega
      have e3 : m + 8 - 3 = m + 5 := by omega
      have e4 : m + 8 - 4 = m + 4 := by omega
      have e5 : m + 8 - 5 = m + 3 := by omega
      have e6 : m + 8 - 6 = m + 2 := by omega
      have e7 : m + 8 - 7 = m + 1 := by omega
      simp only [e1, e2, e3, e4, e5, e6, e7]
      have hr := rec_big m
      simp
      linarith

