import OMAStatements.S_oeis_a290191

import Mathlib

/-!
# OEIS A290191 (2D Rule 673, diagonal from the corner to the origin): binary form of 2^(n+1) - 1 - (n mod 2)

The rows of the automaton have period 2 from row 1 on (`rows`): the odd rows are ON except at
the origin and its four neighbours, the even rows are ON except at the four neighbours of the
origin. So on the diagonal the odd rows have only the origin OFF (`9 a n + 10 = 10 ^ (n + 1)`) and
the even rows are all ON (`9 a n + 1 = 10 ^ (n + 1)`), and the binary form of `2 ^ k - 1` read in
base 10 is a string of `k` ones (`bd_ones`).
-/

namespace A290191Corrected
open OMA.S_oeis_a290191

/-- The local rule: bit `c + 2 s` of 673, where `s` is the number of ON neighbours. -/
def nx (c l r d u : Bool) : Bool :=
  Nat.testBit 673 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma state_succ (n : ℕ) (x y : ℤ) : state (n + 1) x y =
    nx (state n x y) (state n (x - 1) y) (state n (x + 1) y) (state n x (y - 1))
      (state n x (y + 1)) := rfl

/-- Row 0: ON exactly at (0, 0). -/
def s0 (x y : ℤ) : Bool := decide (x = 0 ∧ y = 0)
/-- Rows `1 + 2j`: all cells ON except (-1, 0), (0, -1), (0, 0), (0, 1), (1, 0). -/
def sA (x y : ℤ) : Bool := decide (¬ ((x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))
/-- Rows `2 + 2j`: all cells ON except (-1, 0), (0, -1), (0, 1), (1, 0). -/
def sB (x y : ℤ) : Bool := decide (¬ ((x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))

lemma far_s0 (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : s0 x y = false :=
  decide_eq_false (by omega)

lemma far_sA (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : sA x y = true :=
  decide_eq_true (by omega)

lemma far_sB (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : sB x y = true :=
  decide_eq_true (by omega)

lemma step_s0_sA (x y : ℤ) :
    nx (s0 x y) (s0 (x - 1) y) (s0 (x + 1) y) (s0 x (y - 1)) (s0 x (y + 1)) = sA x y := by
  rcases (by omega : (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨
      (-3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s0 x y (by omega), far_s0 (x - 1) y (by omega), far_s0 (x + 1) y (by omega),
      far_s0 x (y - 1) (by omega), far_s0 x (y + 1) (by omega), far_sA x y (by omega)]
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

lemma st0 : state 0 = s0 := by
  funext x y
  rfl

lemma st1 : state 1 = sA := by
  funext x y
  rw [state_succ, st0]
  exact step_s0_sA x y

/-- From row 1 on the pattern has period 2. -/
lemma rows (j : ℕ) : state (2 * j + 1) = sA ∧ state (2 * j + 1 + 1) = sB := by
  induction j with
  | zero =>
    have hA : state (2 * 0 + 1) = sA := st1
    refine ⟨hA, ?_⟩
    funext x y
    rw [state_succ, hA]
    exact step_sA_sB x y
  | succ j ih =>
    have hA : state (2 * (j + 1) + 1) = sA := by
      funext x y
      have e : 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 := by ring
      rw [e, state_succ, ih.2]
      exact step_sB_sA x y
    refine ⟨hA, ?_⟩
    funext x y
    rw [state_succ, hA]
    exact step_sA_sB x y

lemma geo (N : ℕ) : 9 * ∑ k ∈ Finset.range N, 10 ^ k + 1 = 10 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma geo_rev (n : ℕ) : 9 * ∑ i ∈ Finset.range (n + 1), 10 ^ (n - i) + 1 = 10 ^ (n + 1) := by
  have h : ∑ i ∈ Finset.range (n + 1), 10 ^ (n - i) = ∑ k ∈ Finset.range (n + 1), 10 ^ k := by
    rw [← Finset.sum_range_reflect (fun k => 10 ^ k) (n + 1)]
    rfl
  rw [h]
  exact geo (n + 1)

/-- A digit string with a single 1, at place `c`. -/
lemma only_on (n c : ℕ) (hc : c ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (if i = c then 10 ^ (n - i) else 0) = 10 ^ (n - c) := by
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]

/-- A digit string with exactly two 1s, at the places `c` and `d`. -/
lemma two_on (n c d : ℕ) (hc : c ≤ n) (hd : d ≤ n) (hcd : c ≠ d) :
    ∑ i ∈ Finset.range (n + 1), (if i = c ∨ i = d then 10 ^ (n - i) else 0) =
      10 ^ (n - c) + 10 ^ (n - d) := by
  have h : ∀ i ∈ Finset.range (n + 1), (if i = c ∨ i = d then 10 ^ (n - i) else 0) =
      (if i = c then 10 ^ (n - i) else 0) + (if i = d then 10 ^ (n - i) else 0) := by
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
    9 * ∑ i ∈ Finset.range (n + 1), (if i = c then 0 else 10 ^ (n - i)) + 9 * 10 ^ (n - c) + 1 =
      10 ^ (n + 1) := by
  have h : ∑ i ∈ Finset.range (n + 1), (if i = c then 0 else 10 ^ (n - i)) +
      ∑ i ∈ Finset.range (n + 1), (if i = c then 10 ^ (n - i) else 0) =
      ∑ i ∈ Finset.range (n + 1), 10 ^ (n - i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [only_on n c hc] at h
  have h2 := geo_rev n
  omega

/-- A digit string of 1s with exactly two 0s, at the places `c` and `d`. -/
lemma all_but_two (n c d : ℕ) (hc : c ≤ n) (hd : d ≤ n) (hcd : c ≠ d) :
    9 * ∑ i ∈ Finset.range (n + 1), (if i = c ∨ i = d then 0 else 10 ^ (n - i)) +
      9 * 10 ^ (n - c) + 9 * 10 ^ (n - d) + 1 = 10 ^ (n + 1) := by
  have h : ∑ i ∈ Finset.range (n + 1), (if i = c ∨ i = d then 0 else 10 ^ (n - i)) +
      ∑ i ∈ Finset.range (n + 1), (if i = c ∨ i = d then 10 ^ (n - i) else 0) =
      ∑ i ∈ Finset.range (n + 1), 10 ^ (n - i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [two_on n c d hc hd hcd] at h
  have h2 := geo_rev n
  omega

/-- Odd rows: only the origin is OFF on the diagonal. -/
lemma a_odd (j : ℕ) : 9 * a (2 * j + 1) + 10 = 10 ^ (2 * j + 1 + 1) := by
  unfold a
  rw [(rows j).1]
  have e : ∀ i ∈ Finset.range (2 * j + 1 + 1),
      ((sA ((i : ℤ) - ((2 * j + 1 : ℕ) : ℤ)) ((i : ℤ) - ((2 * j + 1 : ℕ) : ℤ))).toNat) * 10 ^ (2 * j + 1 - i) = (if i = 2 * j + 1 then 0 else 10 ^ (2 * j + 1 - i)) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hd : sA ((i : ℤ) - ((2 * j + 1 : ℕ) : ℤ)) ((i : ℤ) - ((2 * j + 1 : ℕ) : ℤ)) = decide (¬ (i = 2 * j + 1)) := by
      unfold sA
      rw [decide_eq_decide]
      omega
    rw [hd]
    by_cases hc : i = 2 * j + 1
    · rw [if_pos hc, decide_eq_false (not_not.mpr hc)]
      simp
    · rw [if_neg hc, decide_eq_true hc]
      simp
  rw [Finset.sum_congr rfl e]
  have h := all_but (2 * j + 1) (2 * j + 1) le_rfl
  simp only [Nat.sub_self, pow_zero, mul_one] at h
  omega

/-- Even rows from row 2 on: all diagonal cells are ON. -/
lemma a_even (j : ℕ) : 9 * a (2 * j + 1 + 1) + 1 = 10 ^ (2 * j + 1 + 1 + 1) := by
  unfold a
  rw [(rows j).2]
  have e : ∀ i ∈ Finset.range (2 * j + 1 + 1 + 1),
      (sB ((i : ℤ) - ((2 * j + 1 + 1 : ℕ) : ℤ)) ((i : ℤ) - ((2 * j + 1 + 1 : ℕ) : ℤ))).toNat *
        10 ^ (2 * j + 1 + 1 - i) = 10 ^ (2 * j + 1 + 1 - i) := by
    intro i hi
    have hd : sB ((i : ℤ) - ((2 * j + 1 + 1 : ℕ) : ℤ)) ((i : ℤ) - ((2 * j + 1 + 1 : ℕ) : ℤ)) =
        true := by
      unfold sB
      exact decide_eq_true (by omega)
    rw [hd]
    simp
  rw [Finset.sum_congr rfl e]
  exact geo_rev (2 * j + 1 + 1)

lemma a0 : a 0 = 1 := by decide

lemma bd_odd (m : ℕ) : toBinaryDecimal (2 * m + 1) = 1 + 10 * toBinaryDecimal m := by
  unfold toBinaryDecimal
  rw [Nat.digits_def' (by norm_num) (by omega), Nat.ofDigits_cons]
  have e1 : (2 * m + 1) % 2 = 1 := by omega
  have e2 : (2 * m + 1) / 2 = m := by omega
  rw [e1, e2]

lemma bd_even (m : ℕ) (hm : 0 < m) : toBinaryDecimal (2 * m) = 10 * toBinaryDecimal m := by
  unfold toBinaryDecimal
  rw [Nat.digits_def' (by norm_num) (by omega), Nat.ofDigits_cons]
  have e1 : (2 * m) % 2 = 0 := by omega
  have e2 : (2 * m) / 2 = m := by omega
  rw [e1, e2]
  norm_num

/-- The binary form of `2 ^ k - 1` is a string of `k` ones. -/
lemma bd_ones (k : ℕ) : 9 * toBinaryDecimal (2 ^ k - 1) + 1 = 10 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have e : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [pow_succ]
      omega
    rw [e, bd_odd, pow_succ]
    omega

end A290191Corrected

open OMA.S_oeis_a290191 A290191Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a290191.main := by
  intro n
  have hz : (2 : ℚ) ^ ((n : ℤ) + 1) = ((2 ^ (n + 1) : ℕ) : ℚ) := by
    rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    push_cast
    ring
  have hpos : 2 ≤ 2 ^ (n + 1) := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · refine ⟨2 ^ (2 * j + 1) - 1, ?_, ?_⟩
    · rw [hz]
      have e : (2 * j) % 2 = 0 := by omega
      rw [e, Nat.cast_sub (by omega)]
      push_cast
      ring
    · have hb := bd_ones (2 * j + 1)
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · show a 0 = toBinaryDecimal 1
        rw [a0]
        decide
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have ha : 9 * a (2 * i + 1 + 1) + 1 = 10 ^ (2 * i + 1 + 1 + 1) := a_even i
        have e1 : 2 * (i + 1) = 2 * i + 1 + 1 := by ring
        have e2 : 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 := by ring
        rw [e2] at hb
        rw [e1]
        omega
  · refine ⟨2 * (2 ^ (2 * j + 1) - 1), ?_, ?_⟩
    · rw [hz]
      have e : (2 * j + 1) % 2 = 1 := by omega
      have h1 : 1 ≤ 2 ^ (2 * j + 1) := Nat.one_le_pow _ _ (by norm_num)
      rw [e, Nat.cast_mul, Nat.cast_sub h1]
      push_cast
      ring
    · have h1 : 2 ≤ 2 ^ (2 * j + 1) := by
        have h0 : 1 ≤ 2 ^ (2 * j) := Nat.one_le_pow _ _ (by norm_num)
        rw [pow_succ]
        omega
      have hb := bd_ones (2 * j + 1)
      have ha := a_odd j
      rw [bd_even _ (by omega)]
      have e3 : 10 ^ (2 * j + 1 + 1) = 10 * 10 ^ (2 * j + 1) := by ring
      rw [e3] at ha
      omega

