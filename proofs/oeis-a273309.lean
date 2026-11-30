import OMAStatements.S_oeis_a273309

import Mathlib

/-!
# OEIS A273309 (2D Rule 641, number of ON cells): closed forms, recurrence for n > 5 and g.f.

From row 2 on the pattern has period 2 (`rows`): the even rows are ON except at the eight cells
around the origin and the odd rows are ON except at the 3 × 3 block around the origin. Hence
`countOn 641 t = (2t + 1)^2 - 8` for even `t ≥ 2` and `(2t + 1)^2 - 9` for odd `t ≥ 3`
(`cnt_even`, `cnt_odd`), with `countOn 641 0 = 1` and `countOn 641 1 = 4`.
-/

namespace A273309Corrected
open OMA.S_oeis_a273309 PowerSeries

/-- The local rule: bit `c + 2 s` of 641, where `s` is the number of ON neighbours. -/
def nx (c l r d u : Bool) : Bool :=
  Nat.testBit 641 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma state_succ (n : ℕ) (x y : ℤ) : state 641 (n + 1) x y =
    nx (state 641 n x y) (state 641 n (x - 1) y) (state 641 n (x + 1) y) (state 641 n x (y - 1))
      (state 641 n x (y + 1)) := rfl

/-- Row 0: ON exactly at (0, 0). -/
def s0 (x y : ℤ) : Bool := decide (x = 0 ∧ y = 0)
/-- Row 1: all cells ON except (-1, 0), (0, -1), (0, 0), (0, 1), (1, 0). -/
def s1 (x y : ℤ) : Bool := decide (¬ ((x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))
/-- Rows `2 + 2j`: all cells ON except (-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1). -/
def sA (x y : ℤ) : Bool := decide (¬ ((x = -1 ∧ y = -1) ∨ (x = -1 ∧ y = 0) ∨ (x = -1 ∧ y = 1) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = -1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 1)))
/-- Rows `3 + 2j`: all cells ON except (-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1). -/
def sB (x y : ℤ) : Bool := decide (¬ ((x = -1 ∧ y = -1) ∨ (x = -1 ∧ y = 0) ∨ (x = -1 ∧ y = 1) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = -1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 1)))

lemma far_s0 (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : s0 x y = false :=
  decide_eq_false (by omega)

lemma far_s1 (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : s1 x y = true :=
  decide_eq_true (by omega)

lemma far_sA (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : sA x y = true :=
  decide_eq_true (by omega)

lemma far_sB (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : sB x y = true :=
  decide_eq_true (by omega)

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

lemma st0 : state 641 0 = s0 := by
  funext x y
  rfl

lemma st1 : state 641 1 = s1 := by
  funext x y
  rw [state_succ, st0]
  exact step_s0_s1 x y

lemma st2 : state 641 2 = sA := by
  funext x y
  rw [state_succ, st1]
  exact step_s1_sA x y

/-- From row 2 on the pattern has period 2. -/
lemma rows (j : ℕ) : state 641 (2 * j + 2) = sA ∧ state 641 (2 * j + 2 + 1) = sB := by
  induction j with
  | zero =>
    have hA : state 641 (2 * 0 + 2) = sA := st2
    refine ⟨hA, ?_⟩
    funext x y
    rw [state_succ, hA]
    exact step_sA_sB x y
  | succ j ih =>
    have hA : state 641 (2 * (j + 1) + 2) = sA := by
      funext x y
      have e : 2 * (j + 1) + 2 = (2 * j + 2 + 1) + 1 := by ring
      rw [e, state_succ, ih.2]
      exact step_sB_sA x y
    refine ⟨hA, ?_⟩
    funext x y
    rw [state_succ, hA]
    exact step_sA_sB x y

/-- Indicator of the three middle indices `t - 1, t, t + 1`. -/
def gI (t i : ℕ) : ℤ := if t ≤ i + 1 ∧ i ≤ t + 1 then 1 else 0
/-- Indicator of the middle index `t`. -/
def cI (t i : ℕ) : ℤ := if i = t then 1 else 0

lemma ind (p : Prop) [Decidable p] : (((decide p).toNat : ℕ) : ℤ) = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

lemma sum_gI (t : ℕ) (ht : 1 ≤ t) : ∑ i ∈ Finset.range (2 * t + 1), gI t i = 3 := by
  unfold gI
  rw [Finset.sum_boole]
  have e : (Finset.range (2 * t + 1)).filter (fun i => t ≤ i + 1 ∧ i ≤ t + 1) =
      Finset.Icc (t - 1) (t + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [e, Nat.card_Icc]
  have e2 : t + 1 + 1 - (t - 1) = 3 := by omega
  rw [e2]
  norm_num

lemma sum_cI (t : ℕ) : ∑ i ∈ Finset.range (2 * t + 1), cI t i = 1 := by
  unfold cI
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]

lemma dbl_one (m : ℕ) : ∑ _i ∈ Finset.range m, ∑ _k ∈ Finset.range m, (1 : ℤ) = (m : ℤ) ^ 2 := by
  simp
  ring

lemma dbl_g (t : ℕ) (ht : 1 ≤ t) : ∑ i ∈ Finset.range (2 * t + 1),
    ∑ k ∈ Finset.range (2 * t + 1), gI t i * gI t k = 9 := by
  rw [← Finset.sum_mul_sum, sum_gI t ht]
  norm_num

lemma dbl_c (t : ℕ) : ∑ i ∈ Finset.range (2 * t + 1),
    ∑ k ∈ Finset.range (2 * t + 1), cI t i * cI t k = 1 := by
  rw [← Finset.sum_mul_sum, sum_cI t]
  norm_num

/-- Even rows from row 2 on: all ON except the ring around the origin. -/
lemma cnt_even (j : ℕ) : countOn 641 (2 * j + 2) = ((2 * (2 * j + 2) + 1 : ℕ) : ℤ) ^ 2 - 8 := by
  unfold countOn
  rw [(rows j).1]
  have e : ∀ i ∈ Finset.range (2 * (2 * j + 2) + 1), ∀ k ∈ Finset.range (2 * (2 * j + 2) + 1),
      ((sA ((i : ℤ) - ((2 * j + 2 : ℕ) : ℤ)) ((k : ℤ) - ((2 * j + 2 : ℕ) : ℤ))).toNat : ℤ) =
        1 - gI (2 * j + 2) i * gI (2 * j + 2) k + cI (2 * j + 2) i * cI (2 * j + 2) k := by
    intro i _ k _
    have hd : sA ((i : ℤ) - ((2 * j + 2 : ℕ) : ℤ)) ((k : ℤ) - ((2 * j + 2 : ℕ) : ℤ)) =
        decide (¬ ((2 * j + 2 ≤ i + 1 ∧ i ≤ 2 * j + 2 + 1) ∧ (2 * j + 2 ≤ k + 1 ∧ k ≤ 2 * j + 2 + 1) ∧ ¬ (i = 2 * j + 2 ∧ k = 2 * j + 2))) := by
      unfold sA
      rw [decide_eq_decide]
      omega
    rw [hd, ind]
    unfold gI cI
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun k hk => e i hi k hk))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [dbl_one, dbl_g _ (by omega), dbl_c]
  ring

/-- Odd rows from row 3 on: all ON except the 3 x 3 block around the origin. -/
lemma cnt_odd (j : ℕ) : countOn 641 (2 * j + 2 + 1) = ((2 * (2 * j + 2 + 1) + 1 : ℕ) : ℤ) ^ 2 - 9 := by
  unfold countOn
  rw [(rows j).2]
  have e : ∀ i ∈ Finset.range (2 * (2 * j + 2 + 1) + 1), ∀ k ∈ Finset.range (2 * (2 * j + 2 + 1) + 1),
      ((sB ((i : ℤ) - ((2 * j + 2 + 1 : ℕ) : ℤ)) ((k : ℤ) - ((2 * j + 2 + 1 : ℕ) : ℤ))).toNat : ℤ) =
        1 - gI (2 * j + 2 + 1) i * gI (2 * j + 2 + 1) k := by
    intro i _ k _
    have hd : sB ((i : ℤ) - ((2 * j + 2 + 1 : ℕ) : ℤ)) ((k : ℤ) - ((2 * j + 2 + 1 : ℕ) : ℤ)) =
        decide (¬ ((2 * j + 2 + 1 ≤ i + 1 ∧ i ≤ 2 * j + 2 + 1 + 1) ∧ (2 * j + 2 + 1 ≤ k + 1 ∧ k ≤ 2 * j + 2 + 1 + 1))) := by
      unfold sB
      rw [decide_eq_decide]
      omega
    rw [hd, ind]
    unfold gI
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun k hk => e i hi k hk))]
  simp only [Finset.sum_sub_distrib]
  rw [dbl_one, dbl_g _ (by omega)]

lemma cnt0 : countOn 641 0 = 1 := by decide
lemma cnt1 : countOn 641 1 = 4 := by
  unfold countOn
  rw [st1]
  decide

lemma a_even (j : ℕ) :
    a (2 * j + 2) = 4 * (((2 * j + 2 : ℕ) : ℤ)) ^ 2 + 4 * (((2 * j + 2 : ℕ) : ℤ)) - 7 := by
  unfold a
  rw [cnt_even]
  push_cast
  ring

lemma a_odd (j : ℕ) :
    a (2 * j + 2 + 1) = 4 * (((2 * j + 2 + 1 : ℕ) : ℤ)) ^ 2 + 4 * (((2 * j + 2 + 1 : ℕ) : ℤ)) - 8 := by
  unfold a
  rw [cnt_odd]
  push_cast
  ring

lemma a0 : a 0 = 1 := cnt0
lemma a1 : a 1 = 4 := cnt1
lemma a2 : a 2 = 17 := by
  have h := a_even 0
  norm_num at h
  exact h
lemma a3 : a 3 = 40 := by
  have h := a_odd 0
  norm_num at h
  exact h
lemma a4 : a 4 = 73 := by
  have h : a 4 = _ := a_even 1
  norm_num at h
  exact h
lemma a5 : a 5 = 112 := by
  have h : a 5 = _ := a_odd 1
  norm_num at h
  exact h

lemma rec_big (m : ℕ) : a (m + 6) = 2 * a (m + 5) - 2 * a (m + 3) + a (m + 2) := by
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · have h1 : a (2 * i + 6) = _ := a_even (i + 2)
    have h2 : a (2 * i + 5) = _ := a_odd (i + 1)
    have h3 : a (2 * i + 3) = _ := a_odd i
    have h4 : a (2 * i + 2) = _ := a_even i
    rw [h1, h2, h3, h4]
    push_cast
    ring
  · have h1 : a (2 * i + 1 + 6) = _ := a_odd (i + 2)
    have h2 : a (2 * i + 1 + 5) = _ := a_even (i + 2)
    have h3 : a (2 * i + 1 + 3) = _ := a_even (i + 1)
    have h4 : a (2 * i + 1 + 2) = _ := a_odd i
    rw [h1, h2, h3, h4]
    push_cast
    ring

end A273309Corrected

open OMA.S_oeis_a273309 A273309Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a273309.main := by
  have hE : ∀ n : ℕ, 1 < n → n % 2 = 0 → a n = 4 * (n : ℤ) ^ 2 + 4 * (n : ℤ) - 7 := by
    intro n hn he
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 2 := ⟨(n - 2) / 2, by omega⟩
    exact a_even j
  have hO : ∀ n : ℕ, 1 < n → n % 2 = 1 → a n = 4 * (n : ℤ) ^ 2 + 4 * (n : ℤ) - 8 := by
    intro n hn ho
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 2 + 1 := ⟨(n - 3) / 2, by omega⟩
    exact a_odd j
  refine ⟨?_, hE, hO, ?_, ?_⟩
  · intro n hn
    rcases Nat.even_or_odd n with h | h
    · have h2 : n % 2 = 0 := Nat.even_iff.mp h
      rw [hE n hn h2, Even.neg_one_pow h]
      push_cast
      ring
    · have h2 : n % 2 = 1 := Nat.odd_iff.mp h
      rw [hO n hn h2, Odd.neg_one_pow h]
      push_cast
      ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have e1 : m + 6 - 1 = m + 5 := by omega
    have e2 : m + 6 - 3 = m + 3 := by omega
    have e3 : m + 6 - 4 = m + 2 := by omega
    rw [e1, e2, e3]
    exact rec_big m
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) ^ 3 * (1 + X) : ℤ⟦X⟧) = 1 - C 2 * X ^ 1 + C 2 * X ^ 3 - X ^ 4 := by
      rw [← hC 2]
      ring
    have h2 : (1 + 2 * X + 9 * X ^ 2 + 8 * X ^ 3 - 4 * X ^ 5 : ℤ⟦X⟧) =
        1 + C 2 * X ^ 1 + C 9 * X ^ 2 + C 8 * X ^ 3 - C 4 * X ^ 5 := by
      rw [← hC 2, ← hC 9, ← hC 8, ← hC 4]
      ring
    rw [h1, h2, mul_sub, mul_add, mul_sub, mul_one,
      mul_left_comm (mk a) (C 2) (X ^ 1), mul_left_comm (mk a) (C 2) (X ^ 3)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
      coeff_mk]
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have e1 : m + 6 - 1 = m + 5 := by omega
      have e2 : m + 6 - 3 = m + 3 := by omega
      have e3 : m + 6 - 4 = m + 2 := by omega
      simp only [e1, e2, e3]
      have hr := rec_big m
      simp
      linarith

