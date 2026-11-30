import OMAStatements.S_oeis_a265382

import Mathlib

/-!
# OEIS A265382 (Rule 158, total number of ON cells): closed forms, recurrence and g.f.

In the coordinate `i = x + t` the even rows of Rule 158 are ON exactly for `0 ≤ i ≤ 2t` with
`i % 4 ≠ 3`, and the odd rows exactly for `0 ≤ i ≤ 2t` with `i = 0` or `i % 4 = 1, 2` (`rows`;
the two steps `stepEO`, `stepOE` are a case analysis on the three neighbours). So row `2j` has
`3j + 1` ON cells and row `2j + 1` has `2j + 3` (`on_even`, `on_odd`), and the partial sums are
`2 a (2j) = 5j^2 + 9j + 2`, `2 a (2j + 1) = 5j^2 + 13j + 8` (`a_closed`). The closed forms, the
recurrence given by the g.f. and the g.f. follow.
-/

namespace A265382Corrected
open OMA.S_oeis_a265382 PowerSeries

/-- Even rows `t`, in the coordinate `i = x + t`: ON for `0 ≤ i ≤ 2t` with `i % 4 ≠ 3`. -/
def sE (t i : ℤ) : Bool := decide (0 ≤ i ∧ i ≤ 2 * t ∧ i % 4 ≠ 3)
/-- Odd rows `t`, in the coordinate `i = x + t`: ON for `0 ≤ i ≤ 2t` with `i = 0` or
`i % 4 = 1, 2`. -/
def sO (t i : ℤ) : Bool := decide (0 ≤ i ∧ i ≤ 2 * t ∧ (i = 0 ∨ i % 4 = 1 ∨ i % 4 = 2))

lemma stepEO (t i : ℤ) (_ht : 0 ≤ t) (hpar : t % 2 = 0) :
    rule (sE t (i - 2)) (sE t (i - 1)) (sE t i) = sO (t + 1) i := by
  unfold sE sO
  by_cases h1 : (0 ≤ i - 2 ∧ i - 2 ≤ 2 * t ∧ (i - 2) % 4 ≠ 3) <;>
  by_cases h2 : (0 ≤ i - 1 ∧ i - 1 ≤ 2 * t ∧ (i - 1) % 4 ≠ 3) <;>
  by_cases h3 : (0 ≤ i ∧ i ≤ 2 * t ∧ i % 4 ≠ 3) <;>
  by_cases h4 : (0 ≤ i ∧ i ≤ 2 * (t + 1) ∧ (i = 0 ∨ i % 4 = 1 ∨ i % 4 = 2)) <;>
  first
    | omega
    | ((first | rw [decide_eq_true h1] | rw [decide_eq_false h1])
       (first | rw [decide_eq_true h2] | rw [decide_eq_false h2])
       (first | rw [decide_eq_true h3] | rw [decide_eq_false h3])
       (first | rw [decide_eq_true h4] | rw [decide_eq_false h4])
       decide)

lemma stepOE (t i : ℤ) (ht : 0 ≤ t) (hpar : t % 2 = 1) :
    rule (sO t (i - 2)) (sO t (i - 1)) (sO t i) = sE (t + 1) i := by
  unfold sE sO
  by_cases h1 : (0 ≤ i - 2 ∧ i - 2 ≤ 2 * t ∧ (i - 2 = 0 ∨ (i - 2) % 4 = 1 ∨ (i - 2) % 4 = 2)) <;>
  by_cases h2 : (0 ≤ i - 1 ∧ i - 1 ≤ 2 * t ∧ (i - 1 = 0 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 2)) <;>
  by_cases h3 : (0 ≤ i ∧ i ≤ 2 * t ∧ (i = 0 ∨ i % 4 = 1 ∨ i % 4 = 2)) <;>
  by_cases h4 : (0 ≤ i ∧ i ≤ 2 * (t + 1) ∧ i % 4 ≠ 3) <;>
  first
    | omega
    | ((first | rw [decide_eq_true h1] | rw [decide_eq_false h1])
       (first | rw [decide_eq_true h2] | rw [decide_eq_false h2])
       (first | rw [decide_eq_true h3] | rw [decide_eq_false h3])
       (first | rw [decide_eq_true h4] | rw [decide_eq_false h4])
       decide)

lemma row_succ (n : ℕ) (x : ℤ) :
    row (n + 1) x = rule (row n (x - 1)) (row n x) (row n (x + 1)) := rfl

lemma rows (j : ℕ) : (∀ x : ℤ, row (2 * j) x = sE ((2 * j : ℕ) : ℤ) (x + ((2 * j : ℕ) : ℤ))) ∧
    (∀ x : ℤ, row (2 * j + 1) x = sO ((2 * j + 1 : ℕ) : ℤ) (x + ((2 * j + 1 : ℕ) : ℤ))) := by
  induction j with
  | zero =>
    have h0 : ∀ x : ℤ, row (2 * 0) x = sE ((2 * 0 : ℕ) : ℤ) (x + ((2 * 0 : ℕ) : ℤ)) := by
      intro x
      show decide (x = 0) = sE 0 (x + 0)
      unfold sE
      by_cases h : x = 0
      · subst h
        decide
      · rw [decide_eq_false h]
        exact (decide_eq_false (by omega)).symm
    refine ⟨h0, ?_⟩
    intro x
    show row (2 * 0 + 1) x = _
    rw [row_succ, h0, h0, h0]
    have e := stepEO ((2 * 0 : ℕ) : ℤ) (x + ((2 * 0 + 1 : ℕ) : ℤ)) (by positivity) (by norm_num)
    have e1 : x - 1 + ((2 * 0 : ℕ) : ℤ) = x + ((2 * 0 + 1 : ℕ) : ℤ) - 2 := by push_cast; ring
    have e2 : x + ((2 * 0 : ℕ) : ℤ) = x + ((2 * 0 + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    have e3 : x + 1 + ((2 * 0 : ℕ) : ℤ) = x + ((2 * 0 + 1 : ℕ) : ℤ) := by push_cast; ring
    have e4 : ((2 * 0 + 1 : ℕ) : ℤ) = ((2 * 0 : ℕ) : ℤ) + 1 := by norm_num
    rw [e1, e2, e3]
    rw [e]
    rw [← e4]
  | succ j ih =>
    have hE : ∀ x : ℤ, row (2 * (j + 1)) x =
        sE ((2 * (j + 1) : ℕ) : ℤ) (x + ((2 * (j + 1) : ℕ) : ℤ)) := by
      intro x
      have e0 : 2 * (j + 1) = (2 * j + 1) + 1 := by ring
      rw [e0, row_succ, ih.2, ih.2, ih.2]
      have e := stepOE ((2 * j + 1 : ℕ) : ℤ) (x + ((2 * j + 1 + 1 : ℕ) : ℤ)) (by positivity)
        (by push_cast; omega)
      have e1 : x - 1 + ((2 * j + 1 : ℕ) : ℤ) = x + ((2 * j + 1 + 1 : ℕ) : ℤ) - 2 := by
        push_cast; ring
      have e2 : x + ((2 * j + 1 : ℕ) : ℤ) = x + ((2 * j + 1 + 1 : ℕ) : ℤ) - 1 := by
        push_cast; ring
      have e3 : x + 1 + ((2 * j + 1 : ℕ) : ℤ) = x + ((2 * j + 1 + 1 : ℕ) : ℤ) := by
        push_cast; ring
      have e4 : ((2 * j + 1 + 1 : ℕ) : ℤ) = ((2 * j + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [e1, e2, e3, e, ← e4]
    refine ⟨hE, ?_⟩
    intro x
    rw [row_succ, hE, hE, hE]
    have e := stepEO ((2 * (j + 1) : ℕ) : ℤ) (x + ((2 * (j + 1) + 1 : ℕ) : ℤ)) (by positivity)
      (by push_cast; omega)
    have e1 : x - 1 + ((2 * (j + 1) : ℕ) : ℤ) = x + ((2 * (j + 1) + 1 : ℕ) : ℤ) - 2 := by
      push_cast; ring
    have e2 : x + ((2 * (j + 1) : ℕ) : ℤ) = x + ((2 * (j + 1) + 1 : ℕ) : ℤ) - 1 := by
      push_cast; ring
    have e3 : x + 1 + ((2 * (j + 1) : ℕ) : ℤ) = x + ((2 * (j + 1) + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have e4 : ((2 * (j + 1) + 1 : ℕ) : ℤ) = ((2 * (j + 1) : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [e1, e2, e3, e, ← e4]

/-- Number of `i ≤ 4 j` with `i % 4 ≠ 3`. -/
lemma cntE (j : ℕ) : ∑ i ∈ Finset.range (4 * j + 1), (if i % 4 ≠ 3 then 1 else 0) = 3 * j + 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have e : 4 * (j + 1) + 1 = 4 * j + 1 + 1 + 1 + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, if_pos (by omega), if_pos (by omega), if_neg (by omega),
      if_pos (by omega)]
    ring

/-- Number of `i ≤ 4 j + 2` with `i = 0` or `i % 4 = 1, 2`. -/
lemma cntO (j : ℕ) : ∑ i ∈ Finset.range (4 * j + 3),
    (if i = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 then 1 else 0) = 2 * j + 3 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have e : 4 * (j + 1) + 3 = 4 * j + 3 + 1 + 1 + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, if_neg (by omega), if_neg (by omega), if_pos (by omega),
      if_pos (by omega)]
    ring

lemma on_even (j : ℕ) : on (2 * j) = 3 * j + 1 := by
  unfold on
  have e : 2 * (2 * j) + 1 = 4 * j + 1 := by ring
  rw [e, ← cntE j, ← Finset.sum_range_reflect (fun i => if i % 4 ≠ 3 then 1 else 0) (4 * j + 1)]
  apply Finset.sum_congr rfl
  intro k hk
  have h := Finset.mem_range.mp hk
  rw [(rows j).1]
  unfold sE
  have hc : (0 ≤ ((2 * j : ℕ) : ℤ) - k + ((2 * j : ℕ) : ℤ) ∧
      ((2 * j : ℕ) : ℤ) - k + ((2 * j : ℕ) : ℤ) ≤ 2 * ((2 * j : ℕ) : ℤ) ∧
      (((2 * j : ℕ) : ℤ) - k + ((2 * j : ℕ) : ℤ)) % 4 ≠ 3) ↔ (4 * j + 1 - 1 - k) % 4 ≠ 3 := by
    omega
  by_cases hh : (4 * j + 1 - 1 - k) % 4 ≠ 3
  · rw [decide_eq_true (hc.mpr hh), if_pos rfl, if_pos hh]
  · rw [decide_eq_false (fun h' => hh (hc.mp h')), if_neg (by simp), if_neg hh]

lemma on_odd (j : ℕ) : on (2 * j + 1) = 2 * j + 3 := by
  unfold on
  have e : 2 * (2 * j + 1) + 1 = 4 * j + 3 := by ring
  rw [e, ← cntO j, ← Finset.sum_range_reflect
    (fun i => if i = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 then 1 else 0) (4 * j + 3)]
  apply Finset.sum_congr rfl
  intro k hk
  have h := Finset.mem_range.mp hk
  rw [(rows j).2]
  unfold sO
  have hc : (0 ≤ ((2 * j + 1 : ℕ) : ℤ) - k + ((2 * j + 1 : ℕ) : ℤ) ∧
      ((2 * j + 1 : ℕ) : ℤ) - k + ((2 * j + 1 : ℕ) : ℤ) ≤ 2 * ((2 * j + 1 : ℕ) : ℤ) ∧
      (((2 * j + 1 : ℕ) : ℤ) - k + ((2 * j + 1 : ℕ) : ℤ) = 0 ∨
        (((2 * j + 1 : ℕ) : ℤ) - k + ((2 * j + 1 : ℕ) : ℤ)) % 4 = 1 ∨
        (((2 * j + 1 : ℕ) : ℤ) - k + ((2 * j + 1 : ℕ) : ℤ)) % 4 = 2)) ↔
      (4 * j + 3 - 1 - k = 0 ∨ (4 * j + 3 - 1 - k) % 4 = 1 ∨ (4 * j + 3 - 1 - k) % 4 = 2) := by
    omega
  by_cases hh : (4 * j + 3 - 1 - k = 0 ∨ (4 * j + 3 - 1 - k) % 4 = 1 ∨ (4 * j + 3 - 1 - k) % 4 = 2)
  · rw [decide_eq_true (hc.mpr hh), if_pos rfl, if_pos hh]
  · rw [decide_eq_false (fun h' => hh (hc.mp h')), if_neg (by simp), if_neg hh]

lemma a_succ (n : ℕ) : a (n + 1) = a n + on (n + 1) := by
  unfold a
  rw [Finset.sum_range_succ]

lemma a_closed (j : ℕ) : 2 * a (2 * j) = 5 * j ^ 2 + 9 * j + 2 ∧
    2 * a (2 * j + 1) = 5 * j ^ 2 + 13 * j + 8 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h1 : a (2 * (j + 1)) = a (2 * j + 1) + on (2 * (j + 1)) := a_succ (2 * j + 1)
    have h2 : a (2 * (j + 1) + 1) = a (2 * (j + 1)) + on (2 * (j + 1) + 1) := a_succ (2 * (j + 1))
    rw [on_even (j + 1)] at h1
    rw [on_odd (j + 1)] at h2
    constructor
    · rw [h1]
      nlinarith [ih.2]
    · rw [h2, h1]
      nlinarith [ih.2]

lemma a_evenQ (j : ℕ) : (a (2 * j) : ℚ) = (5 * (j : ℚ) ^ 2 + 9 * j + 2) / 2 := by
  have h := (a_closed j).1
  have h' : ((2 * a (2 * j) : ℕ) : ℚ) = ((5 * j ^ 2 + 9 * j + 2 : ℕ) : ℚ) := by rw [h]
  push_cast at h'
  linarith

lemma a_oddQ (j : ℕ) : (a (2 * j + 1) : ℚ) = (5 * (j : ℚ) ^ 2 + 13 * j + 8) / 2 := by
  have h := (a_closed j).2
  have h' : ((2 * a (2 * j + 1) : ℕ) : ℚ) = ((5 * j ^ 2 + 13 * j + 8 : ℕ) : ℚ) := by rw [h]
  push_cast at h'
  linarith

lemma rec_big (m : ℕ) : (a (m + 5) : ℤ) =
    a (m + 4) + 2 * a (m + 3) - 2 * a (m + 2) - a (m + 1) + a m := by
  have key : ∀ n : ℕ, ((a n : ℕ) : ℚ) = ((a n : ℤ) : ℚ) := fun n => by push_cast; rfl
  have hq : (a (m + 5) : ℚ) =
      a (m + 4) + 2 * a (m + 3) - 2 * a (m + 2) - a (m + 1) + a m := by
    rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
    · have h5 : (a (2 * i + 5) : ℚ) = _ := a_oddQ (i + 2)
      have h4 : (a (2 * i + 4) : ℚ) = _ := a_evenQ (i + 2)
      have h3 : (a (2 * i + 3) : ℚ) = _ := a_oddQ (i + 1)
      have h2 : (a (2 * i + 2) : ℚ) = _ := a_evenQ (i + 1)
      have h1 : (a (2 * i + 1) : ℚ) = _ := a_oddQ i
      have h0 : (a (2 * i) : ℚ) = _ := a_evenQ i
      rw [h5, h4, h3, h2, h1, h0]
      push_cast
      ring
    · have h5 : (a (2 * i + 1 + 5) : ℚ) = _ := a_evenQ (i + 3)
      have h4 : (a (2 * i + 1 + 4) : ℚ) = _ := a_oddQ (i + 2)
      have h3 : (a (2 * i + 1 + 3) : ℚ) = _ := a_evenQ (i + 2)
      have h2 : (a (2 * i + 1 + 2) : ℚ) = _ := a_oddQ (i + 1)
      have h1 : (a (2 * i + 1 + 1) : ℚ) = _ := a_evenQ (i + 1)
      have h0 : (a (2 * i + 1) : ℚ) = _ := a_oddQ i
      rw [h5, h4, h3, h2, h1, h0]
      push_cast
      ring
  exact_mod_cast hq

lemma a0 : a 0 = 1 := by decide
lemma a1 : a 1 = 4 := by
  have h : 2 * a 1 = 5 * 0 ^ 2 + 13 * 0 + 8 := (a_closed 0).2
  omega
lemma a2 : a 2 = 8 := by
  have h : 2 * a 2 = 5 * 1 ^ 2 + 9 * 1 + 2 := (a_closed 1).1
  omega
lemma a3 : a 3 = 13 := by
  have h : 2 * a 3 = 5 * 1 ^ 2 + 13 * 1 + 8 := (a_closed 1).2
  omega
lemma a4 : a 4 = 20 := by
  have h : 2 * a 4 = 5 * 2 ^ 2 + 9 * 2 + 2 := (a_closed 2).1
  omega

end A265382Corrected

open OMA.S_oeis_a265382 A265382Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a265382.main := by
  have hE : ∀ n : ℕ, Even n → (a n : ℚ) = 1 / 16 * (10 * (n : ℚ) ^ 2 + 36 * n + 16) := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j := ⟨n / 2, by obtain ⟨k, hk⟩ := hn; omega⟩
    rw [a_evenQ]
    push_cast
    ring
  have hO : ∀ n : ℕ, Odd n → (a n : ℚ) = 1 / 16 * (10 * (n : ℚ) ^ 2 + 32 * n + 22) := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := hn
    rw [a_oddQ]
    push_cast
    ring
  refine ⟨?_, hE, hO, ?_, ?_⟩
  · intro n
    rcases Nat.even_or_odd n with h | h
    · rw [hE n h, Even.neg_one_pow h]
      ring
    · rw [hO n h, Odd.neg_one_pow h]
      ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have e1 : m + 5 - 1 = m + 4 := by omega
    have e2 : m + 5 - 2 = m + 3 := by omega
    have e3 : m + 5 - 3 = m + 2 := by omega
    have e4 : m + 5 - 4 = m + 1 := by omega
    have e5 : m + 5 - 5 = m := by omega
    rw [e1, e2, e3, e4, e5]
    exact rec_big m
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) ^ 3 * (1 + X) ^ 2 : ℤ⟦X⟧) =
        1 - X ^ 1 - C 2 * X ^ 2 + C 2 * X ^ 3 + X ^ 4 - X ^ 5 := by
      rw [← hC 2]
      ring
    have h2 : (1 + 3 * X + 2 * X ^ 2 - X ^ 3 : ℤ⟦X⟧) = 1 + C 3 * X ^ 1 + C 2 * X ^ 2 - X ^ 3 := by
      rw [← hC 2, ← hC 3]
      ring
    rw [h1, h2, mul_sub, mul_add, mul_add, mul_sub, mul_sub, mul_one,
      mul_left_comm (mk fun n => (a n : ℤ)) (C 2) (X ^ 2),
      mul_left_comm (mk fun n => (a n : ℤ)) (C 2) (X ^ 3)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
      coeff_mk]
    rcases Nat.lt_or_ge n 5 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3, a4]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have e1 : m + 5 - 1 = m + 4 := by omega
      have e2 : m + 5 - 2 = m + 3 := by omega
      have e3 : m + 5 - 3 = m + 2 := by omega
      have e4 : m + 5 - 4 = m + 1 := by omega
      have e5 : m + 5 - 5 = m := by omega
      simp only [e1, e2, e3, e4, e5]
      have hr := rec_big m
      simp
      linarith

