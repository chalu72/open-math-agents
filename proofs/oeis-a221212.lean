import OMAStatements.S_oeis_a221212

import Mathlib

/-!
# OEIS A221212 (rounded areas in the unit golden spiral): recurrence for n > 9 and g.f.

With `e j = L(2 j)` (Lucas numbers, `e (j + 2) = 3 e (j + 1) - e j`) one has
`φ ^ (2 j) + ψ ^ (2 j) = e j` (`lucas`). For `j ≥ 1`, `x (2 j) = φ ^ (2 j)`, and
`x (2 k + 5) = φ ^ (2 k + 4) + φ ^ (2 k + 2)`. Since `0.38 < ψ ^ 2 < 0.385`, rounding gives
`a (2 j) = e j` for `j ≥ 1` and `a (2 k + 5) = e (k + 2) + e (k + 1)` for `k ≥ 1`, while
`a 5 = 9` (not 10, because `ψ ^ 4 + ψ ^ 2 > 1 / 2`). The recurrence for `n > 9` and the
coefficients of the generating function follow.
-/

namespace A221212Corrected
open OMA.S_oeis_a221212 PowerSeries

/-- `e j = L(2 j)`, the Lucas numbers of even index. -/
def e : ℕ → ℤ
  | 0 => 2
  | 1 => 3
  | j + 2 => 3 * e (j + 1) - e j

lemma e_rec (j : ℕ) : e (j + 2) = 3 * e (j + 1) - e j := by rw [e]

lemma e2 : e 2 = 7 := by norm_num [e]
lemma e3 : e 3 = 18 := by norm_num [e]
lemma e4 : e 4 = 47 := by norm_num [e]

lemma sqrt5_lo : (2.23 : ℝ) < √5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

lemma sqrt5_hi : √5 < (2.24 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma psi_eq : Real.goldenConj = (1 - √5) / 2 := rfl
lemma phi_eq : Real.goldenRatio = (1 + √5) / 2 := rfl

/-- `Real.goldenConj ^ 2` lies in `(0.38, 0.385)`. -/
lemma q_lo : (0.38 : ℝ) < Real.goldenConj ^ 2 := by
  rw [Real.goldenConj_sq, psi_eq]
  linarith [sqrt5_hi]

lemma q_hi : Real.goldenConj ^ 2 < (0.385 : ℝ) := by
  rw [Real.goldenConj_sq, psi_eq]
  linarith [sqrt5_lo]

lemma lucas (j : ℕ) : Real.goldenRatio ^ (2 * j) + Real.goldenConj ^ (2 * j) = (e j : ℝ) := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [e]
  | one =>
    have h1 := Real.goldenRatio_sq
    have h2 := Real.goldenConj_sq
    have h3 := Real.goldenRatio_add_goldenConj
    norm_num [e]
    linarith
  | more j ih0 ih1 =>
    have h1 := Real.goldenRatio_sq
    have h2 := Real.goldenConj_sq
    rw [e_rec]
    push_cast
    linear_combination 3 * ih1 - ih0 + (Real.goldenRatio ^ (2 * j) * (Real.goldenRatio ^ 2 + Real.goldenRatio - 1)) * h1 +
      (Real.goldenConj ^ (2 * j) * (Real.goldenConj ^ 2 + Real.goldenConj - 1)) * h2

lemma psi_pow_pos (j : ℕ) : 0 < Real.goldenConj ^ (2 * j) := by
  rw [pow_mul]
  exact pow_pos (by linarith [q_lo]) j

lemma psi_pow_le (i j : ℕ) (h : i ≤ j) : Real.goldenConj ^ (2 * j) ≤ Real.goldenConj ^ (2 * i) := by
  rw [pow_mul, pow_mul]
  exact pow_le_pow_of_le_one (by linarith [q_lo]) (by linarith [q_hi]) h

lemma round_sub (z : ℤ) (δ : ℝ) (h0 : -1 / 2 < δ) (h1 : δ ≤ 1 / 2) : round ((z : ℝ) - δ) = z := by
  rw [round_eq_iff, Set.mem_Ico]
  constructor <;> linarith

lemma x_even (j : ℕ) (hj : 1 ≤ j) : x (2 * j) = Real.goldenRatio ^ (2 * j) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · show Real.goldenRatio + 1 = Real.goldenRatio ^ 2
    rw [Real.goldenRatio_sq]
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have e1 : 2 * (i + 1 + 1) = 2 * i + 4 := by ring
    rw [e1, x, if_pos (by omega)]
    have h : Real.goldenRatio * (Nat.fib (2 * i + 4) : ℝ) + Nat.fib (2 * i + 3) = Real.goldenRatio ^ (2 * i + 4) :=
      Real.goldenRatio_mul_fib_succ_add_fib (2 * i + 3)
    linarith

lemma x_odd (k : ℕ) : x (2 * k + 5) = Real.goldenRatio ^ (2 * (k + 2)) + Real.goldenRatio ^ (2 * (k + 1)) := by
  have h : x (2 * k + 5) = x (2 * k + 4) + x (2 * k + 2) := by
    show x ((2 * k + 1) + 4) = _
    rw [x, if_neg (by omega)]
  have e1 : 2 * k + 4 = 2 * (k + 2) := by ring
  have e2 : 2 * k + 2 = 2 * (k + 1) := by ring
  rw [h, e1, e2, x_even _ (by omega), x_even _ (by omega)]

lemma a_even (j : ℕ) (hj : 1 ≤ j) : a (2 * j) = e j := by
  unfold a
  have h : x (2 * j) = (e j : ℝ) - Real.goldenConj ^ (2 * j) := by
    rw [x_even j hj]
    linarith [lucas j]
  rw [h]
  apply round_sub
  · linarith [psi_pow_pos j]
  · have := psi_pow_le 1 j hj
    have h5 : Real.goldenConj ^ (2 * 1) = Real.goldenConj ^ 2 := by ring
    linarith [q_hi]

lemma a_odd (k : ℕ) (hk : 1 ≤ k) : a (2 * k + 5) = e (k + 2) + e (k + 1) := by
  unfold a
  have h : x (2 * k + 5) = ((e (k + 2) + e (k + 1) : ℤ) : ℝ) -
      (Real.goldenConj ^ (2 * (k + 2)) + Real.goldenConj ^ (2 * (k + 1))) := by
    rw [x_odd]
    push_cast
    linarith [lucas (k + 2), lucas (k + 1)]
  rw [h]
  have h1 := psi_pow_le 2 (k + 2) (by omega)
  have h3 := psi_pow_le 2 (k + 1) (by omega)
  have h4 : Real.goldenConj ^ (2 * 2) = Real.goldenConj ^ 2 * Real.goldenConj ^ 2 := by ring
  have hq := q_hi
  have hq0 := q_lo
  apply round_sub
  · linarith [psi_pow_pos (k + 2), psi_pow_pos (k + 1)]
  · have : Real.goldenConj ^ 2 * Real.goldenConj ^ 2 ≤ 0.385 * 0.385 := by nlinarith
    linarith

lemma a0 : a 0 = 0 := by simp [a, x]
lemma a1 : a 1 = 1 := by simp [a, x]
lemma a2 : a 2 = 3 := a_even 1 le_rfl
lemma a3 : a 3 = 4 := by
  unfold a
  show round (Real.goldenRatio + 2) = 4
  rw [round_eq_iff, Set.mem_Ico, phi_eq]
  constructor <;> push_cast <;> linarith [sqrt5_lo, sqrt5_hi]
lemma a4 : a 4 = 7 := by rw [show (4 : ℕ) = 2 * 2 from rfl, a_even 2 (by norm_num), e2]
lemma a5 : a 5 = 9 := by
  unfold a
  have h : x 5 = ((9 : ℤ) : ℝ) - (Real.goldenConj ^ (2 * 2) + Real.goldenConj ^ (2 * 1) - 1) := by
    have := x_odd 0
    have l2 := lucas 2
    have l1 := lucas 1
    rw [e2] at l2
    have e1' : e 1 = 3 := rfl
    rw [e1'] at l1
    push_cast at l1 l2 ⊢
    norm_num at this
    linarith [Real.goldenRatio_sq, Real.goldenConj_sq]
  rw [h]
  have h4 : Real.goldenConj ^ (2 * 2) = Real.goldenConj ^ 2 * Real.goldenConj ^ 2 := by ring
  have h5 : Real.goldenConj ^ (2 * 1) = Real.goldenConj ^ 2 := by ring
  have hq := q_hi
  have hq0 := q_lo
  apply round_sub
  · have : (0.38 : ℝ) * 0.38 ≤ Real.goldenConj ^ 2 * Real.goldenConj ^ 2 := by nlinarith
    linarith
  · have : Real.goldenConj ^ 2 * Real.goldenConj ^ 2 ≤ 0.385 * 0.385 := by nlinarith
    linarith
lemma a6 : a 6 = 18 := by rw [show (6 : ℕ) = 2 * 3 from rfl, a_even 3 (by norm_num), e3]
lemma a7 : a 7 = 25 := by
  rw [show (7 : ℕ) = 2 * 1 + 5 from rfl, a_odd 1 le_rfl, e3, e2]
  norm_num
lemma a8 : a 8 = 47 := by rw [show (8 : ℕ) = 2 * 4 from rfl, a_even 4 (by norm_num), e4]
lemma a9 : a 9 = 65 := by
  rw [show (9 : ℕ) = 2 * 2 + 5 from rfl, a_odd 2 (by norm_num), e4, e3]
  norm_num

lemma rec_big (m : ℕ) : a (m + 10) = 3 * a (m + 8) - a (m + 6) := by
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · have e1 : 2 * i + 10 = 2 * (i + 5) := by ring
    have e2 : 2 * i + 8 = 2 * (i + 4) := by ring
    have e3 : 2 * i + 6 = 2 * (i + 3) := by ring
    rw [e1, e2, e3, a_even _ (by omega), a_even _ (by omega), a_even _ (by omega)]
    exact e_rec (i + 3)
  · have e1 : 2 * i + 1 + 10 = 2 * (i + 3) + 5 := by ring
    have e2 : 2 * i + 1 + 8 = 2 * (i + 2) + 5 := by ring
    have e3 : 2 * i + 1 + 6 = 2 * (i + 1) + 5 := by ring
    rw [e1, e2, e3, a_odd _ (by omega), a_odd _ (by omega), a_odd _ (by omega)]
    have r1 := e_rec (i + 3)
    have r2 := e_rec (i + 2)
    linarith

end A221212Corrected

open OMA.S_oeis_a221212 A221212Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a221212.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    have e1 : m + 10 - 2 = m + 8 := by omega
    have e2 : m + 10 - 4 = m + 6 := by omega
    rw [e1, e2]
    exact rec_big m
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((X ^ 2 - X - 1) * (X ^ 2 + X - 1) : ℤ⟦X⟧) = 1 - C 3 * X ^ 2 + X ^ 4 := by
      rw [← hC 3]
      ring
    have h2 : (- X * (X + 1) * (X ^ 7 - X ^ 6 - X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 - 2 * X - 1) : ℤ⟦X⟧) =
        X ^ 1 + C 3 * X ^ 2 + X ^ 3 - C 2 * X ^ 4 - C 2 * X ^ 5 + C 2 * X ^ 7 - X ^ 9 := by
      rw [← hC 2, ← hC 3]
      ring
    rw [h1, h2, mul_add, mul_sub, mul_one,
      mul_left_comm (mk fun n => (a n : ℤ)) (C 3) (X ^ 2)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_X_pow, coeff_mk]
    rcases Nat.lt_or_ge n 10 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      have e1 : m + 10 - 2 = m + 8 := by omega
      have e2 : m + 10 - 4 = m + 6 := by omega
      simp only [e1, e2]
      rw [rec_big m]
      simp

