import OMAStatements.S_oeis_a140356

import Mathlib

/-!
# OEIS A140356: sum 1/C(n,m) - (1/e) sum 1/T(n,m) → 0

The row splits into two halves indexed by k = min(m, n - m); on each half the sum of 1/C(n,k) tends to 1 (the terms
with k ≥ 2 are at most 4/n²) and the sum of 1/k! tends to e.
-/

namespace A140356Corrected
open OMA.S_oeis_a140356 Filter Topology

theorem a140356_split (n : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.range (n + 1), (if m ≤ n / 2 then f m else f (n - m)) =
      ∑ k ∈ Finset.range (n / 2 + 1), f k + ∑ k ∈ Finset.range (n - n / 2), f k := by
  rw [show Finset.range (n + 1) = Finset.range ((n / 2 + 1) + (n - n / 2)) by
    congr 1; omega, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [if_pos (by omega)]
  · rw [← Finset.sum_range_reflect f (n - n / 2)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [if_neg (by omega)]
    congr 1
    omega

theorem a140356_choose_two (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith [ih]

theorem a140356_choose_mono (n k : ℕ) (h2 : 2 ≤ k) (hk : k ≤ n / 2) :
    n.choose 2 ≤ n.choose k := by
  induction k, h2 using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk2 ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem a140356_choose_ge (n k : ℕ) (hn : 2 ≤ n) (h2 : 2 ≤ k) (hk : k ≤ n / 2) :
    (n : ℝ) ^ 2 / 4 ≤ (n.choose k : ℝ) := by
  have h1 : ((n.choose 2 : ℕ) : ℝ) ≤ (n.choose k : ℝ) := by
    exact_mod_cast a140356_choose_mono n k h2 hk
  have h3 : (2 : ℝ) * (n.choose 2 : ℕ) + n = n * n := by
    exact_mod_cast a140356_choose_two n
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem a140356_bound (n L : ℕ) (hn : 4 ≤ n) (hL2 : 2 ≤ L) (hL : L ≤ n / 2 + 1) :
    1 ≤ ∑ k ∈ Finset.range L, 1 / (n.choose k : ℝ) ∧
      ∑ k ∈ Finset.range L, 1 / (n.choose k : ℝ) ≤ 1 + 5 / n := by
  obtain ⟨j, rfl⟩ : ∃ j, L = j + 2 := ⟨L - 2, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, zero_add]
  have hnpos : (0 : ℝ) < n := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hS0 : 0 ≤ ∑ i ∈ Finset.range j, 1 / (n.choose (i + 1 + 1) : ℝ) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hS1 : ∑ i ∈ Finset.range j, 1 / (n.choose (i + 1 + 1) : ℝ) ≤
      ∑ i ∈ Finset.range j, 1 / ((n : ℝ) ^ 2 / 4) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    apply one_div_le_one_div_of_le (by positivity)
    exact a140356_choose_ge n (i + 1 + 1) (by omega) (by omega) (by omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hS1
  have hj : (j : ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
  have hS2 : (j : ℝ) * (1 / ((n : ℝ) ^ 2 / 4)) ≤ 4 / n := by
    rw [show (1 : ℝ) / ((n : ℝ) ^ 2 / 4) = 4 / n / n by field_simp]
    rw [mul_div_assoc', div_le_iff₀ hnpos]
    have : (0 : ℝ) ≤ 4 / n := by positivity
    nlinarith
  have h5 : (5 : ℝ) / n = 1 / n + 4 / n := by ring
  constructor <;> linarith

theorem a140356_A (L : ℕ → ℕ) (hL : ∀ n, 4 ≤ n → 2 ≤ L n ∧ L n ≤ n / 2 + 1) :
    Tendsto (fun n => ∑ k ∈ Finset.range (L n), 1 / (n.choose k : ℝ)) atTop (𝓝 1) := by
  have hup : Tendsto (fun n : ℕ => (1 : ℝ) + 5 / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (5 : ℝ)).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn
    exact (a140356_bound n (L n) hn (hL n hn).1 (hL n hn).2).1
  · filter_upwards [eventually_ge_atTop 4] with n hn
    exact (a140356_bound n (L n) hn (hL n hn).1 (hL n hn).2).2

theorem a140356_E :
    Tendsto (fun N => ∑ k ∈ Finset.range N, 1 / (k.factorial : ℝ)) atTop
      (𝓝 (Real.exp 1)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).tendsto_sum_nat
  rw [Real.exp_eq_exp_ℝ]
  simpa using h

theorem a140356_G (L : ℕ → ℕ) (hL : ∀ n, 4 ≤ n → 2 ≤ L n ∧ L n ≤ n / 2 + 1)
    (hT : Tendsto L atTop atTop) :
    Tendsto (fun n => ∑ k ∈ Finset.range (L n),
      (1 / (n.choose k : ℝ) - 1 / (Real.exp 1 * (k.factorial : ℝ)))) atTop (𝓝 0) := by
  have h := (a140356_A L hL).sub ((a140356_E.comp hT).const_mul (Real.exp 1)⁻¹)
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  rw [inv_mul_cancel₀ he, sub_self] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [mul_one_div, div_mul_eq_div_div, one_div]

theorem a140356_rowSum (n : ℕ) : rowSum n =
    ∑ k ∈ Finset.range (n / 2 + 1),
      (1 / (n.choose k : ℝ) - 1 / (Real.exp 1 * (k.factorial : ℝ))) +
    ∑ k ∈ Finset.range (n - n / 2),
      (1 / (n.choose k : ℝ) - 1 / (Real.exp 1 * (k.factorial : ℝ))) := by
  rw [← a140356_split n (fun k => 1 / (n.choose k : ℝ) - 1 / (Real.exp 1 * (k.factorial : ℝ)))]
  unfold rowSum
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  unfold summand triangle
  split_ifs with h
  · rfl
  · rw [Nat.choose_symm (by omega)]

end A140356Corrected

open OMA.S_oeis_a140356 A140356Corrected Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a140356.main := by
  unfold conjecture
  have h1 := a140356_G (fun n => n / 2 + 1) (fun n _ => ⟨by omega, le_rfl⟩)
    (tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun n hn => by omega⟩)
  have h2 := a140356_G (fun n => n - n / 2) (fun n hn => ⟨by omega, by omega⟩)
    (tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun n hn => by omega⟩)
  have h := h1.add h2
  rw [add_zero] at h
  exact h.congr fun n => (a140356_rowSum n).symm
