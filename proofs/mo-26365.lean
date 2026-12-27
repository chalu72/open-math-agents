import OMAStatements.S_mo_26365

import Mathlib

/-!
# Projected Jacobi iteration converges for strictly row diagonally dominant matrices

Put r_i = (∑_{j ≠ i} |A i j|) / |A i i| < 1 and K = max_i r_i < 1. Coordinatewise
|jacobi A b x i - jacobi A b y i| ≤ r_i * dist x y in the sup distance, and t ↦ max t 0 is 1-Lipschitz, so
`projection ∘ jacobi A b` is a contraction with constant K on a complete space; its iterates converge to the
fixed point from every start.
-/

namespace Mo26365Corrected
open OMA.S_mo_26365 Filter
open scoped Topology

theorem p419_coord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x y : Fin n → ℝ) (i : Fin n) :
    |OMA.S_mo_26365.jacobi A b x i - OMA.S_mo_26365.jacobi A b y i| ≤
      (∑ j ∈ Finset.univ.erase i, |A i j|) / |A i i| * dist x y := by
  have h1 : OMA.S_mo_26365.jacobi A b x i - OMA.S_mo_26365.jacobi A b y i =
      (∑ j ∈ Finset.univ.erase i, A i j * (y j - x j)) / A i i := by
    unfold OMA.S_mo_26365.jacobi
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hd : ∀ j, |y j - x j| ≤ dist x y := by
    intro j
    have h := dist_le_pi_dist y x j
    rw [Real.dist_eq, dist_comm y x] at h
    exact h
  rw [h1, abs_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  calc |∑ j ∈ Finset.univ.erase i, A i j * (y j - x j)|
      ≤ ∑ j ∈ Finset.univ.erase i, |A i j * (y j - x j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * dist x y :=
        Finset.sum_le_sum (fun j _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hd j) (abs_nonneg _))
    _ = (∑ j ∈ Finset.univ.erase i, |A i j|) * dist x y := (Finset.sum_mul _ _ _).symm

theorem p419_contracting {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i|) :
    ∃ K : NNReal, ContractingWith K (OMA.S_mo_26365.projection ∘ OMA.S_mo_26365.jacobi A b) := by
  let r : Fin n → NNReal :=
    fun i => Real.toNNReal ((∑ j ∈ Finset.univ.erase i, |A i j|) / |A i i|)
  have hK : Finset.univ.sup r < 1 := by
    refine (Finset.sup_lt_iff ?_).2 (fun i _ => ?_)
    · rw [bot_eq_zero]
      exact zero_lt_one
    · have hpos : 0 < |A i i| :=
        lt_of_le_of_lt (Finset.sum_nonneg (fun j _ => abs_nonneg (A i j))) (hdom i)
      exact Real.toNNReal_lt_one.2 ((div_lt_one hpos).2 (hdom i))
  refine ⟨Finset.univ.sup r, hK, LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
  refine (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).2 (fun i => ?_)
  have hle : (∑ j ∈ Finset.univ.erase i, |A i j|) / |A i i| ≤ ((Finset.univ.sup r : NNReal) : ℝ) :=
    (Real.le_coe_toNNReal _).trans
      (NNReal.coe_le_coe.2 (Finset.le_sup (f := r) (Finset.mem_univ i)))
  rw [Real.dist_eq]
  calc |max (OMA.S_mo_26365.jacobi A b x i) 0 - max (OMA.S_mo_26365.jacobi A b y i) 0|
      ≤ |OMA.S_mo_26365.jacobi A b x i - OMA.S_mo_26365.jacobi A b y i| :=
        abs_max_sub_max_le_abs _ _ _
    _ ≤ (∑ j ∈ Finset.univ.erase i, |A i j|) / |A i i| * dist x y := p419_coord A b x y i
    _ ≤ ((Finset.univ.sup r : NNReal) : ℝ) * dist x y :=
        mul_le_mul_of_nonneg_right hle dist_nonneg

end Mo26365Corrected

open scoped Topology in
open OMA.S_mo_26365 Mo26365Corrected Filter in
theorem OMA.solution : type_of% @OMA.S_mo_26365.main := by
  intro n A b hdom x _
  obtain ⟨K, hK⟩ := p419_contracting A b hdom
  exact ⟨_, ContractingWith.tendsto_iterate_fixedPoint hK x⟩
