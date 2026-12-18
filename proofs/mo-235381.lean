import OMAStatements.S_mo_235381

import Mathlib

/-!
# MathOverflow 235381: the ground-state energy over smooth test functions is 1-Lipschitz in the bounded potential

For a normalised test function the potential terms of V and W differ by at most the sup norm of V - W.
-/

namespace MO235381Corrected
open OMA.S_mo_235381 MeasureTheory Set
open scoped BoundedContinuousFunction

-- u ^ 2 is integrable for every test function (continuous with compact support).
theorem mo235381_sq_int {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : u ∈ tests n) :
    MeasureTheory.Integrable (fun x => u x ^ 2) := by
  have hc : Continuous u := hu.1.continuous
  apply Continuous.integrable_of_hasCompactSupport (hc.pow 2)
  rw [sq]; exact hu.2.1.mul_left

-- V * u ^ 2 is integrable since V is bounded.
theorem mo235381_pot_int {n : ℕ} (V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : u ∈ tests n) : MeasureTheory.Integrable (fun x => V x * u x ^ 2) :=
  (mo235381_sq_int hu).bdd_mul V.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => V.norm_coe_le_norm x)

-- Since the integral of u ^ 2 is 1, the potential energy changes by at most the sup norm.
theorem mo235381_pot_le {n : ℕ} (V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : u ∈ tests n) : (∫ x, V x * u x ^ 2) ≤ (∫ x, W x * u x ^ 2) + ‖V - W‖ := by
  have h1 : (∫ x, V x * u x ^ 2) - ∫ x, W x * u x ^ 2 = ∫ x, (V x - W x) * u x ^ 2 := by
    rw [← MeasureTheory.integral_sub (mo235381_pot_int V hu) (mo235381_pot_int W hu)]
    congr 1; ext x; ring
  have h2 : (∫ x, (V x - W x) * u x ^ 2) ≤ ∫ x, ‖V - W‖ * u x ^ 2 := by
    apply MeasureTheory.integral_mono
    · have := (mo235381_pot_int V hu).sub (mo235381_pot_int W hu)
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply]; ring
    · exact (mo235381_sq_int hu).const_mul _
    · intro x
      have hx : V x - W x ≤ ‖V - W‖ := by
        have := (V - W).norm_coe_le_norm x
        simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply] at this
        exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using this)
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  rw [MeasureTheory.integral_const_mul, hu.2.2, mul_one] at h2
  linarith

-- The Rayleigh quotients are bounded below by minus the sup norm of V.
theorem mo235381_bdd {n : ℕ} (V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    BddBelow ((fun u : EuclideanSpace ℝ (Fin n) → ℝ =>
      (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2) '' tests n) := by
  refine ⟨-‖V‖, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have h0 := mo235381_pot_le (0 : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) V hu
  have hg : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := MeasureTheory.integral_nonneg fun x => sq_nonneg _
  simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, zero_mul,
    MeasureTheory.integral_zero, zero_sub, norm_neg] at h0
  linarith

theorem mo235381_one_side (n : ℕ) (hn : (tests n).Nonempty) (V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    ground n V ≤ ground n W + ‖V - W‖ := by
  have hne : ((fun u : EuclideanSpace ℝ (Fin n) → ℝ =>
      (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, W x * u x ^ 2) '' tests n).Nonempty := hn.image _
  rw [← sub_le_iff_le_add]
  apply le_csInf hne
  rintro _ ⟨u, hu, rfl⟩
  rw [sub_le_iff_le_add]
  have h1 : ground n V ≤ (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2 :=
    csInf_le (mo235381_bdd V) ⟨u, hu, rfl⟩
  have h2 := mo235381_pot_le V W hu
  linarith

end MO235381Corrected

open scoped BoundedContinuousFunction in
open OMA.S_mo_235381 MO235381Corrected MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_235381.main := by
  intro n hn V W
  rw [abs_le]
  have a := mo235381_one_side n hn V W
  have b := mo235381_one_side n hn W V
  rw [norm_sub_rev] at b
  constructor <;> linarith
