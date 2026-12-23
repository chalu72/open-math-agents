import OMAStatements.S_mo_247688

import Mathlib

/-!
# MathOverflow 247688 with support in the unit ball: no dimension-free bound

For a smooth K with support in the closed unit ball of ℝ^d, integration by parts in each coordinate gives
∫ x_i ∂_i K = −∫ K, hence ∫ DK(x)(x) dx = −d ∫ K. Since |DK(x)(x)| ≤ ‖DK(x)‖ on the unit ball and DK = 0 outside the
support, d ∫ K ≤ ∫ ‖DK‖. With ∫ K = 1 the gradient integral is at least d, so no constant C works for d > C. Radiality
and K ≥ 0 are not used.
-/

namespace Mo247688Changed
open OMA.S_mo_247688 MeasureTheory
open scoped ContDiff

/-- Integration by parts in one coordinate. -/
theorem p177_coord {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ) (hK : ContDiff ℝ ∞ K)
    (hc : HasCompactSupport K) (i : Fin d) :
    MeasureTheory.Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        x i * fderiv ℝ K x (EuclideanSpace.single i (1 : ℝ))) ∧
      (∫ x : EuclideanSpace ℝ (Fin d), x i * fderiv ℝ K x (EuclideanSpace.single i (1 : ℝ))) =
        - ∫ x, K x := by
  have hP : ∀ x : EuclideanSpace ℝ (Fin d),
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x = x i := fun _ => rfl
  have hPe : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (EuclideanSpace.single i (1 : ℝ)) = 1 := by
    rw [hP]; simp
  have hPc : Continuous (fun x : EuclideanSpace ℝ (Fin d) => x i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous
  have hd : Continuous (fun x => fderiv ℝ K x (EuclideanSpace.single i (1 : ℝ))) :=
    (hK.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport (fun x => fderiv ℝ K x (EuclideanSpace.single i (1 : ℝ))) :=
    hc.fderiv_apply (𝕜 := ℝ) _
  have h1 : MeasureTheory.Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      x i * fderiv ℝ K x (EuclideanSpace.single i (1 : ℝ))) :=
    (hPc.mul hd).integrable_of_hasCompactSupport hdc.mul_left
  have h2 : MeasureTheory.Integrable (fun x : EuclideanSpace ℝ (Fin d) => x i * K x) :=
    (hPc.mul hK.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h3 : MeasureTheory.Integrable K := hK.continuous.integrable_of_hasCompactSupport hc
  refine ⟨h1, ?_⟩
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))))
    (f := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) (g := K)
    (v := EuclideanSpace.single i (1 : ℝ))
    (by simp only [ContinuousLinearMap.fderiv, hPe, one_mul]; exact h3) h1 h2
    (fun x _ => ContinuousLinearMap.differentiableAt _)
    (fun x _ => (hK.differentiable (by simp)).differentiableAt)
  simp only [ContinuousLinearMap.fderiv, hPe, one_mul] at key
  exact key

/-- Euler identity for the radial derivative, in coordinates. -/
theorem p177_sum {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i, x i * L (EuclideanSpace.single i (1 : ℝ)) = L x := by
  have hx : x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

/-- For a smooth function supported in the closed unit ball the gradient integral is at least
`d` times the integral. -/
theorem p177_lower {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ) (hK : ContDiff ℝ ∞ K)
    (hc : HasCompactSupport K) (hs : tsupport K ⊆ Metric.closedBall 0 1)
    (hi : MeasureTheory.Integrable (fun x => ‖fderiv ℝ K x‖)) :
    (d : ℝ) * (∫ x, K x) ≤ ∫ x, ‖fderiv ℝ K x‖ := by
  have hsum : (∫ x, fderiv ℝ K x x) = -((d : ℝ) * ∫ x, K x) := by
    calc (∫ x, fderiv ℝ K x x)
        = ∫ x : EuclideanSpace ℝ (Fin d),
            ∑ i, x i * fderiv ℝ K x (EuclideanSpace.single i (1 : ℝ)) := by
          simp only [p177_sum]
      _ = ∑ i : Fin d, ∫ x : EuclideanSpace ℝ (Fin d),
            x i * fderiv ℝ K x (EuclideanSpace.single i (1 : ℝ)) :=
          MeasureTheory.integral_finsetSum _ fun i _ => (p177_coord K hK hc i).1
      _ = ∑ _i : Fin d, -∫ x, K x :=
          Finset.sum_congr rfl fun i _ => (p177_coord K hK hc i).2
      _ = -((d : ℝ) * ∫ x, K x) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg]
  have hpt : ∀ x, ‖fderiv ℝ K x x‖ ≤ ‖fderiv ℝ K x‖ := by
    intro x
    by_cases hx : x ∈ tsupport K
    · have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hs hx)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hx1)
    · have h0 : fderiv ℝ K x = 0 := by
        by_contra hne
        exact hx (support_fderiv_subset ℝ (Function.mem_support.mpr hne))
      rw [h0]; simp
  have hb := MeasureTheory.norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hpt)
  rw [hsum, norm_neg] at hb
  exact (le_abs_self _).trans hb

end Mo247688Changed

open scoped ContDiff in
open OMA.S_mo_247688 Mo247688Changed MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247688.main) := by
  rintro ⟨C, _, h⟩
  obtain ⟨d, hd⟩ := exists_nat_gt C
  obtain ⟨K, _, _, hK, hc, hs, _, h1, hi, hC⟩ := h d
  have hl := p177_lower K hK hc hs hi
  rw [h1, mul_one] at hl
  exact absurd (hl.trans hC) (not_le.mpr hd)
