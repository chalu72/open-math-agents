import OMAStatements.S_mo_202294

import Mathlib

/-!
# No nonzero harmonic function on the upper half-plane is square-integrable for hyperbolic area

Let u be C² and harmonic on the half-plane and equal almost everywhere to an element of L² of hyperbolic area.
The mean value property on circles gives 2π‖u z‖² ≤ ∫₀^{2π} ‖u (z + r e^{iθ})‖² dθ; integrating in r,
π R² ‖u z‖² ≤ ∫ over D(z, R) of ‖u‖² dx dy. With R = im z / 2 and dx dy ≤ (3 im z / 2)² dμ on that disc,
‖u z‖² ≤ (9/π) ν(D(z, im z / 2)), ν = ‖u‖² dμ a finite measure. The sets {|re| > n or im > n or n · im < 1}
decrease to the empty set, so ‖u‖ is small outside a compact rectangle; hence ‖u‖ attains its maximum M on the
half-plane. Equality in the circle inequality at a maximum point forces ‖u‖ = M on the vertical ray above it,
which leaves every rectangle; so M = 0.

Hence every T v vanishes, T = 0, and T is not injective, because the constant function 1 lies in `induced`.
-/

namespace Mo202294Corrected
open OMA.S_mo_202294
open scoped Topology MeasureTheory

theorem p406_dd (u : ℂ → ℂ) (z a : ℂ) (hu : ContDiffAt ℝ 2 u z) :
    deriv (fun x : ℝ => deriv (fun t : ℝ => u (z + (t : ℂ) * a)) x) 0
      = iteratedFDeriv ℝ 2 u z ![a, a] := by
  have hγ : ∀ x : ℝ, HasDerivAt (fun t : ℝ => z + (t : ℂ) * a) a x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => ((t : ℂ))) 1 x := by
      simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id x).ofReal_comp
    have h2 := (h1.mul_const a).const_add z
    simpa only [hasDerivAt_const_add_iff, one_mul] using h2
  have hz0 : (fun t : ℝ => z + (t : ℂ) * a) 0 = z := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
  have hev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ u w :=
    (hu.eventually (by norm_num)).mono fun w hw => hw.differentiableAt (by norm_num)
  have hev2 : ∀ᶠ x : ℝ in 𝓝 0, DifferentiableAt ℝ u (z + (x : ℂ) * a) := by
    have h1 : Filter.Tendsto (fun t : ℝ => z + (t : ℂ) * a) (𝓝 0) (𝓝 z) := by
      have h2 := (hγ 0).continuousAt.tendsto
      simpa only [Complex.ofReal_zero, zero_mul, add_zero] using h2
    exact h1.eventually hev
  have hinner : (fun x : ℝ => deriv (fun t : ℝ => u (z + (t : ℂ) * a)) x)
      =ᶠ[𝓝 0] fun x : ℝ => fderiv ℝ u (z + (x : ℂ) * a) a := by
    filter_upwards [hev2] with x hx
    exact (hx.hasFDerivAt.comp_hasDerivAt x (hγ x)).deriv
  rw [hinner.deriv_eq]
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd' : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z)
      ((fun t : ℝ => z + (t : ℂ) * a) 0) := by
    rw [hz0]; exact hd.hasFDerivAt
  have h3 := hd'.comp_hasDerivAt (0 : ℝ) (hγ 0)
  have h4 := h3.clm_apply (hasDerivAt_const (0 : ℝ) a)
  rw [iteratedFDeriv_two_apply]
  have h5 := h4.deriv
  simpa only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Function.comp_apply, Complex.ofReal_zero, zero_mul, add_zero, map_zero] using h5

theorem p406_harm (u : ℂ → ℂ) (hC : ContDiffOn ℝ 2 u {z : ℂ | 0 < z.im})
    (hL : ∀ z : ℂ, 0 < z.im → z.im^2 *
      (deriv (fun x : ℝ => deriv (fun t : ℝ => u (z + (t : ℂ))) x) 0 +
       deriv (fun y : ℝ => deriv (fun t : ℝ => u (z + (t : ℂ)*Complex.I)) y) 0) = 0) :
    InnerProductSpace.HarmonicOnNhd u {z : ℂ | 0 < z.im} := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hcd : ∀ w ∈ {z : ℂ | 0 < z.im}, ContDiffAt ℝ 2 u w :=
    fun w hw => hC.contDiffAt (hopen.mem_nhds hw)
  intro z hz
  refine ⟨hcd z hz, ?_⟩
  filter_upwards [hopen.mem_nhds hz] with w hw
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  have h1 := p406_dd u w 1 (hcd w hw)
  have h2 := p406_dd u w Complex.I (hcd w hw)
  simp only [mul_one] at h1
  have h3 := hL w hw
  rw [h1, h2] at h3
  simp only [Pi.zero_apply]
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd (by exact_mod_cast h : w.im ^ 2 = 0) (pow_ne_zero 2 (ne_of_gt hw))
  · exact h

theorem p406_mem (z : ℂ) (r : ℝ) (hr : |r| < z.im) (w : ℂ)
    (hw : w ∈ Metric.closedBall z |r|) : w ∈ {z : ℂ | 0 < z.im} := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have h2 := Complex.abs_im_le_norm (w - z)
  rw [Complex.sub_im] at h2
  have h3 := abs_le.mp (h2.trans hw)
  show 0 < w.im
  linarith [h3.1]

theorem p406_circ_mem (z : ℂ) (r : ℝ) (hr : |r| < z.im) (θ : ℝ) :
    circleMap z r θ ∈ {z : ℂ | 0 < z.im} :=
  p406_mem z r hr _ (by
    rw [Metric.mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero])

theorem p406_cont (u : ℂ → ℂ) (hc : ContinuousOn u {z : ℂ | 0 < z.im}) (z : ℂ) (r : ℝ)
    (hr : |r| < z.im) : Continuous (fun θ : ℝ => ‖u (circleMap z r θ)‖) :=
  (hc.comp_continuous (continuous_circleMap z r) (fun θ => p406_circ_mem z r hr θ)).norm

theorem p406_int_norm (u : ℂ → ℂ)
    (hH : InnerProductSpace.HarmonicOnNhd u {z : ℂ | 0 < z.im})
    (z : ℂ) (r : ℝ) (hr : |r| < z.im) :
    2 * Real.pi * ‖u z‖ ≤ ∫ θ in (0:ℝ)..2 * Real.pi, ‖u (circleMap z r θ)‖ := by
  have hmv : Real.circleAverage u z r = u z :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq
      (hH.mono (fun w hw => p406_mem z r hr w hw))
  rw [Real.circleAverage_def] at hmv
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 : ‖∫ θ in (0:ℝ)..2 * Real.pi, u (circleMap z r θ)‖
      ≤ ∫ θ in (0:ℝ)..2 * Real.pi, ‖u (circleMap z r θ)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hpi.le
  have h2 : ‖u z‖ = (2 * Real.pi)⁻¹ * ‖∫ θ in (0:ℝ)..2 * Real.pi, u (circleMap z r θ)‖ := by
    rw [← hmv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpi.le)]
  rw [h2, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpi), one_mul]
  exact h1

theorem p406_int_sq (u : ℂ → ℂ)
    (hH : InnerProductSpace.HarmonicOnNhd u {z : ℂ | 0 < z.im})
    (z : ℂ) (r : ℝ) (hr : |r| < z.im) :
    2 * Real.pi * ‖u z‖ ^ 2 ≤ ∫ θ in (0:ℝ)..2 * Real.pi, ‖u (circleMap z r θ)‖ ^ 2 := by
  have hφ := p406_cont u hH.continuousOn z r hr
  have h1 := p406_int_norm u hH z r hr
  have hpi : 0 < 2 * Real.pi := by positivity
  have h2 : (∫ θ in (0:ℝ)..2 * Real.pi, (2 * ‖u z‖ * ‖u (circleMap z r θ)‖ - ‖u z‖ ^ 2))
      ≤ ∫ θ in (0:ℝ)..2 * Real.pi, ‖u (circleMap z r θ)‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on hpi.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun θ _ => ?_)
    nlinarith [sq_nonneg (‖u (circleMap z r θ)‖ - ‖u z‖)]
  have h3 : (∫ θ in (0:ℝ)..2 * Real.pi, (2 * ‖u z‖ * ‖u (circleMap z r θ)‖ - ‖u z‖ ^ 2))
      = 2 * ‖u z‖ * (∫ θ in (0:ℝ)..2 * Real.pi, ‖u (circleMap z r θ)‖)
        - 2 * Real.pi * ‖u z‖ ^ 2 := by
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  nlinarith [norm_nonneg (u z), mul_le_mul_of_nonneg_left h1 (norm_nonneg (u z))]

theorem p406_up (u : ℂ → ℂ)
    (hH : InnerProductSpace.HarmonicOnNhd u {z : ℂ | 0 < z.im})
    (M : ℝ) (hM : ∀ w : ℂ, 0 < w.im → ‖u w‖ ≤ M)
    (z : ℂ) (r : ℝ) (hr0 : 0 < r) (hr : r < z.im) (hz : ‖u z‖ = M) :
    ‖u (z + (r : ℂ) * Complex.I)‖ = M := by
  have hr' : |r| < z.im := by rwa [abs_of_pos hr0]
  have hφ := p406_cont u hH.continuousOn z r hr'
  have h1 := p406_int_norm u hH z r hr'
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpt : circleMap z r (Real.pi / 2) = z + (r : ℂ) * Complex.I := by
    simp only [circleMap, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_mul_I,
      Complex.cos_pi_div_two, Complex.sin_pi_div_two, one_mul, zero_add]
  by_contra hne
  have hlt : ‖u (circleMap z r (Real.pi / 2))‖ < M := by
    rw [hpt]
    have hpos : 0 < (z + (r : ℂ) * Complex.I).im := by
      simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] using add_pos (lt_trans hr0 hr) hr0
    exact lt_of_le_of_ne (hM _ hpos) hne
  have h2 : (∫ θ in (0:ℝ)..2 * Real.pi, ‖u (circleMap z r θ)‖)
      < ∫ θ in (0:ℝ)..2 * Real.pi, M :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hpi
      hφ.continuousOn continuousOn_const
      (fun θ _ => hM _ (p406_circ_mem z r hr' θ))
      ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, hlt⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hz] at *
  linarith

theorem p406_inner (u : ℂ → ℂ)
    (hH : InnerProductSpace.HarmonicOnNhd u {z : ℂ | 0 < z.im})
    (z : ℂ) (r : ℝ) (hr : |r| < z.im) :
    ENNReal.ofReal (2 * Real.pi * ‖u z‖ ^ 2)
      ≤ ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ‖u (circleMap z r θ)‖ₑ ^ 2 := by
  have hφ := p406_cont u hH.continuousOn z r hr
  have h1 := p406_int_sq u hH z r hr
  have hper : Function.Periodic (fun θ : ℝ => ‖u (circleMap z r θ)‖ ^ 2) (2 * Real.pi) := by
    intro θ
    show ‖u (circleMap z r (θ + 2 * Real.pi))‖ ^ 2 = ‖u (circleMap z r θ)‖ ^ 2
    rw [periodic_circleMap z r θ]
  have h2 := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h2
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo] at h2
  have hint : MeasureTheory.IntegrableOn (fun θ : ℝ => ‖u (circleMap z r θ)‖ ^ 2)
      (Set.Ioo (-Real.pi) Real.pi) :=
    ((hφ.pow 2).integrableOn_Icc (a := -Real.pi) (b := Real.pi)).mono_set Set.Ioo_subset_Icc_self
  have h3 := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun θ => by positivity))
  have h4 : ∀ θ : ℝ, ENNReal.ofReal (‖u (circleMap z r θ)‖ ^ 2)
      = ‖u (circleMap z r θ)‖ₑ ^ 2 := by
    intro θ
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [h4] at h3
  rw [← h3, h2]
  exact ENNReal.ofReal_le_ofReal h1

theorem p406_radial (R : ℝ) (hR : 0 < R) :
    ∫⁻ r in Set.Ioo (0:ℝ) R, ENNReal.ofReal r = ENNReal.ofReal (R ^ 2 / 2) := by
  have hint : MeasureTheory.IntegrableOn (fun r : ℝ => r) (Set.Ioo 0 R) :=
    (continuous_id.integrableOn_Icc (a := 0) (b := R)).mono_set Set.Ioo_subset_Icc_self
  have h3 := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall (fun r hr => hr.1.le)))
  rw [← h3, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le, integral_id]
  congr 1
  ring

theorem p406_area (u : ℂ → ℂ)
    (hH : InnerProductSpace.HarmonicOnNhd u {z : ℂ | 0 < z.im})
    (z : ℂ) (R : ℝ) (hR0 : 0 < R) (hR : R < z.im) :
    ENNReal.ofReal (Real.pi * R ^ 2 * ‖u z‖ ^ 2) ≤ ∫⁻ w in Metric.ball z R, ‖u w‖ₑ ^ 2 := by
  classical
  have hsub : Metric.ball z R ⊆ {z : ℂ | 0 < z.im} := fun w hw =>
    p406_mem z R (by rwa [abs_of_pos hR0]) w
      (by rw [abs_of_pos hR0]; exact Metric.ball_subset_closedBall hw)
  have hgm : Measurable ((Metric.ball z R).indicator (fun w => ‖u w‖ₑ ^ 2)) := by
    have hc : ContinuousOn (fun w => ‖u w‖ₑ ^ 2) (Metric.ball z R) :=
      (ENNReal.continuous_pow 2).comp_continuousOn (hH.continuousOn.mono hsub).enorm
    have h1 := hc.measurable_piecewise (g := (0 : ℂ → ENNReal)) continuous_zero.continuousOn
      Metric.isOpen_ball.measurableSet
    rwa [Set.piecewise_eq_indicator] at h1
  rw [← MeasureTheory.lintegral_indicator Metric.isOpen_ball.measurableSet,
    ← MeasureTheory.lintegral_add_right_eq_self _ z, ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod]
  swap
  · apply Measurable.aemeasurable
    simp only [Complex.polarCoord_symm_apply]
    exact (ENNReal.measurable_ofReal.comp measurable_fst).smul (hgm.comp (by fun_prop))
  calc ENNReal.ofReal (Real.pi * R ^ 2 * ‖u z‖ ^ 2)
      = ENNReal.ofReal (R ^ 2 / 2) * ENNReal.ofReal (2 * Real.pi * ‖u z‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ = (∫⁻ r in Set.Ioo (0:ℝ) R, ENNReal.ofReal r)
          * ENNReal.ofReal (2 * Real.pi * ‖u z‖ ^ 2) := by rw [p406_radial R hR0]
    _ = ∫⁻ r in Set.Ioo (0:ℝ) R, ENNReal.ofReal r
          * ENNReal.ofReal (2 * Real.pi * ‖u z‖ ^ 2) :=
        (MeasureTheory.lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ r in Set.Ioo (0:ℝ) R, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r • (Metric.ball z R).indicator (fun w => ‖u w‖ₑ ^ 2)
            (Complex.polarCoord.symm (r, θ) + z) := by
        refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo (fun r hr => ?_)
        have hr' : |r| < z.im := by
          rw [abs_of_pos hr.1]
          linarith [hr.2]
        have hpt : ∀ θ : ℝ, (Metric.ball z R).indicator (fun w => ‖u w‖ₑ ^ 2)
            (Complex.polarCoord.symm (r, θ) + z) = ‖u (circleMap z r θ)‖ₑ ^ 2 := by
          intro θ
          have he : Complex.polarCoord.symm (r, θ) + z = circleMap z r θ := by
            rw [Complex.polarCoord_symm_apply]
            simp only [Complex.ofReal_cos, Complex.ofReal_sin, add_comm, circleMap, Complex.exp_mul_I]
          rw [he, Set.indicator_of_mem]
          rw [Metric.mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
            abs_of_pos hr.1]
          exact hr.2
        simp only [hpt, smul_eq_mul]
        rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl (p406_inner u hH z r hr')
    _ ≤ _ := MeasureTheory.lintegral_mono_set Set.Ioo_subset_Ioi_self

theorem p406_meas (u : ℂ → ℂ) (hc : ContinuousOn u {z : ℂ | 0 < z.im}) :
    Measurable (fun p : UpperHalfPlane => ‖u p‖ₑ ^ 2) := by
  have h1 : Continuous (fun p : UpperHalfPlane => u p) :=
    hc.comp_continuous UpperHalfPlane.continuous_coe (fun p => p.im_pos)
  exact h1.measurable.enorm.pow_const 2

theorem p406_hyp (u : ℂ → ℂ) (hc : ContinuousOn u {z : ℂ | 0 < z.im}) (S : Set ℂ)
    (hS : MeasurableSet S) (hSH : S ⊆ {z : ℂ | 0 < z.im}) (c : ℝ) (hcS : ∀ w ∈ S, w.im ≤ c) :
    ∫⁻ w in S, ‖u w‖ₑ ^ 2 ≤ ENNReal.ofReal (c ^ 2) *
      ∫⁻ p : UpperHalfPlane in UpperHalfPlane.coe ⁻¹' S, ‖u p‖ₑ ^ 2 := by
  have hrange : S ⊆ Set.range UpperHalfPlane.coe := by
    intro w hw
    exact ⟨⟨w, hSH hw⟩, rfl⟩
  have hmp : MeasureTheory.MeasurePreserving UpperHalfPlane.coe (MeasureTheory.volume.comap UpperHalfPlane.coe)
      (MeasureTheory.volume.restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  have himg : UpperHalfPlane.coe '' (UpperHalfPlane.coe ⁻¹' S) = S := by
    rw [Set.image_preimage_eq_inter_range, Set.inter_eq_left]
    exact hrange
  have h1 : ∫⁻ w in S, ‖u w‖ₑ ^ 2 = ∫⁻ p in UpperHalfPlane.coe ⁻¹' S, ‖u p‖ₑ ^ 2
      ∂(MeasureTheory.volume.comap UpperHalfPlane.coe) := by
    rw [hmp.setLIntegral_comp_emb UpperHalfPlane.measurableEmbedding_coe
      (fun w => ‖u w‖ₑ ^ 2), himg, MeasureTheory.Measure.restrict_restrict_of_subset hrange]
  have hgm := p406_meas u hc
  have hρm : Measurable (fun z : UpperHalfPlane =>
      (((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2 : NNReal) : ENNReal)) := by
    have h2 : Measurable (fun z : UpperHalfPlane => (NNReal.mk z.im z.im_pos.le : NNReal)) :=
      (UpperHalfPlane.continuous_im.subtype_mk _).measurable
    exact ((measurable_const.div h2).pow_const 2).coe_nnreal_ennreal
  have hSm : MeasurableSet (UpperHalfPlane.coe ⁻¹' S) := UpperHalfPlane.measurable_coe hS
  rw [h1, UpperHalfPlane.volume_def,
    MeasureTheory.setLIntegral_withDensity_eq_setLIntegral_mul _ hρm hgm hSm,
    ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine MeasureTheory.setLIntegral_mono' hSm (fun p hp => ?_)
  have hpc : p.im ≤ c := hcS _ hp
  have h5 : (1 : ENNReal) ≤ ENNReal.ofReal (c ^ 2) *
      (((1 / NNReal.mk p.im p.im_pos.le : NNReal) ^ 2 : NNReal) : ENNReal) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (sq_nonneg c), ENNReal.one_le_ofReal,
      NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk, ← mul_pow]
    refine one_le_pow₀ ?_
    rw [mul_one_div, le_div_iff₀ p.im_pos]
    linarith
  calc ‖u p‖ₑ ^ 2 = 1 * ‖u p‖ₑ ^ 2 := (one_mul _).symm
    _ ≤ (ENNReal.ofReal (c ^ 2) *
      (((1 / NNReal.mk p.im p.im_pos.le : NNReal) ^ 2 : NNReal) : ENNReal)) * ‖u p‖ₑ ^ 2 :=
        mul_le_mul' h5 le_rfl
    _ = _ := by rw [Pi.mul_apply, mul_assoc]

theorem p406_decay (g : UpperHalfPlane → ENNReal)
    (hfin : ∫⁻ p, g p < ⊤) (η : ℝ) (hη : 0 < η) :
    ∃ n : ℕ, ∫⁻ p in {p : UpperHalfPlane | (n : ℝ) < |p.re| ∨ (n : ℝ) < p.im ∨ p.im * n < 1},
      g p < ENNReal.ofReal η := by
  have hAm : ∀ n : ℕ, MeasurableSet
      {p : UpperHalfPlane | (n : ℝ) < |p.re| ∨ (n : ℝ) < p.im ∨ p.im * n < 1} := by
    intro n
    have h1 : Continuous (fun p : UpperHalfPlane => p.re) := UpperHalfPlane.continuous_re
    have h2 : Continuous (fun p : UpperHalfPlane => p.im) := UpperHalfPlane.continuous_im
    exact ((isOpen_lt continuous_const h1.abs).union ((isOpen_lt continuous_const h2).union
      (isOpen_lt (h2.mul continuous_const) continuous_const))).measurableSet
  have hanti : Antitone (fun n : ℕ =>
      {p : UpperHalfPlane | (n : ℝ) < |p.re| ∨ (n : ℝ) < p.im ∨ p.im * n < 1}) := by
    intro n m hnm p hp
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    rcases hp with h | h | h
    · exact Or.inl (lt_of_le_of_lt hnm' h)
    · exact Or.inr (Or.inl (lt_of_le_of_lt hnm' h))
    · exact Or.inr (Or.inr (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnm' p.im_pos.le) h))
  have hinter : ⋂ n : ℕ,
      {p : UpperHalfPlane | (n : ℝ) < |p.re| ∨ (n : ℝ) < p.im ∨ p.im * n < 1} = ∅ := by
    ext p
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨n, hn⟩ := exists_nat_gt (max (max |p.re| p.im) (1 / p.im))
    refine ⟨n, ?_⟩
    have h1 : |p.re| < n := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have h2 : p.im < n := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have h3 : 1 / p.im < n := lt_of_le_of_lt (le_max_right _ _) hn
    have h4 : 1 < p.im * n := by
      rw [div_lt_iff₀ p.im_pos] at h3
      linarith
    intro h
    rcases h with h | h | h <;> linarith
  have hfm : MeasureTheory.IsFiniteMeasure ((MeasureTheory.volume : MeasureTheory.Measure UpperHalfPlane).withDensity g) :=
    ⟨by rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.Measure.restrict_univ]; exact hfin⟩
  have ht := MeasureTheory.tendsto_measure_iInter_atTop
    (μ := (MeasureTheory.volume : MeasureTheory.Measure UpperHalfPlane).withDensity g)
    (fun n => (hAm n).nullMeasurableSet) hanti ⟨0, MeasureTheory.measure_ne_top _ _⟩
  rw [hinter, MeasureTheory.measure_empty] at ht
  obtain ⟨n, hn⟩ :=
    ((tendsto_order.1 ht).2 (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)).exists
  refine ⟨n, ?_⟩
  rw [← MeasureTheory.withDensity_apply _ (hAm n)]
  exact hn

theorem p406_point (u : ℂ → ℂ)
    (hH : InnerProductSpace.HarmonicOnNhd u {z : ℂ | 0 < z.im}) (z : ℂ) (hz : 0 < z.im) :
    ENNReal.ofReal (Real.pi * (z.im / 2) ^ 2 * ‖u z‖ ^ 2) ≤ ENNReal.ofReal ((3 / 2 * z.im) ^ 2) *
      ∫⁻ p : UpperHalfPlane in UpperHalfPlane.coe ⁻¹' Metric.ball z (z.im / 2), ‖u p‖ₑ ^ 2 := by
  have h1 := p406_area u hH z (z.im / 2) (by linarith) (by linarith)
  have habs : |z.im / 2| = z.im / 2 := abs_of_pos (by linarith)
  refine h1.trans (p406_hyp u hH.continuousOn _ Metric.isOpen_ball.measurableSet ?_ _ ?_)
  · intro w hw
    exact p406_mem z (z.im / 2) (by rw [habs]; linarith) w
      (by rw [habs]; exact Metric.ball_subset_closedBall hw)
  · intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h2 := Complex.abs_im_le_norm (w - z)
    rw [Complex.sub_im] at h2
    have h3 := abs_le.mp (h2.trans hw.le)
    linarith [h3.2]

theorem p406_small (u : ℂ → ℂ)
    (hH : InnerProductSpace.HarmonicOnNhd u {z : ℂ | 0 < z.im}) (n : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hn : ∫⁻ p in {p : UpperHalfPlane | (n : ℝ) < |p.re| ∨ (n : ℝ) < p.im ∨ p.im * n < 1},
      ‖u p‖ₑ ^ 2 < ENNReal.ofReal (Real.pi * ε ^ 2 / 36))
    (z : ℂ) (hz : 0 < z.im)
    (hzK : z ∉ {z : ℂ | |z.re| ≤ 2 * n ∧ 2 / 3 ≤ z.im * n ∧ z.im ≤ 2 * n}) : ‖u z‖ < ε := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsub : UpperHalfPlane.coe ⁻¹' Metric.ball z (z.im / 2)
      ⊆ {p : UpperHalfPlane | (n : ℝ) < |p.re| ∨ (n : ℝ) < p.im ∨ p.im * n < 1} := by
    intro p hp
    have hp' : ‖(p : ℂ) - z‖ < z.im / 2 := by
      have h0 : (p : ℂ) ∈ Metric.ball z (z.im / 2) := hp
      rwa [Metric.mem_ball, dist_eq_norm] at h0
    have hre := abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm ((p : ℂ) - z)) hp')
    have him := abs_lt.mp (lt_of_le_of_lt (Complex.abs_im_le_norm ((p : ℂ) - z)) hp')
    rw [Complex.sub_re, UpperHalfPlane.coe_re] at hre
    rw [Complex.sub_im, UpperHalfPlane.coe_im] at him
    show (n : ℝ) < |p.re| ∨ (n : ℝ) < p.im ∨ p.im * n < 1
    by_cases c1 : 2 * (n : ℝ) < z.im
    · right; left; linarith [him.1]
    by_cases c2 : z.im * n < 2 / 3
    · right; right
      have h1 : p.im * n ≤ 3 / 2 * z.im * n := mul_le_mul_of_nonneg_right (by linarith [him.2]) hn0
      linarith
    · left
      have h1 : 2 * (n : ℝ) < |z.re| := by
        by_contra h
        exact hzK ⟨not_lt.mp h, not_lt.mp c2, not_lt.mp c1⟩
      have h2 : |z.re| ≤ |p.re| + |z.re - p.re| := by
        have := abs_add_le p.re (z.re - p.re)
        rwa [add_sub_cancel] at this
      have h3 : |z.re - p.re| < z.im / 2 := by
        rw [abs_sub_comm]
        exact abs_lt.mpr hre
      linarith [not_lt.mp c1]
  have h1 := p406_point u hH z hz
  have h2 : ENNReal.ofReal (Real.pi * (z.im / 2) ^ 2 * ‖u z‖ ^ 2)
      ≤ ENNReal.ofReal ((3 / 2 * z.im) ^ 2 * (Real.pi * ε ^ 2 / 36)) := by
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    exact h1.trans (mul_le_mul' le_rfl ((MeasureTheory.lintegral_mono_set hsub).trans hn.le))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have h3 : Real.pi * (z.im / 2) ^ 2 * ‖u z‖ ^ 2 - (3 / 2 * z.im) ^ 2 * (Real.pi * ε ^ 2 / 36)
      = (Real.pi * z.im ^ 2 / 4) * (‖u z‖ ^ 2 - ε ^ 2 / 4) := by ring
  have hpos : 0 < Real.pi * z.im ^ 2 / 4 := by positivity
  have h4 : ‖u z‖ ^ 2 - ε ^ 2 / 4 ≤ 0 := by
    by_contra h
    have := mul_pos hpos (lt_of_not_ge h)
    linarith
  by_contra h
  have h5 : ε ≤ ‖u z‖ := not_lt.mp h
  nlinarith [mul_le_mul h5 h5 hε.le (norm_nonneg (u z))]

theorem p406_zero (u : ℂ → ℂ)
    (hH : InnerProductSpace.HarmonicOnNhd u {z : ℂ | 0 < z.im})
    (hfin : ∫⁻ p : UpperHalfPlane, ‖u p‖ₑ ^ 2 < ⊤) (z1 : ℂ) (hz1 : 0 < z1.im) : u z1 = 0 := by
  by_contra hne
  have hε : 0 < ‖u z1‖ := norm_pos_iff.mpr hne
  obtain ⟨n, hn⟩ := p406_decay _ hfin
    (Real.pi * ‖u z1‖ ^ 2 / 36) (by positivity)
  have hsmall := p406_small u hH n ‖u z1‖ hε hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hz1K : z1 ∈ {z : ℂ | |z.re| ≤ 2 * n ∧ 2 / 3 ≤ z.im * n ∧ z.im ≤ 2 * n} := by
    by_contra h
    exact lt_irrefl _ (hsmall z1 hz1 h)
  have hKH : {z : ℂ | |z.re| ≤ 2 * n ∧ 2 / 3 ≤ z.im * n ∧ z.im ≤ 2 * n}
      ⊆ {z : ℂ | 0 < z.im} := by
    intro z hz
    show 0 < z.im
    by_contra h
    have h1 : z.im * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hn0
    linarith [hz.2.1]
  have hKc : IsCompact {z : ℂ | |z.re| ≤ 2 * n ∧ 2 / 3 ≤ z.im * n ∧ z.im ≤ 2 * n} := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have e : {z : ℂ | |z.re| ≤ 2 * n ∧ 2 / 3 ≤ z.im * n ∧ z.im ≤ 2 * n}
          = {z : ℂ | |z.re| ≤ 2 * n} ∩ ({z : ℂ | 2 / 3 ≤ z.im * n} ∩ {z : ℂ | z.im ≤ 2 * n}) :=
        rfl
      rw [e]
      exact (isClosed_le Complex.continuous_re.abs continuous_const).inter
        ((isClosed_le continuous_const (Complex.continuous_im.mul continuous_const)).inter
          (isClosed_le Complex.continuous_im continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 4 * n)).subset ?_
      intro z hz
      rw [mem_closedBall_zero_iff]
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      have him : |z.im| = z.im := abs_of_pos (hKH hz)
      linarith [hz.1, hz.2.2]
  obtain ⟨zm, hzmK, hzm⟩ := hKc.exists_isMaxOn ⟨z1, hz1K⟩ (hH.continuousOn.mono hKH).norm
  have hzmH : 0 < zm.im := hKH hzmK
  have hM : ∀ w : ℂ, 0 < w.im → ‖u w‖ ≤ ‖u zm‖ := by
    intro w hw
    by_cases hwK : w ∈ {z : ℂ | |z.re| ≤ 2 * n ∧ 2 / 3 ≤ z.im * n ∧ z.im ≤ 2 * n}
    · exact hzm hwK
    · exact (hsmall w hw hwK).le.trans (hzm hz1K)
  have him : ∀ k : ℕ, (zm + ((k * (zm.im / 2) : ℝ) : ℂ) * Complex.I).im
      = zm.im + k * (zm.im / 2) := by
    intro k
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.natCast_re,
      Complex.div_ofNat_re, Complex.ofReal_re, Complex.natCast_im, Complex.div_ofNat_im,
      Complex.ofReal_im, zero_div, mul_zero, sub_zero, Complex.I_im, mul_one, zero_mul,
      add_zero, Complex.I_re]
  have hchain : ∀ k : ℕ, ‖u (zm + ((k * (zm.im / 2) : ℝ) : ℂ) * Complex.I)‖ = ‖u zm‖ := by
    intro k
    induction k with
    | zero => simp only [CharP.cast_eq_zero, zero_mul, Complex.ofReal_zero, add_zero]
    | succ k ih =>
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h1 := p406_up u hH ‖u zm‖ hM (zm + ((k * (zm.im / 2) : ℝ) : ℂ) * Complex.I)
        (zm.im / 2) (by linarith) (by rw [him k]; nlinarith) ih
      have e : zm + (((k + 1 : ℕ) * (zm.im / 2) : ℝ) : ℂ) * Complex.I
          = zm + ((k * (zm.im / 2) : ℝ) : ℂ) * Complex.I + ((zm.im / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [e]
      exact h1
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * n / zm.im)
  have hk' : 4 * (n : ℝ) < k * zm.im := by rwa [div_lt_iff₀ hzmH] at hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hnotK : zm + ((k * (zm.im / 2) : ℝ) : ℂ) * Complex.I
      ∉ {z : ℂ | |z.re| ≤ 2 * n ∧ 2 / 3 ≤ z.im * n ∧ z.im ≤ 2 * n} := by
    intro h
    have h1 := h.2.2
    rw [him k] at h1
    linarith
  have h2 := hsmall _ (by rw [him k]; nlinarith) hnotK
  rw [hchain k] at h2
  exact absurd (hzm hz1K) (not_le.mpr h2)

end Mo202294Corrected

open scoped Topology MeasureTheory in
open OMA.S_mo_202294 Mo202294Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_202294.main := by
  rintro ⟨T, hinj, hT⟩
  obtain ⟨f, u, hd, hae⟩ := hT ⟨ContinuousMap.const _ 1, fun b hb g => rfl⟩
  have hH := p406_harm u hd.1 hd.2.1
  have hfin : ∫⁻ p : UpperHalfPlane, ‖u p‖ₑ ^ 2 < ⊤ := by
    have h1 := MeasureTheory.Lp.eLpNorm_lt_top (T ⟨ContinuousMap.const _ 1, fun b hb g => rfl⟩)
    rw [MeasureTheory.eLpNorm_congr_ae hae] at h1
    have h2 := MeasureTheory.lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) h1
    simpa only [gt_iff_lt, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using h2
  have hz : T ⟨ContinuousMap.const _ 1, fun b hb g => rfl⟩ = 0 := by
    rw [MeasureTheory.Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [hae] with p hp
    rw [hp, p406_zero u hH hfin p p.im_pos]
    rfl
  have h0 : (⟨ContinuousMap.const _ 1, fun b hb g => rfl⟩ : induced) = 0 :=
    hinj (by rw [hz, map_zero])
  have h1 := congrArg (fun v : induced => (v : C(G, ℂ)) 1) h0
  exact one_ne_zero h1
