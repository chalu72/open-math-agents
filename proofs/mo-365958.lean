import OMAStatements.S_mo_365958

import Mathlib

/-!
# MathOverflow 365958, Brownian case with the continuous density: the limit holds

Write g(v, y) = exp(-y²/(2v))/√(2πv). Continuity and the measure condition give p t = g(t, ·) at every point for
t > 0 (`gk_pin`). The substitution s = t/(1 + t·w²), a bijection of (0, ∞) onto (0, t) (`gk_image`, `gk_inj`,
`gk_deriv`), turns the integrand at x = a into a/(π√t)·exp(-a²/(2t))·exp(-a²w²/2) (`gk_subst`), and the Gaussian
integral gives ∫₀ᵗ (a/s)·g(s, a)·g(t-s, 0) ds = g(t, a) (`gk_identity`). The integrand at x = a dominates the
integrands for x < a (`gk_integrable`), so by dominated convergence the integral tends to g(t, a) as x ↑ a
(`gk_limit`), contradicting the negated limit in `main`.
-/

namespace Mo365958Corrected
open OMA.S_mo_365958

/-- The continuous Gaussian density of variance `v` at `y`. -/
noncomputable def gk (v y : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-y ^ 2 / (2 * v))

theorem gk_nonneg (v y : ℝ) : 0 ≤ gk v y :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le

theorem gk_continuous (v : ℝ) : Continuous (gk v) := by
  unfold gk
  fun_prop

/-- Continuity pins the kernel down at every point. -/
theorem gk_pin (t : ℝ) (ht : 0 < t) (f : ℝ → ℝ) (hn : ∀ y, 0 ≤ f y)
    (hc : Continuous f) (hi : MeasureTheory.Integrable f)
    (hB : ∀ B : Set ℝ, MeasurableSet B →
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal t) B
        = ENNReal.ofReal (∫ y in B, f y)) : f = gk t := by
  have hv : Real.toNNReal t ≠ 0 := by
    intro h
    exact absurd (Real.toNNReal_eq_zero.mp h) (not_le.mpr ht)
  have hg : ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal t) = gk t := by
    funext y
    simp only [ProbabilityTheory.gaussianPDFReal, gk, Real.coe_toNNReal t ht.le, sub_zero]
  have hgi : MeasureTheory.Integrable (gk t) := by
    rw [← hg]
    exact ProbabilityTheory.integrable_gaussianPDFReal 0 (Real.toNNReal t)
  have hae : f =ᵐ[MeasureTheory.volume] gk t := by
    refine MeasureTheory.Integrable.ae_eq_of_forall_setIntegral_eq f (gk t) hi hgi ?_
    intro B hBm _
    have h1 := hB B hBm
    rw [ProbabilityTheory.gaussianReal_apply_eq_integral 0 hv B, hg] at h1
    exact ((ENNReal.ofReal_eq_ofReal_iff
      (MeasureTheory.integral_nonneg (fun y => gk_nonneg t y))
      (MeasureTheory.integral_nonneg (fun y => hn y))).mp h1).symm
  exact MeasureTheory.Measure.eq_of_ae_eq hae hc (gk_continuous t)

/-- The substitution `s = t / (1 + t w ^ 2)` maps the positive half line onto `(0, t)`. -/
theorem gk_image (t : ℝ) (ht : 0 < t) :
    (fun w : ℝ => t / (1 + t * w ^ 2)) '' Set.Ioi 0 = Set.Ioo 0 t := by
  ext s
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : (0 : ℝ) < w := hw
    have h2 : 0 < t * w ^ 2 := by positivity
    refine ⟨by positivity, ?_⟩
    show t / (1 + t * w ^ 2) < t
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · rintro ⟨h0, h1⟩
    have h2 : 0 < (t - s) / (t * s) := div_pos (by linarith) (by positivity)
    refine ⟨Real.sqrt ((t - s) / (t * s)), Real.sqrt_pos.mpr h2, ?_⟩
    show t / (1 + t * Real.sqrt ((t - s) / (t * s)) ^ 2) = s
    rw [Real.sq_sqrt h2.le]
    have h3 : 1 + t * ((t - s) / (t * s)) = t / s := by
      field_simp
      ring
    rw [h3]
    field_simp

theorem gk_inj (t : ℝ) (ht : 0 < t) :
    Set.InjOn (fun w : ℝ => t / (1 + t * w ^ 2)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  have h : t / (1 + t * x ^ 2) = t / (1 + t * y ^ 2) := hxy
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have h1 : 1 + t * y ^ 2 = 1 + t * x ^ 2 := mul_left_cancel₀ ht.ne' h
  have h2 : y ^ 2 = x ^ 2 := mul_left_cancel₀ ht.ne' (add_left_cancel h1)
  exact ((sq_eq_sq₀ hy'.le hx'.le).mp h2).symm

theorem gk_deriv (t : ℝ) (ht : 0 < t) (w : ℝ) :
    HasDerivAt (fun w : ℝ => t / (1 + t * w ^ 2))
      (-(2 * t ^ 2 * w / (1 + t * w ^ 2) ^ 2)) w := by
  have hD : 1 + t * w ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun w : ℝ => 1 + t * w ^ 2) (t * (2 * w)) w := by
    have := ((hasDerivAt_pow 2 w).const_mul t).const_add 1
    simpa using this
  have h2 := (hasDerivAt_const w t).div h1 hD
  refine h2.congr_deriv ?_
  field_simp
  ring

/-- After the substitution the integrand is a Gaussian in `w`. -/
theorem gk_subst (a t w : ℝ) (ht : 0 < t) (hw : 0 < w) :
    |-(2 * t ^ 2 * w / (1 + t * w ^ 2) ^ 2)| •
      (a / (t / (1 + t * w ^ 2)) * gk (t / (1 + t * w ^ 2)) a
        * gk (t - t / (1 + t * w ^ 2)) 0)
    = a / (Real.pi * Real.sqrt t) * Real.exp (-a ^ 2 / (2 * t))
        * Real.exp (-(a ^ 2 / 2) * w ^ 2) := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ t = r ^ 2 :=
    ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, (Real.sq_sqrt ht.le).symm⟩
  have hpi := Real.pi_pos
  have hD : 0 < 1 + r ^ 2 * w ^ 2 := by positivity
  have habs : |-(2 * (r ^ 2) ^ 2 * w / (1 + r ^ 2 * w ^ 2) ^ 2)|
      = 2 * (r ^ 2) ^ 2 * w / (1 + r ^ 2 * w ^ 2) ^ 2 := by
    rw [abs_neg]
    exact abs_of_pos (by positivity)
  have hroot : Real.sqrt (2 * Real.pi * (r ^ 2 / (1 + r ^ 2 * w ^ 2)))
      * Real.sqrt (2 * Real.pi * (r ^ 2 - r ^ 2 / (1 + r ^ 2 * w ^ 2)))
      = 2 * Real.pi * r ^ 3 * w / (1 + r ^ 2 * w ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    have : 2 * Real.pi * (r ^ 2 / (1 + r ^ 2 * w ^ 2))
        * (2 * Real.pi * (r ^ 2 - r ^ 2 / (1 + r ^ 2 * w ^ 2)))
        = (2 * Real.pi * r ^ 3 * w / (1 + r ^ 2 * w ^ 2)) ^ 2 := by
      field_simp
      ring
    rw [this]
    exact Real.sqrt_sq (by positivity)
  have hexp : Real.exp (-a ^ 2 / (2 * (r ^ 2 / (1 + r ^ 2 * w ^ 2))))
      = Real.exp (-a ^ 2 / (2 * r ^ 2)) * Real.exp (-(a ^ 2 / 2) * w ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hzero : Real.exp (-(0 : ℝ) ^ 2 / (2 * (r ^ 2 - r ^ 2 / (1 + r ^ 2 * w ^ 2)))) = 1 := by
    rw [show -(0 : ℝ) ^ 2 / (2 * (r ^ 2 - r ^ 2 / (1 + r ^ 2 * w ^ 2))) = 0 by
      rw [zero_pow two_ne_zero, neg_zero, zero_div], Real.exp_zero]
  have hprod : gk (r ^ 2 / (1 + r ^ 2 * w ^ 2)) a
      * gk (r ^ 2 - r ^ 2 / (1 + r ^ 2 * w ^ 2)) 0
      = (2 * Real.pi * r ^ 3 * w / (1 + r ^ 2 * w ^ 2))⁻¹
        * (Real.exp (-a ^ 2 / (2 * r ^ 2)) * Real.exp (-(a ^ 2 / 2) * w ^ 2)) := by
    unfold gk
    rw [hexp, hzero, ← hroot, mul_inv]
    ring
  rw [habs, smul_eq_mul, mul_assoc (a / _), hprod, Real.sqrt_sq hr.le]
  generalize Real.exp (-a ^ 2 / (2 * r ^ 2)) = E1
  generalize Real.exp (-(a ^ 2 / 2) * w ^ 2) = E2
  field_simp

theorem gk_integrable (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    MeasureTheory.IntegrableOn (fun s : ℝ => a / s * gk s a * gk (t - s) 0) (Set.Ioo 0 t) := by
  rw [← gk_image t ht, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (fun w _ => (gk_deriv t ht w).hasDerivWithinAt) (gk_inj t ht)]
  have hG : MeasureTheory.IntegrableOn (fun w : ℝ =>
      a / (Real.pi * Real.sqrt t) * Real.exp (-a ^ 2 / (2 * t))
        * Real.exp (-(a ^ 2 / 2) * w ^ 2)) (Set.Ioi 0) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < a ^ 2 / 2)).const_mul _).integrableOn
  exact hG.congr_fun (fun w hw => (gk_subst a t w ht hw).symm) measurableSet_Ioi

/-- The identity at `x = a`. -/
theorem gk_identity (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    ∫ s in Set.Ioo 0 t, a / s * gk s a * gk (t - s) 0 = gk t a := by
  rw [← gk_image t ht, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi (fun w _ => (gk_deriv t ht w).hasDerivWithinAt) (gk_inj t ht)]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    (fun w hw => gk_subst a t w ht hw)]
  rw [MeasureTheory.integral_const_mul, integral_gaussian_Ioi]
  have hpi := Real.pi_pos
  have h1 : Real.sqrt (Real.pi / (a ^ 2 / 2)) = Real.sqrt (2 * Real.pi) / a := by
    rw [show Real.pi / (a ^ 2 / 2) = 2 * Real.pi / a ^ 2 by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
  have h2 : Real.sqrt (2 * Real.pi * t) = Real.sqrt (2 * Real.pi) * Real.sqrt t :=
    Real.sqrt_mul (by positivity) t
  have h3 : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have h4 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have h5 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  unfold gk
  rw [h1, h2]
  generalize Real.exp (-a ^ 2 / (2 * t)) = E
  generalize Real.sqrt (2 * Real.pi) = q at h3 h4 ⊢
  generalize Real.sqrt t = r at h5 ⊢
  have h6 : Real.pi = q ^ 2 / 2 := by linarith
  rw [h6]
  field_simp

/-- Dominated convergence as `x` tends to `a`. -/
theorem gk_limit (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    Filter.Tendsto (fun x : ℝ => ∫ s in Set.Ioo 0 t, a / s * gk s a * gk (t - s) (x - a))
      (nhdsWithin a (Set.Iio a)) (nhds (gk t a)) := by
  rw [← gk_identity a t ha ht]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ => a / s * gk s a * gk (t - s) 0) ?_ ?_ (gk_integrable a t ha ht) ?_
  · refine Filter.Eventually.of_forall (fun x => ?_)
    have hm : Measurable (fun s : ℝ => a / s * gk s a * gk (t - s) (x - a)) := by
      unfold gk
      fun_prop
    exact hm.aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun x => ?_)
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr
      (Filter.Eventually.of_forall (fun s hs => ?_))
    have hs0 : 0 < s := hs.1
    have hc : 0 ≤ a / s * gk s a := mul_nonneg (by positivity) (gk_nonneg s a)
    rw [Real.norm_of_nonneg (mul_nonneg hc (gk_nonneg _ _))]
    refine mul_le_mul_of_nonneg_left ?_ hc
    unfold gk
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hts : 0 < 2 * (t - s) := by linarith [hs.2]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (x - a)]) hts.le
  · refine Filter.Eventually.of_forall (fun s => ?_)
    refine Filter.Tendsto.const_mul _ ?_
    have h : Continuous (fun x : ℝ => gk (t - s) (x - a)) :=
      (gk_continuous (t - s)).comp (continuous_id.sub continuous_const)
    have h' := h.tendsto a
    simp only [sub_self] at h'
    exact h'.mono_left nhdsWithin_le_nhds

end Mo365958Corrected

open OMA.S_mo_365958 Mo365958Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365958.main) := by
  rintro ⟨p, hp, a, ha, t, ht, hnot⟩
  have hpin : ∀ v > 0, p v = gk v := fun v hv =>
    gk_pin v hv (p v) (hp v hv).1 (hp v hv).2.1 (hp v hv).2.2.1 (hp v hv).2.2.2
  apply hnot
  rw [hpin t ht]
  refine (gk_limit a t ha ht).congr (fun x => ?_)
  rw [intervalIntegral.integral_of_le (le_of_lt ht), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun s hs => ?_)
  have hts : 0 < t - s := sub_pos.mpr hs.2
  show a / s * gk s a * gk (t - s) (x - a) = a / s * p s a * p (t - s) (x - a)
  rw [hpin s hs.1, hpin (t - s) hts]
