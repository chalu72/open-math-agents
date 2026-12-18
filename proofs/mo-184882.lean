import OMAStatements.S_mo_184882

import Mathlib

/-!
# MathOverflow 184882: bounds for the heat-smoothed free Schrödinger solution, ε in (0,1]

Pointwise |smoothed| ≤ |f| gives the first bound; Tonelli and the time integral of (1+F)·exp(-2εtF),
which is at most 1 + 1/(2ε), give the second.
-/

namespace MO184882Corrected
open OMA.S_mo_184882 MeasureTheory Set Filter
open scoped ENNReal Topology

theorem p142_freq_nonneg (x : ℝ) : 0 ≤ freq x := by
  unfold freq; positivity

theorem p142_norm_smoothed (f : ℝ → ℂ) (ε t x : ℝ) :
    ‖smoothed f ε t x‖ = Real.exp (-ε * t * freq x) * ‖f x‖ := by
  unfold smoothed free
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem p142_free_zero (f : ℝ → ℂ) : free f 0 = f := by
  funext x
  simp only [free, zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero, one_mul]

theorem p142_time_bound {ε : ℝ} (hε : 0 < ε) {F : ℝ} (hF : 0 ≤ F) :
    ∫⁻ t in Set.Icc (0:ℝ) 1, ENNReal.ofReal ((1 + F) * Real.exp (-ε * t * F) ^ 2)
      ≤ ENNReal.ofReal (1 + 1 / (2 * ε)) := by
  set G' : ℝ → ℝ := fun t => 1 + F * Real.exp (-(2 * ε * F) * t) with hG'
  have hG'c : Continuous G' := by fun_prop
  have hpt : ∀ t ∈ Set.Icc (0:ℝ) 1, (1 + F) * Real.exp (-ε * t * F) ^ 2 ≤ G' t := by
    intro t ht
    have h2 : Real.exp (-ε * t * F) ^ 2 = Real.exp (-(2 * ε * F) * t) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h1 : Real.exp (-(2 * ε * F) * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [mul_nonneg (mul_nonneg hε.le hF) ht.1]
    rw [h2]; simp only [hG']; nlinarith
  have step1 : ∫⁻ t in Set.Icc (0:ℝ) 1, ENNReal.ofReal ((1 + F) * Real.exp (-ε * t * F) ^ 2)
      ≤ ∫⁻ t in Set.Icc (0:ℝ) 1, ENNReal.ofReal (G' t) :=
    MeasureTheory.setLIntegral_mono' measurableSet_Icc
      (fun t ht => ENNReal.ofReal_le_ofReal (hpt t ht))
  have hint : MeasureTheory.Integrable G' (MeasureTheory.volume.restrict (Set.Icc (0:ℝ) 1)) :=
    hG'c.integrableOn_Icc
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun t => by simp only [hG', Pi.zero_apply]; positivity))]
    at step1
  refine step1.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun t => t - Real.exp (-(2 * ε * F) * t) / (2 * ε)) (G' t) t := by
    intro t _
    have h := (Real.hasDerivAt_exp (-(2 * ε * F) * t)).comp t
      ((hasDerivAt_id' t).const_mul (-(2 * ε * F)))
    have h2 := (hasDerivAt_id' t).sub (h.div_const (2 * ε))
    refine h2.congr_deriv ?_
    show _ = 1 + F * Real.exp (-(2 * ε * F) * t)
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hG'c.intervalIntegrable 0 1)]
  have : 0 ≤ Real.exp (-(2 * ε * F) * 1) / (2 * ε) := by positivity
  rw [mul_zero, Real.exp_zero]
  linarith

end MO184882Corrected

open scoped ENNReal Topology in
open OMA.S_mo_184882 MO184882Corrected MeasureTheory Set Filter in
theorem OMA.solution : type_of% @OMA.S_mo_184882.main := by
  intro f hf _ ε hε
  have hf0 : MeasureTheory.MemLp f 2 MeasureTheory.volume := by
    have := hf 0
    rwa [p142_free_zero] at this
  constructor
  · refine lt_of_le_of_lt (essSup_le_of_ae_le (MeasureTheory.eLpNorm f 2 MeasureTheory.volume) ?_)
      hf0.eLpNorm_lt_top
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc (fun t ht => ?_)
    refine MeasureTheory.eLpNorm_mono (fun x => ?_)
    rw [p142_norm_smoothed]
    have : Real.exp (-ε * t * freq x) ≤ 1 := Real.exp_le_one_iff.mpr (by
      nlinarith [mul_nonneg (mul_nonneg hε.1.le ht.1) (p142_freq_nonneg x)])
    exact mul_le_of_le_one_left (norm_nonneg _) this
  · have hmeas : AEMeasurable (fun x => ENNReal.ofReal (‖f x‖ ^ 2)) MeasureTheory.volume :=
      (hf0.aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
    have hrw : ∀ t x, ENNReal.ofReal ((1 + freq x) * ‖smoothed f ε t x‖ ^ 2) =
        ENNReal.ofReal ((1 + freq x) * Real.exp (-ε * t * freq x) ^ 2) *
          ENNReal.ofReal (‖f x‖ ^ 2) := by
      intro t x
      have := p142_freq_nonneg x
      rw [p142_norm_smoothed, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    simp_rw [hrw]
    rw [MeasureTheory.lintegral_lintegral_swap ?_]
    · refine lt_of_le_of_lt (b := ENNReal.ofReal (1 + 1 / (2 * ε)) *
        ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2)) ?_ ?_
      · rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine MeasureTheory.lintegral_mono (fun x => ?_)
        rw [MeasureTheory.lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' (p142_time_bound hε.1 (p142_freq_nonneg x)) le_rfl
      · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((MeasureTheory.memLp_two_iff_integrable_sq_norm hf0.aestronglyMeasurable).mp
            hf0).lintegral_lt_top
    · refine AEMeasurable.mul ?_ hmeas.comp_snd
      refine Measurable.aemeasurable ?_
      refine ENNReal.measurable_ofReal.comp ?_
      refine Continuous.measurable ?_
      unfold freq
      fun_prop
