import OMAStatements.S_mo_150291

import Mathlib

/-!
# MathOverflow 150291: 2F1(1/2,1/2;1;(1-u/Λ²)/2) is asymptotic to (Λ/π)·√(2/u)·log(u/Λ²) as u → +∞

With a² = (u/Λ² - 1)/2 the Euler integrand lies between g(t) = 1/(√t·√(1+a²t)) and g(t) + k(t)/a, where
k(t) = 1/(s(1+s)), s = √(1-t). Both have explicit antiderivatives, which gives
(2/a)·arsinh a ≤ π·gaussHalf(-a²) ≤ (2/a)·arsinh a + (2 log 2)/a, and the quotient is squeezed to 1.
-/

namespace MO150291Corrected
open OMA.S_mo_150291

theorem mo150291_derivF (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => 2 / a * Real.arsinh (a * Real.sqrt x))
      (1 / (Real.sqrt t * Real.sqrt (1 + a ^ 2 * t))) t := by
  have h1 : HasDerivAt (fun x : ℝ => a * Real.sqrt x) (a * (1 / (2 * Real.sqrt t))) t :=
    (Real.hasDerivAt_sqrt ht.ne').const_mul a
  have h2 : HasDerivAt (fun x : ℝ => 2 / a * Real.arsinh (a * Real.sqrt x))
      (2 / a * ((Real.sqrt (1 + (a * Real.sqrt t) ^ 2))⁻¹ * (a * (1 / (2 * Real.sqrt t))))) t :=
    ((Real.hasDerivAt_arsinh (a * Real.sqrt t)).comp t h1).const_mul (2 / a)
  have hr : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hw : 0 < Real.sqrt (1 + a ^ 2 * t) := Real.sqrt_pos.mpr (by positivity)
  have e : (a * Real.sqrt t) ^ 2 = a ^ 2 * t := by
    rw [mul_pow, Real.sq_sqrt ht.le]
  refine h2.congr_deriv ?_
  rw [e]
  field_simp

theorem mo150291_derivH (t : ℝ) (ht : t < 1) :
    HasDerivAt (fun x : ℝ => -2 * Real.log (1 + Real.sqrt (1 - x)))
      (1 / (Real.sqrt (1 - t) * (1 + Real.sqrt (1 - t)))) t := by
  have hs : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr (by linarith)
  have h0 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id' t).const_sub 1
  have h1 : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x)) ((-1) / (2 * Real.sqrt (1 - t))) t :=
    h0.sqrt (by linarith)
  have h2 : HasDerivAt (fun x : ℝ => -2 * Real.log (1 + Real.sqrt (1 - x)))
      (-2 * ((-1) / (2 * Real.sqrt (1 - t)) / (1 + Real.sqrt (1 - t)))) t :=
    ((h1.const_add 1).log (by positivity)).const_mul (-2)
  refine h2.congr_deriv ?_
  field_simp

theorem mo150291_intG (a : ℝ) (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun t : ℝ => 1 / (Real.sqrt t * Real.sqrt (1 + a ^ 2 * t))) (Set.Ioo 0 1) ∧
    ∫ t in Set.Ioo (0:ℝ) 1, 1 / (Real.sqrt t * Real.sqrt (1 + a ^ 2 * t)) = 2 / a * Real.arsinh a := by
  have hc : ContinuousOn (fun x : ℝ => 2 / a * Real.arsinh (a * Real.sqrt x)) (Set.Icc 0 1) :=
    (continuous_const.mul (Real.continuous_arsinh.comp
      (continuous_const.mul Real.continuous_sqrt))).continuousOn
  have hd : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (fun x : ℝ => 2 / a * Real.arsinh (a * Real.sqrt x))
      (1 / (Real.sqrt x * Real.sqrt (1 + a ^ 2 * x))) x := fun x hx => mo150291_derivF a x ha hx.1
  have hi : MeasureTheory.IntegrableOn (fun t : ℝ => 1 / (Real.sqrt t * Real.sqrt (1 + a ^ 2 * t))) (Set.Ioc 0 1) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hc hd (fun x _ => by positivity)
  refine ⟨hi.mono_set Set.Ioo_subset_Ioc_self, ?_⟩
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi)]
  rw [Real.sqrt_one, Real.sqrt_zero, mul_one, mul_zero, Real.arsinh_zero, mul_zero, sub_zero]

theorem mo150291_intK :
    MeasureTheory.IntegrableOn (fun t : ℝ => 1 / (Real.sqrt (1 - t) * (1 + Real.sqrt (1 - t)))) (Set.Ioo 0 1) ∧
    ∫ t in Set.Ioo (0:ℝ) 1, 1 / (Real.sqrt (1 - t) * (1 + Real.sqrt (1 - t))) = 2 * Real.log 2 := by
  have hc : ContinuousOn (fun x : ℝ => -2 * Real.log (1 + Real.sqrt (1 - x))) (Set.Icc 0 1) := by
    refine (continuous_const.mul (Continuous.log ?_ ?_)).continuousOn
    · exact continuous_const.add (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))
    · intro x
      have := Real.sqrt_nonneg (1 - x)
      positivity
  have hd : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (fun x : ℝ => -2 * Real.log (1 + Real.sqrt (1 - x)))
      (1 / (Real.sqrt (1 - x) * (1 + Real.sqrt (1 - x)))) x := fun x hx => mo150291_derivH x hx.2
  have hi : MeasureTheory.IntegrableOn (fun t : ℝ => 1 / (Real.sqrt (1 - t) * (1 + Real.sqrt (1 - t)))) (Set.Ioc 0 1) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hc hd (fun x _ => by positivity)
  refine ⟨hi.mono_set Set.Ioo_subset_Ioc_self, ?_⟩
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi)]
  rw [sub_self, Real.sqrt_zero, add_zero, Real.log_one, sub_zero, Real.sqrt_one, one_add_one_eq_two]
  ring

theorem mo150291_pt (a t : ℝ) (ha : 0 < a) (h0 : 0 < t) (h1 : t < 1) :
    1 / (Real.sqrt t * Real.sqrt (1 + a ^ 2 * t)) ≤
        1 / Real.sqrt (t * (1 - t) * (1 - -(a ^ 2) * t)) ∧
    1 / Real.sqrt (t * (1 - t) * (1 - -(a ^ 2) * t)) ≤
      1 / (Real.sqrt t * Real.sqrt (1 + a ^ 2 * t)) +
        1 / a * (1 / (Real.sqrt (1 - t) * (1 + Real.sqrt (1 - t)))) := by
  have hr : 0 < Real.sqrt t := Real.sqrt_pos.mpr h0
  have hs : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr (by linarith)
  have hw : 0 < Real.sqrt (1 + a ^ 2 * t) := Real.sqrt_pos.mpr (by positivity)
  have hr2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt h0.le
  have hs2 : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have hw2 : Real.sqrt (1 + a ^ 2 * t) ^ 2 = 1 + a ^ 2 * t := Real.sq_sqrt (by positivity)
  have e : Real.sqrt (t * (1 - t) * (1 - -(a ^ 2) * t)) =
      Real.sqrt t * Real.sqrt (1 - t) * Real.sqrt (1 + a ^ 2 * t) := by
    rw [Real.sqrt_mul (mul_nonneg h0.le (by linarith)), Real.sqrt_mul h0.le]
    congr 2
    ring
  rw [e]
  generalize Real.sqrt t = r at *
  generalize Real.sqrt (1 - t) = s at *
  generalize Real.sqrt (1 + a ^ 2 * t) = w at *
  have hs1 : s ≤ 1 := by nlinarith
  have harw : a * r ≤ w := by
    by_contra h
    have h5 : w < a * r := not_le.mp h
    nlinarith [mul_pos ha hr]
  have key : a * (1 - s) * (1 + s) ≤ r * w := by
    have h2 : a * (1 - s) * (1 + s) = r * (a * r) := by
      have : (1 - s) * (1 + s) = r ^ 2 := by nlinarith
      rw [mul_assoc, this]
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left harw hr.le
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_pos hr hw]
  · have h3 : 1 / (r * s * w) = 1 / (r * w) + (1 - s) / (r * s * w) := by
      field_simp
      ring
    rw [h3]
    apply add_le_add_right
    rw [div_le_iff₀ (by positivity)]
    have h4 : 1 / a * (1 / (s * (1 + s))) * (r * s * w) = r * w / (a * (1 + s)) := by
      field_simp
    rw [h4, le_div_iff₀ (by positivity)]
    nlinarith [key]

theorem mo150291_bounds (a : ℝ) (ha : 0 < a) :
    2 / a * Real.arsinh a / Real.pi ≤ gaussHalf (-(a ^ 2)) ∧
    gaussHalf (-(a ^ 2)) ≤ (2 / a * Real.arsinh a + 1 / a * (2 * Real.log 2)) / Real.pi := by
  obtain ⟨hG, hGv⟩ := mo150291_intG a ha
  obtain ⟨hK, hKv⟩ := mo150291_intK
  have hU : MeasureTheory.IntegrableOn (fun t : ℝ => 1 / (Real.sqrt t * Real.sqrt (1 + a ^ 2 * t)) +
      1 / a * (1 / (Real.sqrt (1 - t) * (1 + Real.sqrt (1 - t))))) (Set.Ioo 0 1) :=
    hG.add (hK.const_mul (1 / a))
  have hm : Measurable (fun t : ℝ => 1 / Real.sqrt (t * (1 - t) * (1 - -(a ^ 2) * t))) := by
    fun_prop
  have hF : MeasureTheory.IntegrableOn (fun t : ℝ => 1 / Real.sqrt (t * (1 - t) * (1 - -(a ^ 2) * t)))
      (Set.Ioo 0 1) := by
    refine MeasureTheory.Integrable.mono' hU hm.aestronglyMeasurable ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall ?_)
    intro t ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mo150291_pt a t ha ht.1 ht.2).2
  have hlo : 2 / a * Real.arsinh a ≤
      ∫ t in Set.Ioo (0:ℝ) 1, 1 / Real.sqrt (t * (1 - t) * (1 - -(a ^ 2) * t)) := by
    rw [← hGv]
    exact MeasureTheory.setIntegral_mono_on hG hF measurableSet_Ioo
      (fun t ht => (mo150291_pt a t ha ht.1 ht.2).1)
  have hhi : ∫ t in Set.Ioo (0:ℝ) 1, 1 / Real.sqrt (t * (1 - t) * (1 - -(a ^ 2) * t)) ≤
      2 / a * Real.arsinh a + 1 / a * (2 * Real.log 2) := by
    rw [← hGv, ← hKv, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add hG (hK.const_mul (1 / a))]
    exact MeasureTheory.setIntegral_mono_on hF hU measurableSet_Ioo
      (fun t ht => (mo150291_pt a t ha ht.1 ht.2).2)
  have hg : gaussHalf (-(a ^ 2)) =
      (∫ t in Set.Ioo (0:ℝ) 1, 1 / Real.sqrt (t * (1 - t) * (1 - -(a ^ 2) * t))) / Real.pi := by
    unfold gaussHalf
    rw [← MeasureTheory.integral_div]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    show 1 / (Real.pi * Real.sqrt (t * (1 - t) * (1 - -(a ^ 2) * t))) =
      1 / Real.sqrt (t * (1 - t) * (1 - -(a ^ 2) * t)) / Real.pi
    rw [div_div, mul_comm]
  rw [hg]
  exact ⟨div_le_div_of_nonneg_right hlo Real.pi_pos.le, div_le_div_of_nonneg_right hhi Real.pi_pos.le⟩

theorem mo150291_U : Filter.Tendsto
    (fun a : ℝ => (1 + Real.log 6 / Real.log a) * Real.sqrt (1 + 1 / (2 * a ^ 2))) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun a : ℝ => Real.log 6 / Real.log a) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h2 : Filter.Tendsto (fun a : ℝ => 1 / (2 * a ^ 2)) Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact Filter.Tendsto.const_mul_atTop (by norm_num) (Filter.tendsto_pow_atTop (by norm_num))
  have h3 : Filter.Tendsto (fun a : ℝ => Real.sqrt (1 + 1 / (2 * a ^ 2))) Filter.atTop (nhds (Real.sqrt (1 + 0))) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add h2)
  have h4 := ((tendsto_const_nhds (x := (1:ℝ))).add h1).mul h3
  have e : (1 + 0) * Real.sqrt (1 + 0) = (1:ℝ) := by
    rw [add_zero, Real.sqrt_one, mul_one]
  rw [e] at h4
  exact h4

theorem mo150291_sandwich (a : ℝ) (ha : 2 ≤ a) :
    1 ≤ gaussHalf (-(a ^ 2)) /
        (1 / Real.pi * Real.sqrt (2 / (2 * a ^ 2 + 1)) * Real.log (2 * a ^ 2 + 1)) ∧
    gaussHalf (-(a ^ 2)) /
        (1 / Real.pi * Real.sqrt (2 / (2 * a ^ 2 + 1)) * Real.log (2 * a ^ 2 + 1)) ≤
      (1 + Real.log 6 / Real.log a) * Real.sqrt (1 + 1 / (2 * a ^ 2)) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨hlo, hhi⟩ := mo150291_bounds a ha0
  have hpi := Real.pi_pos
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hq0 : 0 < Real.sqrt (2 / (2 * a ^ 2 + 1)) := Real.sqrt_pos.mpr (by positivity)
  have f1 : Real.sqrt (2 / (2 * a ^ 2 + 1)) ≤ 1 / a := by
    rw [Real.sqrt_le_left (by positivity), div_pow, one_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have f2 : Real.sqrt (2 / (2 * a ^ 2 + 1)) * Real.sqrt (1 + 1 / (2 * a ^ 2)) = 1 / a := by
    rw [← Real.sqrt_mul (by positivity)]
    have : 2 / (2 * a ^ 2 + 1) * (1 + 1 / (2 * a ^ 2)) = (1 / a) ^ 2 := by
      field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  have f3 : 2 * Real.log a ≤ Real.log (2 * a ^ 2 + 1) := by
    have : Real.log (a ^ 2) = 2 * Real.log a := by
      rw [Real.log_pow]
      norm_num
    rw [← this]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hs1 : a ≤ Real.sqrt (1 + a ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hs2 : Real.sqrt (1 + a ^ 2) ≤ 2 * a := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have f4 : Real.log (2 * a ^ 2 + 1) ≤ 2 * Real.arsinh a := by
    have h1 : Real.log ((2 * a) ^ 2) = 2 * Real.log (2 * a) := by
      rw [Real.log_pow]
      norm_num
    have h2 : Real.log (2 * a ^ 2 + 1) ≤ Real.log ((2 * a) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have h3 : Real.log (2 * a) ≤ Real.arsinh a := by
      unfold Real.arsinh
      exact Real.log_le_log (by positivity) (by linarith)
    linarith
  have f5 : Real.arsinh a + Real.log 2 ≤ Real.log a + Real.log 6 := by
    have h1 : Real.arsinh a ≤ Real.log (3 * a) := by
      unfold Real.arsinh
      exact Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (3 * a) = Real.log 3 + Real.log a :=
      Real.log_mul (by norm_num) ha0.ne'
    have h3 : Real.log 6 = Real.log 3 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hl0 : 0 < Real.log (2 * a ^ 2 + 1) := by linarith
  have hD : 0 < 1 / Real.pi * Real.sqrt (2 / (2 * a ^ 2 + 1)) * Real.log (2 * a ^ 2 + 1) := by
    positivity
  constructor
  · rw [one_le_div hD]
    refine le_trans ?_ hlo
    have : Real.sqrt (2 / (2 * a ^ 2 + 1)) * Real.log (2 * a ^ 2 + 1) ≤
        1 / a * (2 * Real.arsinh a) := mul_le_mul f1 f4 hl0.le (by positivity)
    calc 1 / Real.pi * Real.sqrt (2 / (2 * a ^ 2 + 1)) * Real.log (2 * a ^ 2 + 1)
        = Real.sqrt (2 / (2 * a ^ 2 + 1)) * Real.log (2 * a ^ 2 + 1) / Real.pi := by ring
      _ ≤ 1 / a * (2 * Real.arsinh a) / Real.pi := div_le_div_of_nonneg_right this hpi.le
      _ = 2 / a * Real.arsinh a / Real.pi := by ring
  · rw [div_le_iff₀ hD]
    calc gaussHalf (-(a ^ 2))
        ≤ (2 / a * Real.arsinh a + 1 / a * (2 * Real.log 2)) / Real.pi := hhi
      _ = 2 / a * (Real.arsinh a + Real.log 2) / Real.pi := by ring
      _ ≤ 2 / a * (Real.log a + Real.log 6) / Real.pi := by gcongr
      _ = (1 + Real.log 6 / Real.log a) * (2 * Real.log a) / (a * Real.pi) := by
        field_simp
      _ ≤ (1 + Real.log 6 / Real.log a) * Real.log (2 * a ^ 2 + 1) / (a * Real.pi) := by
        gcongr
      _ = (1 + Real.log 6 / Real.log a) *
            (Real.sqrt (2 / (2 * a ^ 2 + 1)) * Real.sqrt (1 + 1 / (2 * a ^ 2))) *
            Real.log (2 * a ^ 2 + 1) / Real.pi := by
        rw [f2]
        field_simp
      _ = (1 + Real.log 6 / Real.log a) * Real.sqrt (1 + 1 / (2 * a ^ 2)) *
            (1 / Real.pi * Real.sqrt (2 / (2 * a ^ 2 + 1)) * Real.log (2 * a ^ 2 + 1)) := by
        ring

end MO150291Corrected

open OMA.S_mo_150291 MO150291Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_150291.main := by
  intro Λ hΛ
  have hat : Filter.Tendsto (fun u : ℝ => Real.sqrt ((u / Λ ^ 2 - 1) / 2))
      Filter.atTop Filter.atTop := by
    refine Real.tendsto_sqrt_atTop.comp ?_
    refine Filter.Tendsto.atTop_div_const (by norm_num) ?_
    refine Filter.tendsto_atTop_add_const_right _ _ ?_
    exact Filter.Tendsto.atTop_div_const (by positivity) Filter.tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (mo150291_U.comp hat) ?_ ?_
  all_goals
    filter_upwards [Filter.eventually_ge_atTop (9 * Λ ^ 2)] with u hu
    have hv : 9 ≤ u / Λ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      exact hu
    have hu0 : 0 < u := by nlinarith [pow_pos hΛ 2]
    have ha2 : Real.sqrt ((u / Λ ^ 2 - 1) / 2) ^ 2 = (u / Λ ^ 2 - 1) / 2 :=
      Real.sq_sqrt (by linarith)
    have ha : 2 ≤ Real.sqrt ((u / Λ ^ 2 - 1) / 2) := Real.le_sqrt_of_sq_le (by linarith)
    have e1 : (1 - u / Λ ^ 2) / 2 = -(Real.sqrt ((u / Λ ^ 2 - 1) / 2) ^ 2) := by
      rw [ha2]
      ring
    have e2 : 2 * Real.sqrt ((u / Λ ^ 2 - 1) / 2) ^ 2 + 1 = u / Λ ^ 2 := by
      rw [ha2]
      ring
    have e3 : Λ / Real.pi * Real.sqrt (2 / u) * Real.log (u / Λ ^ 2) =
        1 / Real.pi * Real.sqrt (2 / (2 * Real.sqrt ((u / Λ ^ 2 - 1) / 2) ^ 2 + 1)) *
          Real.log (2 * Real.sqrt ((u / Λ ^ 2 - 1) / 2) ^ 2 + 1) := by
      rw [e2]
      have : (2:ℝ) / (u / Λ ^ 2) = 2 / u * Λ ^ 2 := by
        field_simp
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hΛ.le]
      ring
    have hsw := mo150291_sandwich (Real.sqrt ((u / Λ ^ 2 - 1) / 2)) ha
    rw [← e1, ← e3] at hsw
  · exact hsw.1
  · exact hsw.2
