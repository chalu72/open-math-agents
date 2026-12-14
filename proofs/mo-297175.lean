import OMAStatements.S_mo_297175

import Mathlib

/-!
# MathOverflow 297175: L² bound for the mild solution with the multiplier e^{−(t−s)ξ²}

Minkowski / Cauchy–Schwarz in time and Tonelli.
-/

namespace MO297175Corrected
open OMA.S_mo_297175 MeasureTheory Set

theorem p115_sq (f : ℝ → ℝ) (μ : MeasureTheory.Measure ℝ) :
    MeasureTheory.eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num [ENNReal.rpow_two]

theorem p115_pt {F : ℝ → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) {t : ℝ} (ht : 0 < t)
    (ξ : ℝ) :
    ‖mild F t ξ‖ₑ ^ 2 ≤ ENNReal.ofReal t * ∫⁻ s in Set.Ioc 0 t, ‖F s ξ‖ₑ ^ 2 := by
  have hmeas : Measurable (fun s => F s ξ) := hF.comp measurable_prodMk_right
  have h1 : ‖mild F t ξ‖ₑ ≤ ∫⁻ s in Set.Ioc 0 t, ‖F s ξ‖ₑ := by
    rw [mild, intervalIntegral.integral_of_le ht.le]
    refine (MeasureTheory.enorm_integral_le_lintegral_enorm _).trans ?_
    refine MeasureTheory.setLIntegral_mono' measurableSet_Ioc (fun s hs => ?_)
    rw [enorm_mul]
    have he : ‖Real.exp (-((t - s) * ξ ^ 2))‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal (Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr ?_)
      have := hs.2
      nlinarith [sq_nonneg ξ]
    calc ‖Real.exp (-((t - s) * ξ ^ 2))‖ₑ * ‖F s ξ‖ₑ ≤ 1 * ‖F s ξ‖ₑ := by gcongr
      _ = ‖F s ξ‖ₑ := one_mul _
  have h2 := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc 0 t)) (p := 1) (q := 2)
    one_le_two hmeas.aestronglyMeasurable
  rw [MeasureTheory.eLpNorm_one_eq_lintegral_enorm, MeasureTheory.Measure.restrict_apply_univ,
    Real.volume_Ioc, ENNReal.toReal_one, ENNReal.toReal_ofNat, sub_zero] at h2
  calc ‖mild F t ξ‖ₑ ^ 2 ≤ (MeasureTheory.eLpNorm (fun s => F s ξ) 2
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc 0 t)) *
        ENNReal.ofReal t ^ (1 / 1 - 1 / 2 : ℝ)) ^ 2 := by gcongr; exact h1.trans h2
    _ = ENNReal.ofReal t * ∫⁻ s in Set.Ioc 0 t, ‖F s ξ‖ₑ ^ 2 := by
      rw [mul_pow, p115_sq, mul_comm, ← ENNReal.rpow_two (ENNReal.ofReal t ^ _),
        ← ENNReal.rpow_mul]
      norm_num

theorem p115_memLp {F : ℝ → ℝ → ℝ} (hF : Measurable (Function.uncurry F))
    (hFs : ∀ s, MeasureTheory.MemLp (F s) 2 MeasureTheory.volume)
    (hL : MeasureTheory.MemLp (fun s => (MeasureTheory.eLpNorm (F s) 2 MeasureTheory.volume).toReal) 2
      (MeasureTheory.volume.restrict (Set.Ici 0)))
    {t : ℝ} (ht : 0 < t) : MeasureTheory.MemLp (mild F t) 2 MeasureTheory.volume := by
  have hsw : Measurable (fun p : ℝ × ℝ => F p.2 p.1) := hF.comp measurable_swap
  have hmeas : MeasureTheory.AEStronglyMeasurable (mild F t) MeasureTheory.volume := by
    have : mild F t = fun ξ => ∫ s, Real.exp (-((t - s) * ξ ^ 2)) * F s ξ
        ∂(MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc 0 t)) := by
      funext ξ; exact intervalIntegral.integral_of_le ht.le
    rw [this]
    refine (MeasureTheory.StronglyMeasurable.integral_prod_right
      (f := fun ξ s => Real.exp (-((t - s) * ξ ^ 2)) * F s ξ) ?_).aestronglyMeasurable
    refine Measurable.stronglyMeasurable ?_
    exact Measurable.mul (by fun_prop) hsw
  refine ⟨hmeas, ?_⟩
  have hL2 := (MeasureTheory.eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero
    ENNReal.ofNat_ne_top).mp hL.2
  rw [MeasureTheory.eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero
    ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hL2 ⊢
  calc ∫⁻ ξ, ‖mild F t ξ‖ₑ ^ 2
      ≤ ∫⁻ ξ, ENNReal.ofReal t * ∫⁻ s in Set.Ioc 0 t, ‖F s ξ‖ₑ ^ 2 :=
        MeasureTheory.lintegral_mono (p115_pt hF ht)
    _ = ENNReal.ofReal t * ∫⁻ s in Set.Ioc 0 t, ∫⁻ ξ, ‖F s ξ‖ₑ ^ 2 := by
        rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          MeasureTheory.lintegral_lintegral_swap]
        exact (hsw.enorm.pow_const 2).aemeasurable
    _ = ENNReal.ofReal t * ∫⁻ s in Set.Ioc 0 t,
          ‖(MeasureTheory.eLpNorm (F s) 2 MeasureTheory.volume).toReal‖ₑ ^ 2 := by
        congr 1
        refine MeasureTheory.lintegral_congr (fun s => ?_)
        rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hFs s).2.ne,
          p115_sq]
    _ ≤ ENNReal.ofReal t * ∫⁻ s in Set.Ici 0,
          ‖(MeasureTheory.eLpNorm (F s) 2 MeasureTheory.volume).toReal‖ₑ ^ 2 := by
        gcongr
        exact fun x hx => Set.mem_Ici.mpr hx.1.le
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL2

end MO297175Corrected

open OMA.S_mo_297175 MO297175Corrected MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_297175.main := by
  intro F hF _ hFs hL t ht
  have hm := p115_memLp hF hFs hL ht
  exact ⟨hm.toLp _, hm.coeFn_toLp, fun V hV => MeasureTheory.Lp.ext (hV.trans hm.coeFn_toLp.symm)⟩
