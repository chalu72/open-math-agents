import OMAStatements.S_mo_390637

import Mathlib

/-!
# Bernstein-type inequality of MathOverflow 390637 for 1 ≤ p ≤ 2

Write V = |E|, M = ‖f‖_∞, N_r = ‖f‖_r.
1. Fourier inversion gives |f(x)| ≤ ∫ |𝓕 f| (`p304_pointwise`); 𝓕 f vanishes off E, so by Hölder on E and
   Plancherel M ≤ V^(1/2) N_2 (`p304_holder`, `p304_plancherel`, `p304_sup`).
2. For p ≤ r < ∞, N_r ≤ M^(1 - p/r) N_p^(p/r) (`p304_interp`).
3. With r = 2 (the only use of p ≤ 2), steps 1 and 2 give M ≤ V^(1/p) N_p (`p304_alg`); this is the case q = ∞.
4. For q < ∞, step 2 with r = q gives N_q ≤ M^(1 - p/q) N_p^(p/q) ≤ V^(1/p - 1/q) N_p (`p304_final`).
Everything is done in ℝ≥0∞, so |E| = 0, |E| = ∞ and p = q need no separate treatment.
-/

namespace Mo390637Corrected
open OMA.S_mo_390637

/-- Real arithmetic: `1 / a * (a / b) = 1 / b`. -/
theorem p304_real_aux (a b : ℝ) (ha : a ≠ 0) : 1 / a * (a / b) = 1 / b := by
  rw [one_div a, ← mul_div_assoc, inv_mul_cancel₀ ha]

/-- Real arithmetic: `a / 2 * (2 / a) = 1`. -/
theorem p304_real_aux2 (a : ℝ) (ha : a ≠ 0) : a / 2 * (2 / a) = 1 := by
  rw [div_mul_div_comm, mul_comm a 2, div_self (mul_ne_zero two_ne_zero ha)]

/-- Real arithmetic: `(b - a) * (1 / b) = 1 - a / b`. -/
theorem p304_real_aux3 (a b : ℝ) (hb : b ≠ 0) : (b - a) * (1 / b) = 1 - a / b := by
  rw [sub_mul, mul_one_div, mul_one_div, div_self hb]

/-- Interpolation between an exponent `r` and the essential supremum, on the level of
lower Lebesgue integrals. -/
theorem p304_lint {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (g : α → ℂ)
    (hg : MeasureTheory.AEStronglyMeasurable g μ) (r s : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) :
    ∫⁻ x, ‖g x‖ₑ ^ s ∂μ ≤
      MeasureTheory.eLpNormEssSup g μ ^ (s - r) * ∫⁻ x, ‖g x‖ₑ ^ r ∂μ := by
  have hm : AEMeasurable (fun x => ‖g x‖ₑ ^ r) μ := hg.enorm.pow_const r
  have hsr : (0 : ℝ) ≤ s - r := sub_nonneg.mpr hrs
  calc ∫⁻ x, ‖g x‖ₑ ^ s ∂μ
      ≤ ∫⁻ x, MeasureTheory.eLpNormEssSup g μ ^ (s - r) * ‖g x‖ₑ ^ r ∂μ := by
        refine MeasureTheory.lintegral_mono_ae ?_
        filter_upwards [MeasureTheory.enorm_ae_le_eLpNormEssSup g μ] with x hx
        have h1 : ‖g x‖ₑ ^ s = ‖g x‖ₑ ^ (s - r) * ‖g x‖ₑ ^ r := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ hsr hr, sub_add_cancel]
        exact h1.le.trans (mul_le_mul' (ENNReal.rpow_le_rpow hx hsr) le_rfl)
    _ = MeasureTheory.eLpNormEssSup g μ ^ (s - r) * ∫⁻ x, ‖g x‖ₑ ^ r ∂μ :=
        MeasureTheory.lintegral_const_mul'' _ hm

/-- Interpolation `‖g‖_q ≤ ‖g‖_∞ ^ (1 - p/q) * ‖g‖_p ^ (p/q)` for `p ≤ q < ∞`. -/
theorem p304_interp {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (g : α → ℂ)
    (hg : MeasureTheory.AEStronglyMeasurable g μ) (p q : ENNReal) (hp : p ≠ 0) (hpq : p ≤ q)
    (hq : q ≠ ⊤) :
    MeasureTheory.eLpNorm g q μ ≤
      MeasureTheory.eLpNormEssSup g μ ^ (1 - p.toReal / q.toReal) *
        MeasureTheory.eLpNorm g p μ ^ (p.toReal / q.toReal) := by
  have hpt : p ≠ ⊤ := by
    intro h
    rw [h] at hpq
    exact hq (top_le_iff.mp hpq)
  have hq0 : q ≠ 0 := by
    intro h
    rw [h] at hpq
    exact hp (nonpos_iff_eq_zero.mp hpq)
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp hpt
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hpq' : p.toReal ≤ q.toReal := (ENNReal.toReal_le_toReal hpt hq).mpr hpq
  have hinv : (0 : ℝ) ≤ 1 / q.toReal := one_div_nonneg.mpr hq'.le
  have h1 := p304_lint μ g hg p.toReal q.toReal hp'.le hpq'
  have h2 := ENNReal.rpow_le_rpow h1 hinv
  rw [ENNReal.mul_rpow_of_nonneg _ _ hinv, ← ENNReal.rpow_mul,
    p304_real_aux3 p.toReal q.toReal hq'.ne'] at h2
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (f := g) hq0 hq,
    MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (f := g) hp hpt, ← ENNReal.rpow_mul,
    p304_real_aux p.toReal q.toReal hp'.ne']
  exact h2

/-- The algebraic core: from the sup bound and the `L²` interpolation one gets
`M ≤ V ^ (1 / a) * Np`. -/
theorem p304_alg (M V N2 Np : ENNReal) (a : ℝ) (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hMtop : M ≠ ⊤)
    (h1 : M ≤ V ^ (1 / 2 : ℝ) * N2) (h2 : N2 ≤ M ^ (1 - a / 2) * Np ^ (a / 2)) :
    M ≤ V ^ (1 / a) * Np := by
  rcases eq_or_ne M 0 with hM0 | hM0
  · rw [hM0]
    exact zero_le
  have ha : 0 < a := by linarith
  have hc0 : (0 : ℝ) ≤ 1 - a / 2 := by linarith
  have hc : M ^ (1 - a / 2) ≠ 0 := by
    intro h
    rw [ENNReal.rpow_eq_zero_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact hM0 h
    · exact hMtop h
  have hc' : M ^ (1 - a / 2) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hc0 hMtop
  have hsum : a / 2 + (1 - a / 2) = 1 := by ring
  have hsplit : M ^ (a / 2) * M ^ (1 - a / 2) = M := by
    rw [← ENNReal.rpow_add _ _ hM0 hMtop, hsum, ENNReal.rpow_one]
  have h3 : M ^ (a / 2) * M ^ (1 - a / 2) ≤
      (V ^ (1 / 2 : ℝ) * Np ^ (a / 2)) * M ^ (1 - a / 2) := by
    calc M ^ (a / 2) * M ^ (1 - a / 2) = M := hsplit
      _ ≤ V ^ (1 / 2 : ℝ) * N2 := h1
      _ ≤ V ^ (1 / 2 : ℝ) * (M ^ (1 - a / 2) * Np ^ (a / 2)) := mul_le_mul' le_rfl h2
      _ = (V ^ (1 / 2 : ℝ) * Np ^ (a / 2)) * M ^ (1 - a / 2) := by
        rw [mul_assoc, mul_comm (Np ^ (a / 2)) (M ^ (1 - a / 2))]
  have h4 : M ^ (a / 2) ≤ V ^ (1 / 2 : ℝ) * Np ^ (a / 2) :=
    (ENNReal.mul_le_mul_iff_left hc hc').mp h3
  have h2a : (0 : ℝ) ≤ 2 / a := div_nonneg zero_le_two ha.le
  have h5 := ENNReal.rpow_le_rpow h4 h2a
  rw [ENNReal.mul_rpow_of_nonneg _ _ h2a, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, p304_real_aux2 a ha.ne', p304_real_aux 2 a two_ne_zero] at h5
  simp only [ENNReal.rpow_one] at h5
  exact h5

/-- Hölder on the spectral set: a function vanishing outside `E` has
`∫ |F| ≤ |E|^(1/2) ‖F‖₂`. -/
theorem p304_holder {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (F : α → ℂ)
    (hF : MeasureTheory.AEStronglyMeasurable F μ) (E : Set α) (hE : MeasurableSet E)
    (hsupp : ∀ ξ, ξ ∉ E → F ξ = 0) :
    ∫⁻ ξ, ‖F ξ‖ₑ ∂μ ≤ μ E ^ (1 / 2 : ℝ) * MeasureTheory.eLpNorm F 2 μ := by
  have hA : ∫⁻ ξ, ‖F ξ‖ₑ ∂μ = ∫⁻ ξ, ‖F ξ‖ₑ ∂(μ.restrict E) := by
    rw [← MeasureTheory.lintegral_indicator hE]
    refine MeasureTheory.lintegral_congr fun ξ => ?_
    by_cases hξ : ξ ∈ E
    · rw [Set.indicator_of_mem hξ]
    · rw [Set.indicator_of_notMem hξ, hsupp ξ hξ, enorm_zero]
  have hB : ∫⁻ ξ, ‖F ξ‖ₑ ∂(μ.restrict E) ≤
      MeasureTheory.eLpNorm F 2 (μ.restrict E) * μ E ^ (1 / 2 : ℝ) := by
    have h := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict E) (f := F)
      (p := 1) (q := 2) one_le_two hF.restrict
    have he : (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal) = (1 / 2 : ℝ) := by
      rw [ENNReal.toReal_one, ENNReal.toReal_ofNat]
      norm_num
    rw [MeasureTheory.eLpNorm_one_eq_lintegral_enorm, MeasureTheory.Measure.restrict_apply_univ,
      he] at h
    exact h
  calc ∫⁻ ξ, ‖F ξ‖ₑ ∂μ = ∫⁻ ξ, ‖F ξ‖ₑ ∂(μ.restrict E) := hA
    _ ≤ MeasureTheory.eLpNorm F 2 (μ.restrict E) * μ E ^ (1 / 2 : ℝ) := hB
    _ ≤ MeasureTheory.eLpNorm F 2 μ * μ E ^ (1 / 2 : ℝ) :=
        mul_le_mul' (MeasureTheory.eLpNorm_mono_measure F MeasureTheory.Measure.restrict_le_self)
          le_rfl
    _ = μ E ^ (1 / 2 : ℝ) * MeasureTheory.eLpNorm F 2 μ := mul_comm _ _

/-- The function-level Fourier transform of a Schwartz function is the coercion of its
Schwartz-level Fourier transform. -/
theorem p304_coe {d : ℕ} (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    FourierTransform.fourier (f : EuclideanSpace ℝ (Fin d) → ℂ) =
      ((FourierTransform.fourier f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
        EuclideanSpace ℝ (Fin d) → ℂ) :=
  (SchwartzMap.fourier_coe f).symm

/-- Pointwise bound from Fourier inversion: `|f x| ≤ ∫ |𝓕 f|`. -/
theorem p304_pointwise {d : ℕ} (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖f x‖ₑ ≤ ∫⁻ ξ, ‖FourierTransform.fourier (f : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ₑ
      ∂MeasureTheory.volume := by
  have hF : MeasureTheory.Integrable
      (FourierTransform.fourier (f : EuclideanSpace ℝ (Fin d) → ℂ)) MeasureTheory.volume := by
    rw [p304_coe f]
    exact SchwartzMap.integrable _
  have hinv : FourierTransformInv.fourierInv
      (FourierTransform.fourier (f : EuclideanSpace ℝ (Fin d) → ℂ)) =
        (f : EuclideanSpace ℝ (Fin d) → ℂ) :=
    Continuous.fourierInv_fourier_eq f.continuous f.integrable hF
  have key : ‖f x‖ₑ = ‖FourierTransformInv.fourierInv
      (FourierTransform.fourier (f : EuclideanSpace ℝ (Fin d) → ℂ)) x‖ₑ := by
    rw [hinv]
  rw [key, Real.fourierInv_eq]
  refine (MeasureTheory.enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  refine MeasureTheory.lintegral_congr fun ξ => ?_
  rw [← ofReal_norm, ← ofReal_norm, Circle.norm_smul]

/-- Plancherel for Schwartz functions in terms of `eLpNorm`. -/
theorem p304_plancherel {d : ℕ} (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    MeasureTheory.eLpNorm (FourierTransform.fourier (f : EuclideanSpace ℝ (Fin d) → ℂ)) 2
        MeasureTheory.volume =
      MeasureTheory.eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) 2 MeasureTheory.volume := by
  have h := SchwartzMap.norm_fourier_toL2_eq f
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp] at h
  rw [p304_coe f]
  exact (ENNReal.toReal_eq_toReal_iff'
    (SchwartzMap.eLpNorm_lt_top (FourierTransform.fourier f) 2 MeasureTheory.volume).ne
    (SchwartzMap.eLpNorm_lt_top f 2 MeasureTheory.volume).ne).mp h

/-- The sup bound `‖f‖_∞ ≤ |E|^(1/2) ‖f‖₂`. -/
theorem p304_sup {d : ℕ} (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E)
    (hsupp : tsupport (FourierTransform.fourier (f : EuclideanSpace ℝ (Fin d) → ℂ)) ⊆ E) :
    MeasureTheory.eLpNormEssSup (f : EuclideanSpace ℝ (Fin d) → ℂ) MeasureTheory.volume ≤
      MeasureTheory.volume E ^ (1 / 2 : ℝ) *
        MeasureTheory.eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) 2 MeasureTheory.volume := by
  have hFc : Continuous (FourierTransform.fourier (f : EuclideanSpace ℝ (Fin d) → ℂ)) := by
    rw [p304_coe f]
    exact SchwartzMap.continuous _
  have hH := p304_holder MeasureTheory.volume
    (FourierTransform.fourier (f : EuclideanSpace ℝ (Fin d) → ℂ)) hFc.aestronglyMeasurable E hE
    (fun ξ hξ => image_eq_zero_of_notMem_tsupport (fun h => hξ (hsupp h)))
  rw [p304_plancherel f] at hH
  refine MeasureTheory.eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun x => ?_)
  exact (p304_pointwise f x).trans hH

/-- The repaired inequality, with all names written out. -/
theorem p304_final {d : ℕ} (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E)
    (hsupp : tsupport (FourierTransform.fourier (f : EuclideanSpace ℝ (Fin d) → ℂ)) ⊆ E)
    (p q : ENNReal) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hpq : p ≤ q) :
    MeasureTheory.eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) q MeasureTheory.volume ≤
      (MeasureTheory.volume E) ^ (1 / p.toReal - 1 / q.toReal) *
        MeasureTheory.eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) p MeasureTheory.volume := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hpt : p ≠ ⊤ := (lt_of_le_of_lt hp2 ENNReal.ofNat_lt_top).ne
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have ha1 : 1 ≤ p.toReal := by
    have h := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt).mpr hp1
    rw [ENNReal.toReal_one] at h
    exact h
  have ha2 : p.toReal ≤ 2 := by
    have h := (ENNReal.toReal_le_toReal hpt ENNReal.ofNat_ne_top).mpr hp2
    rw [ENNReal.toReal_ofNat] at h
    exact h
  have hmeas : MeasureTheory.AEStronglyMeasurable (f : EuclideanSpace ℝ (Fin d) → ℂ)
      MeasureTheory.volume := f.continuous.aestronglyMeasurable
  have hMtop : MeasureTheory.eLpNormEssSup (f : EuclideanSpace ℝ (Fin d) → ℂ)
      MeasureTheory.volume ≠ ⊤ := by
    have h := SchwartzMap.eLpNorm_lt_top f ⊤ MeasureTheory.volume
    rw [MeasureTheory.eLpNorm_exponent_top] at h
    exact h.ne
  have hsup := p304_sup f E hE hsupp
  have h2 := p304_interp MeasureTheory.volume (f : EuclideanSpace ℝ (Fin d) → ℂ) hmeas p 2 hp0 hp2
    ENNReal.ofNat_ne_top
  rw [ENNReal.toReal_ofNat] at h2
  have hK := p304_alg _ _ _ _ p.toReal ha1 ha2 hMtop hsup h2
  rcases eq_or_ne q ⊤ with hq | hq
  · subst hq
    rw [MeasureTheory.eLpNorm_exponent_top, ENNReal.toReal_top, div_zero, sub_zero]
    exact hK
  · have hq0 : q ≠ 0 := by
      intro h
      rw [h] at hpq
      exact hp0 (nonpos_iff_eq_zero.mp hpq)
    have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
    have hpq' : p.toReal ≤ q.toReal := (ENNReal.toReal_le_toReal hpt hq).mpr hpq
    have hc0 : (0 : ℝ) ≤ 1 - p.toReal / q.toReal := sub_nonneg.mpr ((div_le_one hq').mpr hpq')
    have hd0 : (0 : ℝ) ≤ p.toReal / q.toReal := div_nonneg hp'.le hq'.le
    have hI := p304_interp MeasureTheory.volume (f : EuclideanSpace ℝ (Fin d) → ℂ) hmeas p q hp0
      hpq hq
    have he : 1 / p.toReal * (1 - p.toReal / q.toReal) = 1 / p.toReal - 1 / q.toReal := by
      rw [mul_sub, mul_one, p304_real_aux p.toReal q.toReal hp'.ne']
    refine hI.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hK hc0) le_rfl).trans (le_of_eq ?_))
    rw [ENNReal.mul_rpow_of_nonneg _ _ hc0, ← ENNReal.rpow_mul, mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ hc0 hd0, sub_add_cancel, ENNReal.rpow_one, he]

end Mo390637Corrected

open OMA.S_mo_390637 Mo390637Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_390637.main := by
  intro d _ f E hE hsupp p q hp1 hp2 hpq
  exact p304_final f E hE hsupp p q hp1 hp2 hpq
