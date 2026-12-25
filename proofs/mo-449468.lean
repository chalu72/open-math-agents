import OMAStatements.S_mo_449468

import Mathlib

/-!
# The energy-shell limit with the normalisation constant

No surface measure, coarea formula, flow or inverse function theorem is used.
1. Averaging identity: for a direction v and T > 0, translation invariance of the volume and Fubini give
   ∫ F = ∫ (1/T) ∫_0^T F(x + s v) ds dx.
2. Local limit: near a point of the level set choose v with D_v H ≥ c > 0. On each line s ↦ H(x + s v) is
   strictly increasing, so the slice of the shell is an interval; the normalised slice integrals converge
   (fundamental theorem of calculus) and are bounded by 2M/(cT); dominated convergence gives the limit of
   (1/δ) ∫_shell f for f supported near the point.
3. Global limit: a finite partition of unity on the compact band gives the limit L(f) for every bounded
   continuous f.
4. L is a positive linear functional on compactly supported continuous functions; the
   Riesz-Markov-Kakutani theorem gives a measure μ₀, carried by the level set and finite; bounded continuous
   f is handled by a cut-off equal to 1 on the band.
5. L(1) > 0 by a lower bound on the slice lengths over a ball of base points. C = 1/L(1), μ = C·μ₀.
-/

namespace Mo449468Corrected
open OMA.S_mo_449468 MeasureTheory Filter Set Topology

/-- Mean value inequality (lower) on `[0,T]`. -/
theorem p354_slope_ineq (g g' : ℝ → ℝ) (T c : ℝ)
    (hd : ∀ s ∈ Set.Icc (0:ℝ) T, HasDerivAt g (g' s) s)
    (hc : ∀ s ∈ Set.Icc (0:ℝ) T, c ≤ g' s) :
    ∀ s ∈ Set.Icc (0:ℝ) T, ∀ t ∈ Set.Icc (0:ℝ) T, s ≤ t → c * (t - s) ≤ g t - g s := by
  have hcont : ContinuousOn g (Set.Icc (0:ℝ) T) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Icc (0:ℝ) T)) := fun s hs =>
    (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
  exact (convex_Icc (0:ℝ) T).mul_sub_le_image_sub_of_le_deriv hcont hdiff
    (fun s hs => by rw [(hd s (interior_subset hs)).deriv]; exact hc s (interior_subset hs))

/-- Mean value inequality (upper) on `[0,T]`. -/
theorem p354_slope_ineq_up (g g' : ℝ → ℝ) (T C : ℝ)
    (hd : ∀ s ∈ Set.Icc (0:ℝ) T, HasDerivAt g (g' s) s)
    (hC : ∀ s ∈ Set.Icc (0:ℝ) T, g' s ≤ C) :
    ∀ s ∈ Set.Icc (0:ℝ) T, ∀ t ∈ Set.Icc (0:ℝ) T, s ≤ t → g t - g s ≤ C * (t - s) := by
  have hcont : ContinuousOn g (Set.Icc (0:ℝ) T) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Icc (0:ℝ) T)) := fun s hs =>
    (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
  exact (convex_Icc (0:ℝ) T).image_sub_le_mul_sub_of_deriv_le hcont hdiff
    (fun s hs => by rw [(hd s (interior_subset hs)).deriv]; exact hC s (interior_subset hs))

/-- The slice of a shell along a line on which the function increases at rate at least `c`
has length at most `2 δ / c`; bound for the slice integral. -/
theorem p354_slice_bound (g g' : ℝ → ℝ) (T c : ℝ) (hgc : Continuous g)
    (hd : ∀ s ∈ Set.Icc (0:ℝ) T, HasDerivAt g (g' s) s)
    (hc : ∀ s ∈ Set.Icc (0:ℝ) T, c ≤ g' s) (hc0 : 0 < c)
    (ψ : ℝ → ℝ) (M : ℝ) (hM : ∀ s, |ψ s| ≤ M) (E δ : ℝ) (hδ : 0 < δ) :
    |∫ s in Set.Icc (0:ℝ) T, (g ⁻¹' Set.Icc E (E + δ)).indicator ψ s| ≤ M * (2 * δ / c) := by
  have hms : MeasurableSet (g ⁻¹' Set.Icc E (E + δ)) := measurableSet_Icc.preimage hgc.measurable
  rw [MeasureTheory.setIntegral_indicator hms]
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hdc : 0 ≤ δ / c := by positivity
  by_cases hne : (Set.Icc (0:ℝ) T ∩ g ⁻¹' Set.Icc E (E + δ)).Nonempty
  · obtain ⟨s₁, hs₁⟩ := hne
    have h1 := p354_slope_ineq g g' T c hd hc
    have hsub : Set.Icc (0:ℝ) T ∩ g ⁻¹' Set.Icc E (E + δ)
        ⊆ Set.Icc (s₁ - δ / c) (s₁ + δ / c) := by
      intro s hs
      rcases le_total s s₁ with h | h
      · have h2 := h1 s hs.1 s₁ hs₁.1 h
        have h3 : c * (s₁ - s) ≤ δ := by
          have := hs.2.1; have := hs₁.2.2; linarith
        have h4 : s₁ - s ≤ δ / c := by rw [le_div_iff₀ hc0]; linarith
        exact ⟨by linarith, by linarith⟩
      · have h2 := h1 s₁ hs₁.1 s hs.1 h
        have h3 : c * (s - s₁) ≤ δ := by
          have := hs.2.2; have := hs₁.2.1; linarith
        have h4 : s - s₁ ≤ δ / c := by rw [le_div_iff₀ hc0]; linarith
        exact ⟨by linarith, by linarith⟩
    have hvol : MeasureTheory.volume (Set.Icc (0:ℝ) T ∩ g ⁻¹' Set.Icc E (E + δ))
        ≤ ENNReal.ofReal (2 * δ / c) := by
      refine le_trans (MeasureTheory.measure_mono hsub) ?_
      rw [Real.volume_Icc]
      apply le_of_eq
      congr 1
      ring
    have hlt : MeasureTheory.volume (Set.Icc (0:ℝ) T ∩ g ⁻¹' Set.Icc E (E + δ)) < ⊤ :=
      lt_of_le_of_lt hvol ENNReal.ofReal_lt_top
    have h5 := MeasureTheory.norm_setIntegral_le_of_norm_le_const hlt (C := M) (f := ψ)
      (fun s _ => by rw [Real.norm_eq_abs]; exact hM s)
    rw [Real.norm_eq_abs] at h5
    refine le_trans h5 (mul_le_mul_of_nonneg_left ?_ hM0)
    rw [MeasureTheory.measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, MeasureTheory.Measure.restrict_empty, MeasureTheory.integral_zero_measure, abs_zero]
    positivity

/-- The quotient of the primitive of `ψ` by the increment of `g` tends to `ψ / g'`. -/
theorem p354_Q_limit (g : ℝ → ℝ) (d s₀ : ℝ) (hd : HasDerivAt g d s₀) (hd0 : d ≠ 0)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    Filter.Tendsto (fun t => (∫ s in s₀..t, ψ s) / (g t - g s₀)) (nhdsWithin s₀ {s₀}ᶜ)
      (nhds (ψ s₀ / d)) := by
  have h1 : HasDerivAt (fun u => ∫ s in s₀..u, ψ s) (ψ s₀) s₀ :=
    intervalIntegral.integral_hasDerivAt_right (hψ.intervalIntegrable _ _)
      (hψ.stronglyMeasurableAtFilter _ _) hψ.continuousAt
  have h2 := (hasDerivAt_iff_tendsto_slope.mp h1).div (hasDerivAt_iff_tendsto_slope.mp hd) hd0
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : t - s₀ ≠ 0 := sub_ne_zero.mpr ht
  rw [Pi.div_apply, slope_def_field, slope_def_field, intervalIntegral.integral_same, sub_zero,
    div_div_div_cancel_right₀ hne]

/-- Module M1: the normalised slice integrals converge. -/
theorem p354_slice_limit (g g' : ℝ → ℝ) (T c : ℝ) (hT : 0 < T) (hgc : Continuous g)
    (hd : ∀ s ∈ Set.Icc (0:ℝ) T, HasDerivAt g (g' s) s)
    (hc : ∀ s ∈ Set.Icc (0:ℝ) T, c ≤ g' s) (hc0 : 0 < c)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) (E : ℝ) :
    ∃ ℓ : ℝ, Filter.Tendsto
      (fun δ : ℝ => (∫ s in Set.Icc (0:ℝ) T, (g ⁻¹' Set.Icc E (E + δ)).indicator ψ s) / δ)
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds ℓ) := by
  have hmono := p354_slope_ineq g g' T c hd hc
  have h0T : (0:ℝ) ∈ Set.Icc (0:ℝ) T := ⟨le_rfl, hT.le⟩
  have hTT : T ∈ Set.Icc (0:ℝ) T := ⟨hT.le, le_rfl⟩
  rcases lt_or_ge E (g 0) with h0 | h0
  · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    have hmem : Set.Ioo (0:ℝ) (g 0 - E) ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by linarith)
    filter_upwards [hmem] with δ hδ
    have hz : ∀ s ∈ Set.Icc (0:ℝ) T, (g ⁻¹' Set.Icc E (E + δ)).indicator ψ s = 0 := by
      intro s hs
      apply Set.indicator_of_notMem
      intro hmem
      have h1 := hmono 0 h0T s hs hs.1
      have h2 : 0 ≤ c * (s - 0) := mul_nonneg hc0.le (by linarith [hs.1])
      have h3 := hmem.2
      have h4 := hδ.2
      linarith
    rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hz, zero_div]
  rcases le_or_gt (g T) E with hTE | hTE
  · refine ⟨0, tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun δ => ?_)⟩
    change (0:ℝ) = (∫ s in Set.Icc (0:ℝ) T, (g ⁻¹' Set.Icc E (E + δ)).indicator ψ s) / δ
    rw [MeasureTheory.setIntegral_indicator (measurableSet_Icc.preimage hgc.measurable)]
    have hsub : Set.Icc (0:ℝ) T ∩ g ⁻¹' Set.Icc E (E + δ) ⊆ {T} := by
      intro s hs
      by_contra hne
      have hlt : s < T := lt_of_le_of_ne hs.1.2 hne
      have h1 := hmono s hs.1 T hTT hlt.le
      have h2 : 0 < c * (T - s) := mul_pos hc0 (sub_pos.mpr hlt)
      have h3 := hs.2.1
      linarith
    have hnull : MeasureTheory.volume (Set.Icc (0:ℝ) T ∩ g ⁻¹' Set.Icc E (E + δ)) = 0 :=
      MeasureTheory.measure_mono_null hsub Real.volume_singleton
    rw [MeasureTheory.Measure.restrict_eq_zero.mpr hnull, MeasureTheory.integral_zero_measure,
      zero_div]
  obtain ⟨s₀, hs₀, hgs₀⟩ := intermediate_value_Icc hT.le hgc.continuousOn
    (show E ∈ Set.Icc (g 0) (g T) from ⟨h0, hTE.le⟩)
  have hd0 : g' s₀ ≠ 0 := (lt_of_lt_of_le hc0 (hc s₀ hs₀)).ne'
  have hQ := p354_Q_limit g (g' s₀) s₀ (hd s₀ hs₀) hd0 ψ hψ
  refine ⟨ψ s₀ / g' s₀, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds] at hQ ⊢
  intro ε hε
  obtain ⟨η, hη, hQη⟩ := hQ ε hε
  refine ⟨min (c * η) (g T - E), lt_min (mul_pos hc0 hη) (by linarith), ?_⟩
  intro δ hδ0 hδ
  have hδ0' : (0:ℝ) < δ := hδ0
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ0'] at hδ
  have hδ1 : δ < c * η := lt_of_lt_of_le hδ (min_le_left _ _)
  have hδ2 : δ < g T - E := lt_of_lt_of_le hδ (min_le_right _ _)
  obtain ⟨s₁, hs₁, hgs₁⟩ := intermediate_value_Icc (a := s₀) (b := T) hs₀.2 hgc.continuousOn
    (show E + δ ∈ Set.Icc (g s₀) (g T) from ⟨by linarith, by linarith⟩)
  have hs₁I : s₁ ∈ Set.Icc (0:ℝ) T := ⟨le_trans hs₀.1 hs₁.1, hs₁.2⟩
  have hlt : s₀ < s₁ := by
    rcases eq_or_lt_of_le hs₁.1 with h | h
    · rw [← h] at hgs₁
      linarith
    · exact h
  have hlen := hmono s₀ hs₀ s₁ hs₁I hlt.le
  have hset : Set.Icc (0:ℝ) T ∩ g ⁻¹' Set.Icc E (E + δ) = Set.Icc s₀ s₁ := by
    ext s
    constructor
    · rintro ⟨hs, hsE⟩
      constructor
      · by_contra hlt'
        rw [_root_.not_le] at hlt'
        have h1 := hmono s hs s₀ hs₀ hlt'.le
        have h2 : 0 < c * (s₀ - s) := mul_pos hc0 (sub_pos.mpr hlt')
        have h3 := hsE.1
        linarith
      · by_contra hlt'
        rw [_root_.not_le] at hlt'
        have h1 := hmono s₁ hs₁I s hs hlt'.le
        have h2 : 0 < c * (s - s₁) := mul_pos hc0 (sub_pos.mpr hlt')
        have h3 := hsE.2
        linarith
    · rintro ⟨hs1, hs2⟩
      have hs : s ∈ Set.Icc (0:ℝ) T := ⟨le_trans hs₀.1 hs1, le_trans hs2 hs₁.2⟩
      have ha := hmono s₀ hs₀ s hs hs1
      have hb := hmono s hs s₁ hs₁I hs2
      have ha' : 0 ≤ c * (s - s₀) := mul_nonneg hc0.le (sub_nonneg.mpr hs1)
      have hb' : 0 ≤ c * (s₁ - s) := mul_nonneg hc0.le (sub_nonneg.mpr hs2)
      exact ⟨hs, by linarith, by linarith⟩
  have hI : ∫ s in Set.Icc (0:ℝ) T, (g ⁻¹' Set.Icc E (E + δ)).indicator ψ s
      = ∫ s in s₀..s₁, ψ s := by
    rw [MeasureTheory.setIntegral_indicator (measurableSet_Icc.preimage hgc.measurable), hset,
      MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hlt.le]
  have hdist : dist s₁ s₀ < η := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)]
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (by linarith) hδ1) hc0.le
  have hq := hQη (show s₁ ∈ ({s₀}ᶜ : Set ℝ) from hlt.ne') hdist
  have hgd : g s₁ - g s₀ = δ := by linarith
  rw [hgd] at hq
  rw [hI]
  exact hq

/-- Lower bound for the length of a slice that crosses the whole shell. -/
theorem p354_slice_lower (g g' : ℝ → ℝ) (T c C₁ : ℝ) (hT : 0 < T) (hgc : Continuous g)
    (hd : ∀ s ∈ Set.Icc (0:ℝ) T, HasDerivAt g (g' s) s)
    (hc : ∀ s ∈ Set.Icc (0:ℝ) T, c ≤ g' s) (hc0 : 0 < c)
    (hC : ∀ s ∈ Set.Icc (0:ℝ) T, g' s ≤ C₁) (E δ : ℝ) (hδ : 0 < δ)
    (h0 : g 0 ≤ E) (hTE : E + δ ≤ g T) :
    δ / C₁ ≤ ∫ s in Set.Icc (0:ℝ) T, (g ⁻¹' Set.Icc E (E + δ)).indicator (fun _ => (1:ℝ)) s := by
  have hmono := p354_slope_ineq g g' T c hd hc
  have hup := p354_slope_ineq_up g g' T C₁ hd hC
  have h0T : (0:ℝ) ∈ Set.Icc (0:ℝ) T := ⟨le_rfl, hT.le⟩
  have hC0 : 0 < C₁ := lt_of_lt_of_le hc0 (le_trans (hc 0 h0T) (hC 0 h0T))
  obtain ⟨s₀, hs₀, hgs₀⟩ := intermediate_value_Icc hT.le hgc.continuousOn
    (show E ∈ Set.Icc (g 0) (g T) from ⟨h0, by linarith⟩)
  obtain ⟨s₁, hs₁, hgs₁⟩ := intermediate_value_Icc (a := s₀) (b := T) hs₀.2 hgc.continuousOn
    (show E + δ ∈ Set.Icc (g s₀) (g T) from ⟨by linarith, hTE⟩)
  have hs₁I : s₁ ∈ Set.Icc (0:ℝ) T := ⟨le_trans hs₀.1 hs₁.1, hs₁.2⟩
  have hlen := hup s₀ hs₀ s₁ hs₁I hs₁.1
  have hlen' : δ / C₁ ≤ s₁ - s₀ := by
    rw [div_le_iff₀ hC0]
    linarith
  have hsub : Set.Icc s₀ s₁ ⊆ Set.Icc (0:ℝ) T ∩ g ⁻¹' Set.Icc E (E + δ) := by
    rintro s ⟨hs1, hs2⟩
    have hs : s ∈ Set.Icc (0:ℝ) T := ⟨le_trans hs₀.1 hs1, le_trans hs2 hs₁.2⟩
    have ha := hmono s₀ hs₀ s hs hs1
    have hb := hmono s hs s₁ hs₁I hs2
    have ha' : 0 ≤ c * (s - s₀) := mul_nonneg hc0.le (sub_nonneg.mpr hs1)
    have hb' : 0 ≤ c * (s₁ - s) := mul_nonneg hc0.le (sub_nonneg.mpr hs2)
    exact ⟨hs, by linarith, by linarith⟩
  rw [MeasureTheory.setIntegral_indicator (measurableSet_Icc.preimage hgc.measurable),
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  have hfin : MeasureTheory.volume (Set.Icc (0:ℝ) T ∩ g ⁻¹' Set.Icc E (E + δ)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_left)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
  have h1 := MeasureTheory.measureReal_mono (μ := MeasureTheory.volume) hsub hfin
  rw [Real.volume_real_Icc_of_le hs₁.1] at h1
  linarith
/-- Integrability on the product for the averaging identity. -/
theorem p354_avg_prod {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X)
    [μ.IsAddHaarMeasure] (F : X → ℝ) (hF : Measurable F) (M R : ℝ) (hM : ∀ x, |F x| ≤ M)
    (x₀ : X) (h0 : ∀ x, F x ≠ 0 → x ∈ Metric.closedBall x₀ R) (v : X) (T : ℝ) :
    MeasureTheory.Integrable (Function.uncurry fun (x : X) (s : ℝ) => F (x + s • v))
      (μ.prod (MeasureTheory.volume.restrict (Set.Icc (0:ℝ) T))) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM x₀)
  have hGm : Measurable (Function.uncurry fun (x : X) (s : ℝ) => F (x + s • v)) :=
    hF.comp ((continuous_fst.add (continuous_snd.smul continuous_const)).measurable)
  have hB : μ (Metric.closedBall x₀ (R + T * ‖v‖)) < ⊤ := MeasureTheory.measure_closedBall_lt_top
  have hdom : MeasureTheory.Integrable
      (fun z : X × ℝ => (Metric.closedBall x₀ (R + T * ‖v‖)).indicator (fun _ => M) z.1)
      (μ.prod (MeasureTheory.volume.restrict (Set.Icc (0:ℝ) T))) :=
    MeasureTheory.Integrable.comp_fst
      (f := (Metric.closedBall x₀ (R + T * ‖v‖)).indicator (fun _ => M))
      ((MeasureTheory.integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
        (MeasureTheory.integrableOn_const hB.ne)) _
  have hprod : μ.prod (MeasureTheory.volume.restrict (Set.Icc (0:ℝ) T))
      = (μ.prod MeasureTheory.volume).restrict (Set.univ ×ˢ Set.Icc (0:ℝ) T) := by
    rw [← MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.restrict_univ]
  have hae : ∀ᵐ z ∂(μ.prod (MeasureTheory.volume.restrict (Set.Icc (0:ℝ) T))),
      z ∈ ((Set.univ : Set X) ×ˢ Set.Icc (0:ℝ) T) := by
    rw [hprod]
    exact MeasureTheory.ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)
  refine hdom.mono' hGm.aestronglyMeasurable ?_
  filter_upwards [hae] with z hz
  change ‖F (z.1 + z.2 • v)‖ ≤ (Metric.closedBall x₀ (R + T * ‖v‖)).indicator (fun _ => M) z.1
  by_cases hzero : F (z.1 + z.2 • v) = 0
  · rw [hzero, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => hM0) _
  · have hmem := h0 _ hzero
    have hzB : z.1 ∈ Metric.closedBall x₀ (R + T * ‖v‖) := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hmem ⊢
      have e : z.1 - x₀ = (z.1 + z.2 • v - x₀) - z.2 • v := by abel
      rw [e]
      refine le_trans (norm_sub_le _ _) (add_le_add hmem ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz.2.1]
      exact mul_le_mul_of_nonneg_right hz.2.2 (norm_nonneg v)
    rw [Set.indicator_of_mem hzB, Real.norm_eq_abs]
    exact hM _

/-- Averaging identity: translation invariance and Fubini along the direction `v`. -/
theorem p354_avg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X) [μ.IsAddHaarMeasure]
    (F : X → ℝ) (hF : Measurable F) (M R : ℝ) (hM : ∀ x, |F x| ≤ M) (x₀ : X)
    (h0 : ∀ x, F x ≠ 0 → x ∈ Metric.closedBall x₀ R) (v : X) (T : ℝ) (hT : 0 < T) :
    ∫ x, F x ∂μ = ∫ x, (∫ s in Set.Icc (0:ℝ) T, F (x + s • v)) / T ∂μ := by
  have hint := p354_avg_prod μ F hF M R hM x₀ h0 v T
  have hswap := MeasureTheory.integral_integral_swap (μ := μ)
    (ν := MeasureTheory.volume.restrict (Set.Icc (0:ℝ) T)) (f := fun x s => F (x + s • v)) hint
  have hinner : ∀ s : ℝ, ∫ x, F (x + s • v) ∂μ = ∫ x, F x ∂μ := fun s =>
    MeasureTheory.integral_add_right_eq_self F (s • v)
  simp only [hinner] at hswap
  rw [MeasureTheory.integral_const, MeasureTheory.measureReal_restrict_apply_univ,
    Real.volume_real_Icc_of_le hT.le, sub_zero, smul_eq_mul] at hswap
  rw [MeasureTheory.integral_div, hswap, mul_div_cancel_left₀ _ hT.ne']

/-- The averaged function is integrable. -/
theorem p354_avg_integrable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X)
    [μ.IsAddHaarMeasure] (F : X → ℝ) (hF : Measurable F) (M R : ℝ) (hM : ∀ x, |F x| ≤ M)
    (x₀ : X) (h0 : ∀ x, F x ≠ 0 → x ∈ Metric.closedBall x₀ R) (v : X) (T : ℝ) :
    MeasureTheory.Integrable (fun x => (∫ s in Set.Icc (0:ℝ) T, F (x + s • v)) / T) μ :=
  (MeasureTheory.Integrable.integral_prod_left
    (p354_avg_prod μ F hF M R hM x₀ h0 v T)).div_const T

/-- Measurability of the slice integrals in the base point. -/
theorem p354_meas_avg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (G : X → ℝ) (hG : Measurable G)
    (v : X) (T : ℝ) : Measurable (fun x : X => ∫ s in Set.Icc (0:ℝ) T, G (x + s • v)) := by
  have h1 : Measurable (Function.uncurry fun (x : X) (s : ℝ) => G (x + s • v)) :=
    hG.comp ((continuous_fst.add (continuous_snd.smul continuous_const)).measurable)
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right
    (ν := MeasureTheory.volume.restrict (Set.Icc (0:ℝ) T)) h1.stronglyMeasurable).measurable

/-- A direction along which the derivative is positive and two-sided bounded near `x₀`. -/
theorem p354_dir {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (H : X → ℝ)
    (hH : ContDiff ℝ 1 H) (x₀ : X) (hx₀ : fderiv ℝ H x₀ ≠ 0) :
    ∃ (v : X) (c ρ : ℝ), 0 < c ∧ 0 < ρ ∧ v ≠ 0 ∧
      ∀ y ∈ Metric.ball x₀ ρ, c ≤ fderiv ℝ H y v ∧ fderiv ℝ H y v ≤ 3 * c := by
  have hw : ∃ w : X, fderiv ℝ H x₀ w ≠ 0 := by
    by_contra h
    rw [not_exists] at h
    exact hx₀ (ContinuousLinearMap.ext fun w => not_not.mp (h w))
  obtain ⟨w, hw⟩ := hw
  have hv : ∃ v : X, 0 < fderiv ℝ H x₀ v := by
    rcases lt_or_gt_of_ne hw with h | h
    · exact ⟨-w, by rw [_root_.map_neg]; linarith⟩
    · exact ⟨w, h⟩
  obtain ⟨v, hv⟩ := hv
  have hcont : Continuous fun y => fderiv ℝ H y v :=
    (hH.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hca := Metric.continuousAt_iff.mp (hcont.continuousAt (x := x₀)) (fderiv ℝ H x₀ v / 2)
    (by linarith)
  obtain ⟨ρ, hρ, hball⟩ := hca
  refine ⟨v, fderiv ℝ H x₀ v / 2, ρ, by linarith, hρ, ?_, ?_⟩
  · rintro rfl
    rw [_root_.map_zero] at hv
    exact lt_irrefl _ hv
  · intro y hy
    have h1 := hball (Metric.mem_ball.mp hy)
    rw [Real.dist_eq, abs_lt] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- Derivative along a line. -/
theorem p354_line_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (H : X → ℝ)
    (hH : Differentiable ℝ H) (x v : X) (s : ℝ) :
    HasDerivAt (fun s : ℝ => H (x + s • v)) (fderiv ℝ H (x + s • v) v) s := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • v) v s := by
    have h := ((hasDerivAt_id s).smul_const v).const_add x
    rw [one_smul] at h
    exact h
  exact (hH (x + s • v)).hasFDerivAt.comp_hasDerivAt s h1

/-- Points of a short segment starting in the middle ball stay in the big ball. -/
theorem p354_seg_in {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x₀ v x : X)
    (ρ T s : ℝ) (hTv : T * ‖v‖ ≤ ρ / 3) (hs : s ∈ Set.Icc (0:ℝ) T)
    (hx : x ∈ Metric.ball x₀ (2 * ρ / 3)) : x + s • v ∈ Metric.ball x₀ ρ := by
  rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
  have e : x + s • v - x₀ = (x - x₀) + s • v := by abel
  have h1 : ‖s • v‖ ≤ T * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)
  rw [e]
  have h2 := norm_add_le (x - x₀) (s • v)
  linarith

/-- Segments starting outside the middle ball miss the small ball. -/
theorem p354_seg_out {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x₀ v x : X)
    (ρ T s : ℝ) (hTv : T * ‖v‖ ≤ ρ / 3) (hs : s ∈ Set.Icc (0:ℝ) T)
    (hx : x ∉ Metric.ball x₀ (2 * ρ / 3)) : x + s • v ∉ Metric.ball x₀ (ρ / 3) := by
  intro hmem
  apply hx
  rw [Metric.mem_ball, dist_eq_norm] at hmem ⊢
  have e : x - x₀ = (x + s • v - x₀) - s • v := by abel
  have h1 : ‖s • v‖ ≤ T * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)
  rw [e]
  have h2 := norm_sub_le (x + s • v - x₀) (s • v)
  linarith

/-- Pointwise convergence and uniform bound of the normalised slice integrals. -/
theorem p354_local_pt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (H : X → ℝ)
    (hH : ContDiff ℝ 1 H) (E : ℝ) (x₀ v : X) (c ρ T : ℝ) (hc : 0 < c) (hT : 0 < T)
    (hTv : T * ‖v‖ ≤ ρ / 3) (hD : ∀ y ∈ Metric.ball x₀ ρ, c ≤ fderiv ℝ H y v)
    (φ : X → ℝ) (hφ : Continuous φ) (M : ℝ) (hM : ∀ x, |φ x| ≤ M)
    (hsupp : ∀ x, φ x ≠ 0 → x ∈ Metric.ball x₀ (ρ / 3)) (x : X) :
    (∃ ℓ : ℝ, Filter.Tendsto (fun δ : ℝ =>
        (∫ s in Set.Icc (0:ℝ) T, (H ⁻¹' Set.Icc E (E + δ)).indicator φ (x + s • v)) / T / δ)
        (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds ℓ)) ∧
    ∀ δ : ℝ, 0 < δ →
      |(∫ s in Set.Icc (0:ℝ) T, (H ⁻¹' Set.Icc E (E + δ)).indicator φ (x + s • v)) / T / δ|
        ≤ (Metric.ball x₀ ρ).indicator (fun _ => 2 * M / (c * T)) x := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM x₀)
  have hbd0 : 0 ≤ 2 * M / (c * T) := by positivity
  by_cases hx : x ∈ Metric.ball x₀ (2 * ρ / 3)
  · have hline : Continuous fun s : ℝ => x + s • v :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hgc : Continuous fun s : ℝ => H (x + s • v) := hH.continuous.comp hline
    have hψc : Continuous fun s : ℝ => φ (x + s • v) := hφ.comp hline
    have hd : ∀ s ∈ Set.Icc (0:ℝ) T, HasDerivAt (fun s : ℝ => H (x + s • v))
        (fderiv ℝ H (x + s • v) v) s := fun s _ =>
      p354_line_deriv H (hH.differentiable one_ne_zero) x v s
    have hcc : ∀ s ∈ Set.Icc (0:ℝ) T, c ≤ fderiv ℝ H (x + s • v) v := fun s hs =>
      hD _ (p354_seg_in x₀ v x ρ T s hTv hs hx)
    have e : ∀ δ : ℝ,
        (∫ s in Set.Icc (0:ℝ) T, (H ⁻¹' Set.Icc E (E + δ)).indicator φ (x + s • v))
        = ∫ s in Set.Icc (0:ℝ) T, ((fun s : ℝ => H (x + s • v)) ⁻¹' Set.Icc E (E + δ)).indicator
            (fun s : ℝ => φ (x + s • v)) s := fun δ => rfl
    constructor
    · obtain ⟨ℓ, hℓ⟩ := p354_slice_limit (fun s : ℝ => H (x + s • v))
        (fun s : ℝ => fderiv ℝ H (x + s • v) v) T c hT hgc hd hcc hc
        (fun s : ℝ => φ (x + s • v)) hψc E
      refine ⟨ℓ / T, (hℓ.div_const T).congr fun δ => ?_⟩
      rw [e δ, div_right_comm]
    · intro δ hδ
      have hb := p354_slice_bound (fun s : ℝ => H (x + s • v))
        (fun s : ℝ => fderiv ℝ H (x + s • v) v) T c hgc hd hcc hc
        (fun s : ℝ => φ (x + s • v)) M (fun s => hM _) E δ hδ
      have hxρ : x ∈ Metric.ball x₀ ρ := by
        have h0 := p354_seg_in x₀ v x ρ T 0 hTv ⟨le_rfl, hT.le⟩ hx
        rw [zero_smul, add_zero] at h0
        exact h0
      rw [Set.indicator_of_mem hxρ, e δ, abs_div, abs_div, abs_of_pos hT, abs_of_pos hδ,
        div_div, div_le_iff₀ (mul_pos hT hδ)]
      refine le_trans hb (le_of_eq ?_)
      field_simp
  · have hz : ∀ δ : ℝ,
        (∫ s in Set.Icc (0:ℝ) T, (H ⁻¹' Set.Icc E (E + δ)).indicator φ (x + s • v)) = 0 := by
      intro δ
      apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
      intro s hs
      have hnot := p354_seg_out x₀ v x ρ T s hTv hs hx
      have hφ0 : φ (x + s • v) = 0 := by
        by_contra hne
        exact hnot (hsupp _ hne)
      by_cases hmem : x + s • v ∈ H ⁻¹' Set.Icc E (E + δ)
      · rw [Set.indicator_of_mem hmem, hφ0]
      · rw [Set.indicator_of_notMem hmem]
    constructor
    · refine ⟨0, tendsto_const_nhds.congr fun δ => ?_⟩
      rw [hz δ, zero_div, zero_div]
    · intro δ _
      rw [hz δ, zero_div, zero_div, abs_zero]
      exact Set.indicator_nonneg (fun _ _ => hbd0) _

/-- Module M2: local existence of the shell limit near a point with nonzero derivative. -/
theorem p354_local {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X) [μ.IsAddHaarMeasure]
    (H : X → ℝ) (hH : ContDiff ℝ 1 H) (E : ℝ) (x₀ : X) (hx₀ : fderiv ℝ H x₀ ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ φ : X → ℝ, Continuous φ → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
      (∀ x, φ x ≠ 0 → x ∈ Metric.ball x₀ r) →
      ∃ ℓ : ℝ, Filter.Tendsto (fun δ : ℝ => (∫ x in H ⁻¹' Set.Icc E (E + δ), φ x ∂μ) / δ)
        (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds ℓ) := by
  obtain ⟨v, c, ρ, hc, hρ, hv, hD⟩ := p354_dir H hH x₀ hx₀
  refine ⟨ρ / 3, by positivity, ?_⟩
  rintro φ hφ ⟨M, hM⟩ hsupp
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM x₀)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hT : 0 < ρ / 3 / ‖v‖ := by positivity
  have hTv : ρ / 3 / ‖v‖ * ‖v‖ ≤ ρ / 3 := le_of_eq (div_mul_cancel₀ _ hvn.ne')
  have hpt := p354_local_pt H hH E x₀ v c ρ (ρ / 3 / ‖v‖) hc hT hTv (fun y hy => (hD y hy).1)
    φ hφ M hM hsupp
  choose ℓ hℓ using fun x => (hpt x).1
  have hSm : ∀ δ : ℝ, MeasurableSet (H ⁻¹' Set.Icc E (E + δ)) := fun δ =>
    measurableSet_Icc.preimage hH.continuous.measurable
  have hFm : ∀ δ : ℝ, Measurable ((H ⁻¹' Set.Icc E (E + δ)).indicator φ) := fun δ =>
    hφ.measurable.indicator (hSm δ)
  have hAV : ∀ δ : ℝ, (∫ x in H ⁻¹' Set.Icc E (E + δ), φ x ∂μ) / δ
      = ∫ x, (∫ s in Set.Icc (0:ℝ) (ρ / 3 / ‖v‖),
          (H ⁻¹' Set.Icc E (E + δ)).indicator φ (x + s • v)) / (ρ / 3 / ‖v‖) / δ ∂μ := by
    intro δ
    have h1 := p354_avg μ ((H ⁻¹' Set.Icc E (E + δ)).indicator φ) (hFm δ) M (ρ / 3)
      (fun x => by
        by_cases hx : x ∈ H ⁻¹' Set.Icc E (E + δ)
        · rw [Set.indicator_of_mem hx]; exact hM x
        · rw [Set.indicator_of_notMem hx, abs_zero]; exact hM0) x₀
      (fun x hx => Metric.ball_subset_closedBall
        (hsupp x (fun h0 => hx (by
          by_cases hx' : x ∈ H ⁻¹' Set.Icc E (E + δ)
          · rw [Set.indicator_of_mem hx', h0]
          · rw [Set.indicator_of_notMem hx'])))) v (ρ / 3 / ‖v‖) hT
    rw [MeasureTheory.integral_indicator (hSm δ)] at h1
    rw [MeasureTheory.integral_div, ← h1]
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (l := nhdsWithin (0:ℝ) (Set.Ioi 0))
    (F := fun (δ : ℝ) (x : X) => (∫ s in Set.Icc (0:ℝ) (ρ / 3 / ‖v‖),
          (H ⁻¹' Set.Icc E (E + δ)).indicator φ (x + s • v)) / (ρ / 3 / ‖v‖) / δ)
    (f := ℓ) ((Metric.ball x₀ ρ).indicator (fun _ => 2 * M / (c * (ρ / 3 / ‖v‖))))
    (Filter.Eventually.of_forall fun δ =>
      (((p354_meas_avg _ (hFm δ) v _).div_const _).div_const _).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact (hpt x).2 δ hδ)
    ((MeasureTheory.integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (MeasureTheory.integrableOn_const (MeasureTheory.measure_ball_lt_top).ne))
    (Filter.Eventually.of_forall hℓ)
  exact ⟨∫ x, ℓ x ∂μ, hDCT.congr fun δ => (hAV δ).symm⟩
/-- Away from the level set the shell integrals vanish for small widths. -/
theorem p354_away {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (H : X → ℝ) (hHc : Continuous H) (E : ℝ) (x₀ : X)
    (hx₀ : H x₀ ≠ E) :
    ∃ r : ℝ, 0 < r ∧ ∀ φ : X → ℝ, Continuous φ → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
      (∀ x, φ x ≠ 0 → x ∈ Metric.ball x₀ r) →
      ∃ ℓ : ℝ, Filter.Tendsto (fun δ : ℝ => (∫ x in H ⁻¹' Set.Icc E (E + δ), φ x ∂μ) / δ)
        (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds ℓ) := by
  have hpos : 0 < |H x₀ - E| / 2 := by
    have := abs_pos.mpr (sub_ne_zero.mpr hx₀)
    linarith
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp (hHc.continuousAt (x := x₀))
    (|H x₀ - E| / 2) hpos
  refine ⟨r, hr, ?_⟩
  intro φ _ _ hsupp
  refine ⟨0, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
  have hz : ∀ x ∈ H ⁻¹' Set.Icc E (E + δ), φ x = 0 := by
    intro x hx
    by_contra hne
    have h1 := hball (Metric.mem_ball.mp (hsupp x hne))
    rw [Real.dist_eq] at h1
    have h2 : |H x - E| ≤ δ := by
      rw [abs_le]
      exact ⟨by have := hx.1; have := hδ.1; linarith, by have := hx.2; linarith⟩
    have h3 : |H x₀ - E| ≤ |H x - H x₀| + |H x - E| := by
      have e : H x₀ - E = -(H x - H x₀) + (H x - E) := by ring
      rw [e]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_neg]
    have h4 := hδ.2
    linarith
  rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hz, zero_div]

/-- Local existence of the shell limit at every point. -/
theorem p354_local_all {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X)
    [μ.IsAddHaarMeasure] (H : X → ℝ) (hH : ContDiff ℝ 1 H) (E : ℝ)
    (hreg : ∀ x, H x = E → fderiv ℝ H x ≠ 0) (x₀ : X) :
    ∃ r : ℝ, 0 < r ∧ ∀ φ : X → ℝ, Continuous φ → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
      (∀ x, φ x ≠ 0 → x ∈ Metric.ball x₀ r) →
      ∃ ℓ : ℝ, Filter.Tendsto (fun δ : ℝ => (∫ x in H ⁻¹' Set.Icc E (E + δ), φ x ∂μ) / δ)
        (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds ℓ) := by
  by_cases h : H x₀ = E
  · exact p354_local μ H hH E x₀ (hreg x₀ h)
  · exact p354_away μ H hH.continuous E x₀ h

/-- Module M3: the shell limit exists for every bounded continuous function. -/
theorem p354_global {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X)
    [μ.IsAddHaarMeasure] (H : X → ℝ) (hH : ContDiff ℝ 1 H) (E : ℝ)
    (hreg : ∀ x, H x = E → fderiv ℝ H x ≠ 0) (a : ℝ) (ha : 0 < a)
    (hK : IsCompact (H ⁻¹' Set.Icc (E - a) (E + a))) (f : X → ℝ) (hf : Continuous f)
    (hb : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    ∃ ℓ : ℝ, Filter.Tendsto (fun δ : ℝ => (∫ x in H ⁻¹' Set.Icc E (E + δ), f x ∂μ) / δ)
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds ℓ) := by
  choose r hr hP using p354_local_all μ H hH E hreg
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : X => Metric.ball x (r x))
    (fun x => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr x)⟩)
  have hcov : H ⁻¹' Set.Icc (E - a) (E + a) ⊆ ⋃ k : Fin t.card,
      Metric.ball ((t.equivFin.symm k : X)) (r (t.equivFin.symm k)) := by
    intro y hy
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht hy)
    obtain ⟨hxt, hyx⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨t.equivFin ⟨x, hxt⟩, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact hyx
  obtain ⟨ρ, hρsub, hρsum, hρ01, -⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun k => Metric.isOpen_ball) hK hcov
  obtain ⟨M, hM⟩ := hb
  have hbd : ∀ (k : Fin t.card) (x : X), |ρ k x * f x| ≤ M := by
    intro k x
    have h01 := hρ01 k x
    rw [abs_mul, abs_of_nonneg h01.1]
    calc ρ k x * |f x| ≤ 1 * M := mul_le_mul h01.2 (hM x) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have hpiece : ∀ k : Fin t.card, ∃ ℓ : ℝ, Filter.Tendsto
      (fun δ : ℝ => (∫ x in H ⁻¹' Set.Icc E (E + δ), ρ k x * f x ∂μ) / δ)
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds ℓ) := by
    intro k
    refine hP (t.equivFin.symm k : X) (fun x => ρ k x * f x) ((ρ k).continuous.mul hf)
      ⟨M, hbd k⟩ (fun x hx => ?_)
    apply hρsub k
    apply subset_tsupport
    intro h0
    apply hx
    rw [h0, zero_mul]
  choose ℓ hℓ using hpiece
  refine ⟨∑ k, ℓ k, ?_⟩
  have hsum := tendsto_finsetSum Finset.univ (fun k _ => hℓ k)
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ha] with δ hδ
  have hSm : MeasurableSet (H ⁻¹' Set.Icc E (E + δ)) :=
    measurableSet_Icc.preimage hH.continuous.measurable
  have hSK : H ⁻¹' Set.Icc E (E + δ) ⊆ H ⁻¹' Set.Icc (E - a) (E + a) := by
    intro x hx
    exact ⟨by have := hx.1; linarith, by have := hx.2; have := hδ.2; linarith⟩
  have hSfin : μ (H ⁻¹' Set.Icc E (E + δ)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono hSK) hK.measure_lt_top)
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin t.card)),
      MeasureTheory.Integrable (fun x => ρ k x * f x) (μ.restrict (H ⁻¹' Set.Icc E (E + δ))) :=
    fun k _ => MeasureTheory.Measure.integrableOn_of_bounded hSfin
      ((ρ k).continuous.mul hf).aestronglyMeasurable (M := M)
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hbd k x)
  rw [← Finset.sum_div, ← MeasureTheory.integral_finsetSum _ hint]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun hSm ?_
  intro x hx
  have h1 := hρsum (hSK hx)
  have h2 : ∑ k, ρ k x = 1 := by
    simpa only [ContinuousMap.coe_sum, Finset.sum_apply, Pi.one_apply] using h1
  change ∑ k, ρ k x * f x = f x
  rw [← Finset.sum_mul, h2, one_mul]
/-- The shell functional: the limit of the normalised shell integrals (if it exists). -/
noncomputable def p354_L {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (H : X → ℝ) (E : ℝ) (f : X → ℝ) : ℝ :=
  limUnder (nhdsWithin (0:ℝ) (Set.Ioi 0))
    (fun δ : ℝ => (∫ x in H ⁻¹' Set.Icc E (E + δ), f x ∂μ) / δ)

theorem p354_L_tendsto {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (H : X → ℝ) (E : ℝ) (f : X → ℝ)
    (h : ∃ ℓ : ℝ, Filter.Tendsto (fun δ : ℝ => (∫ x in H ⁻¹' Set.Icc E (E + δ), f x ∂μ) / δ)
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds ℓ)) :
    Filter.Tendsto (fun δ : ℝ => (∫ x in H ⁻¹' Set.Icc E (E + δ), f x ∂μ) / δ)
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (p354_L μ H E f)) := by
  obtain ⟨ℓ, hℓ⟩ := h
  have e : p354_L μ H E f = ℓ := hℓ.limUnder_eq
  rw [e]
  exact hℓ

theorem p354_L_eq {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (H : X → ℝ) (E : ℝ) (f : X → ℝ) (ℓ : ℝ)
    (hℓ : Filter.Tendsto (fun δ : ℝ => (∫ x in H ⁻¹' Set.Icc E (E + δ), f x ∂μ) / δ)
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds ℓ)) : p354_L μ H E f = ℓ :=
  hℓ.limUnder_eq

/-- A function whose closed support misses the level set has vanishing shell integrals
for small widths. -/
theorem p354_shell_zero {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (H : X → ℝ) (hHc : Continuous H) (E a : ℝ) (ha : 0 < a)
    (hK : IsCompact (H ⁻¹' Set.Icc (E - a) (E + a))) (g : X → ℝ)
    (hg : ∀ x ∈ tsupport g, H x ≠ E) :
    ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0),
      (∫ x in H ⁻¹' Set.Icc E (E + δ), g x ∂μ) / δ = 0 := by
  have hC : IsCompact (H ⁻¹' Set.Icc (E - a) (E + a) ∩ tsupport g) :=
    hK.inter_right (isClosed_tsupport g)
  have hcl : IsClosed (H '' (H ⁻¹' Set.Icc (E - a) (E + a) ∩ tsupport g)) :=
    (hC.image hHc).isClosed
  have hE : E ∈ (H '' (H ⁻¹' Set.Icc (E - a) (E + a) ∩ tsupport g))ᶜ := by
    rintro ⟨x, hx, hxE⟩
    exact hg x hx.2 hxE
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl E hE
  have hmem : Set.Ioo (0:ℝ) (min ε a) ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (lt_min hε ha)
  filter_upwards [hmem] with δ hδ
  have hδε : δ < ε := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have hδa : δ < a := lt_of_lt_of_le hδ.2 (min_le_right _ _)
  have hz : ∀ x ∈ H ⁻¹' Set.Icc E (E + δ), g x = 0 := by
    intro x hx
    by_contra hne
    have hx1 : x ∈ tsupport g := subset_tsupport g hne
    have hx2 : x ∈ H ⁻¹' Set.Icc (E - a) (E + a) :=
      ⟨by have := hx.1; linarith, by have := hx.2; linarith⟩
    have hin : H x ∈ Metric.ball E ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by have := hx.1; linarith, by have := hx.2; linarith⟩
    exact hball hin ⟨x, ⟨hx2, hx1⟩, rfl⟩
  rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hz, zero_div]

/-- The shell functional as a positive linear functional on compactly supported functions. -/
theorem p354_exists_Lam {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasureOnCompacts μ] (H : X → ℝ) (E : ℝ)
    (hlim : ∀ g : CompactlySupportedContinuousMap X ℝ, ∃ ℓ : ℝ,
      Filter.Tendsto (fun δ : ℝ => (∫ x in H ⁻¹' Set.Icc E (E + δ), g x ∂μ) / δ)
        (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds ℓ)) :
    ∃ Λ : PositiveLinearMap ℝ (CompactlySupportedContinuousMap X ℝ) ℝ,
      ∀ g : CompactlySupportedContinuousMap X ℝ, Λ g = p354_L μ H E g := by
  have hint : ∀ (g : CompactlySupportedContinuousMap X ℝ) (s : Set X),
      MeasureTheory.IntegrableOn (fun x => g x) s μ := fun g s =>
    (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport).integrableOn
  have hadd : ∀ g₁ g₂ : CompactlySupportedContinuousMap X ℝ,
      p354_L μ H E (g₁ + g₂) = p354_L μ H E g₁ + p354_L μ H E g₂ := by
    intro g₁ g₂
    apply p354_L_eq
    have h := (p354_L_tendsto μ H E g₁ (hlim g₁)).add (p354_L_tendsto μ H E g₂ (hlim g₂))
    refine h.congr fun δ => ?_
    change (∫ x in H ⁻¹' Set.Icc E (E + δ), g₁ x ∂μ) / δ
      + (∫ x in H ⁻¹' Set.Icc E (E + δ), g₂ x ∂μ) / δ
      = (∫ x in H ⁻¹' Set.Icc E (E + δ), (g₁ x + g₂ x) ∂μ) / δ
    rw [MeasureTheory.integral_add (hint g₁ _) (hint g₂ _), add_div]
  have hsmul : ∀ (c : ℝ) (g : CompactlySupportedContinuousMap X ℝ),
      p354_L μ H E (c • g) = c * p354_L μ H E g := by
    intro c g
    apply p354_L_eq
    have h := (p354_L_tendsto μ H E g (hlim g)).const_mul c
    refine h.congr fun δ => ?_
    change c * ((∫ x in H ⁻¹' Set.Icc E (E + δ), g x ∂μ) / δ)
      = (∫ x in H ⁻¹' Set.Icc E (E + δ), c * g x ∂μ) / δ
    rw [MeasureTheory.integral_const_mul, mul_div_assoc]
  have hpos : ∀ g : CompactlySupportedContinuousMap X ℝ, 0 ≤ g → 0 ≤ p354_L μ H E g := by
    intro g hg
    refine ge_of_tendsto (p354_L_tendsto μ H E g (hlim g)) ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact div_nonneg (MeasureTheory.integral_nonneg fun x => hg x) (le_of_lt hδ)
  refine ⟨PositiveLinearMap.mk₀
    { toFun := fun g => p354_L μ H E g
      map_add' := hadd
      map_smul' := fun c g => by simpa using hsmul c g } hpos, fun g => rfl⟩

/-- Module M4: from the existence of all shell limits to a representing finite measure
carried by the level set (Riesz-Markov-Kakutani). -/
theorem p354_measure {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasureOnCompacts μ] (H : X → ℝ) (hHc : Continuous H) (E a : ℝ)
    (ha : 0 < a) (hK : IsCompact (H ⁻¹' Set.Icc (E - a) (E + a)))
    (hlim : ∀ f : X → ℝ, Continuous f → (∃ M : ℝ, ∀ x, |f x| ≤ M) → ∃ ℓ : ℝ,
      Filter.Tendsto (fun δ : ℝ => (∫ x in H ⁻¹' Set.Icc E (E + δ), f x ∂μ) / δ)
        (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds ℓ)) :
    ∃ μ₀ : MeasureTheory.Measure X, MeasureTheory.IsFiniteMeasure μ₀ ∧ μ₀ (H ⁻¹' {E})ᶜ = 0 ∧
      ∀ f : X → ℝ, Continuous f → (∃ M : ℝ, ∀ x, |f x| ≤ M) →
        Filter.Tendsto (fun δ : ℝ => (∫ x in H ⁻¹' Set.Icc E (E + δ), f x ∂μ) / δ)
          (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (∫ x, f x ∂μ₀)) := by
  have hlimc : ∀ g : CompactlySupportedContinuousMap X ℝ, ∃ ℓ : ℝ,
      Filter.Tendsto (fun δ : ℝ => (∫ x in H ⁻¹' Set.Icc E (E + δ), g x ∂μ) / δ)
        (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds ℓ) := by
    intro g
    obtain ⟨C, hC⟩ := g.continuous.bounded_above_of_compact_support g.hasCompactSupport
    exact hlim g g.continuous ⟨C, fun x => by rw [← Real.norm_eq_abs]; exact hC x⟩
  obtain ⟨Λ, hΛ⟩ := p354_exists_Lam μ H E hlimc
  have hSK : H ⁻¹' {E} ⊆ H ⁻¹' Set.Icc (E - a) (E + a) := by
    intro x hx
    have hx' : H x = E := hx
    exact ⟨by rw [hx']; linarith, by rw [hx']; linarith⟩
  have hScl : IsClosed (H ⁻¹' {E}) := isClosed_singleton.preimage hHc
  have hSc : IsCompact (H ⁻¹' {E}) := hK.of_isClosed_subset hScl hSK
  have hnull : RealRMK.rieszMeasure Λ (H ⁻¹' {E})ᶜ = 0 := by
    rw [hScl.isOpen_compl.measure_eq_iSup_isCompact (RealRMK.rieszMeasure Λ)]
    refine le_antisymm (iSup_le fun K' => iSup_le fun hK'sub => iSup_le fun hK'c => ?_)
      bot_le
    obtain ⟨f, hf1, hfc, hfsub, hf01⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK'c hScl.isOpen_compl hK'sub
    have h1 := RealRMK.rieszMeasure_le_of_eq_one Λ
      (f := (⟨f, hfc⟩ : CompactlySupportedContinuousMap X ℝ)) (fun x => (hf01 x).1) hK'c
      (fun x hx => hf1 hx)
    have h2 : Λ (⟨f, hfc⟩ : CompactlySupportedContinuousMap X ℝ) = 0 := by
      rw [hΛ]
      apply p354_L_eq
      refine tendsto_const_nhds.congr' ?_
      have hz := p354_shell_zero μ H hHc E a ha hK (fun x => f x) (fun x hx => hfsub hx)
      filter_upwards [hz] with δ hδ
      exact hδ.symm
    rw [h2, ENNReal.ofReal_zero] at h1
    exact h1
  have hfin : MeasureTheory.IsFiniteMeasure (RealRMK.rieszMeasure Λ) := by
    refine ⟨?_⟩
    have h1 : (Set.univ : Set X) = H ⁻¹' {E} ∪ (H ⁻¹' {E})ᶜ := (Set.union_compl_self _).symm
    rw [h1]
    refine lt_of_le_of_lt (MeasureTheory.measure_union_le _ _) ?_
    rw [hnull, add_zero]
    exact hSc.measure_lt_top
  refine ⟨RealRMK.rieszMeasure Λ, hfin, hnull, ?_⟩
  intro f hf hb
  obtain ⟨χ, hχ1, hχc, -, hχ01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (Set.subset_univ _)
  have hcs : HasCompactSupport (fun x => f x * χ x) :=
    (HasCompactSupport.mul_left hχc : HasCompactSupport (f * ⇑χ))
  have hlimg := p354_L_tendsto μ H E _
    (hlimc (⟨⟨fun x => f x * χ x, hf.mul χ.continuous⟩, hcs⟩ :
      CompactlySupportedContinuousMap X ℝ))
  have h2 : p354_L μ H E (fun x => f x * χ x) = ∫ x, f x ∂(RealRMK.rieszMeasure Λ) := by
    have h3 := hΛ (⟨⟨fun x => f x * χ x, hf.mul χ.continuous⟩, hcs⟩ :
      CompactlySupportedContinuousMap X ℝ)
    have h4 := RealRMK.integral_rieszMeasure Λ (⟨⟨fun x => f x * χ x, hf.mul χ.continuous⟩, hcs⟩ :
      CompactlySupportedContinuousMap X ℝ)
    change p354_L μ H E (fun x => f x * χ x) = _
    have h5 : (∫ x, f x * χ x ∂(RealRMK.rieszMeasure Λ)) = p354_L μ H E (fun x => f x * χ x) :=
      h4.trans h3
    rw [← h5]
    apply MeasureTheory.integral_congr_ae
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null ?_ hnull
    intro x hx hxS
    apply hx
    have hx1 : χ x = 1 := hχ1 (hSK hxS)
    rw [hx1, mul_one]
  rw [← h2]
  refine hlimg.congr' ?_
  have hmem : Set.Ioo (0:ℝ) a ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT ha
  filter_upwards [hmem] with δ hδ
  congr 1
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_Icc.preimage hHc.measurable) ?_
  intro x hx
  have hxK : x ∈ H ⁻¹' Set.Icc (E - a) (E + a) :=
    ⟨by have := hx.1; linarith, by have := hx.2; have := hδ.2; linarith⟩
  have hx1 : χ x = 1 := hχ1 hxK
  change f x * χ x = f x
  rw [hx1, mul_one]
/-- Geometry for the positivity of the total mass: a ball of base points whose segments
cross the whole shell with two-sided derivative bounds. -/
theorem p354_pos_geom {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (H : X → ℝ)
    (hH : ContDiff ℝ 1 H) (E : ℝ) (x₀ : X) (hx₀E : H x₀ = E) (hx₀ : fderiv ℝ H x₀ ≠ 0) :
    ∃ (v : X) (c T η : ℝ) (x₁ : X) (ρ' : ℝ), 0 < c ∧ 0 < T ∧ 0 < η ∧ 0 < ρ' ∧
      ∀ x ∈ Metric.ball x₁ ρ', H x ≤ E ∧ E + η ≤ H (x + T • v) ∧
        ∀ s ∈ Set.Icc (0:ℝ) T, c ≤ fderiv ℝ H (x + s • v) v ∧
          fderiv ℝ H (x + s • v) v ≤ 3 * c := by
  obtain ⟨v, c, ρ, hc, hρ, hv, hD⟩ := p354_dir H hH x₀ hx₀
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨T, hT, hTv⟩ : ∃ T : ℝ, 0 < T ∧ T * ‖v‖ ≤ ρ / 3 :=
    ⟨ρ / 3 / ‖v‖, by positivity, le_of_eq (div_mul_cancel₀ _ hvn.ne')⟩
  have hx₁ : x₀ - (T / 2) • v ∈ Metric.ball x₀ (2 * ρ / 3) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have e : x₀ - (T / 2) • v - x₀ = -((T / 2) • v) := by abel
    rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have := norm_nonneg v
    linarith
  have hd₁ : ∀ s ∈ Set.Icc (0:ℝ) T, HasDerivAt (fun s : ℝ => H (x₀ - (T / 2) • v + s • v))
      (fderiv ℝ H (x₀ - (T / 2) • v + s • v) v) s := fun s _ =>
    p354_line_deriv H (hH.differentiable one_ne_zero) _ v s
  have hc₁ : ∀ s ∈ Set.Icc (0:ℝ) T, c ≤ fderiv ℝ H (x₀ - (T / 2) • v + s • v) v := fun s hs =>
    (hD _ (p354_seg_in x₀ v _ ρ T s hTv hs hx₁)).1
  have hmono := p354_slope_ineq _ _ T c hd₁ hc₁
  have hmid : x₀ - (T / 2) • v + (T / 2) • v = x₀ := sub_add_cancel _ _
  have h1 : c * (T / 2 - 0) ≤ H (x₀ - (T / 2) • v + (T / 2) • v)
      - H (x₀ - (T / 2) • v + (0:ℝ) • v) :=
    hmono 0 ⟨le_rfl, hT.le⟩ (T / 2) ⟨by positivity, by linarith⟩ (by positivity)
  have h2 : c * (T - T / 2) ≤ H (x₀ - (T / 2) • v + T • v)
      - H (x₀ - (T / 2) • v + (T / 2) • v) :=
    hmono (T / 2) ⟨by positivity, by linarith⟩ T ⟨hT.le, le_rfl⟩ (by linarith)
  rw [hmid, zero_smul, add_zero, hx₀E] at h1
  rw [hmid, hx₀E] at h2
  have hcT : 0 < c * T := mul_pos hc hT
  have hopen : IsOpen ({x : X | H x < E} ∩ {x : X | E + c * T / 4 < H (x + T • v)}
      ∩ Metric.ball x₀ (2 * ρ / 3)) :=
    ((isOpen_lt hH.continuous continuous_const).inter
      (isOpen_lt continuous_const
        (hH.continuous.comp (continuous_id.add continuous_const)))).inter Metric.isOpen_ball
  have hmem : x₀ - (T / 2) • v ∈ {x : X | H x < E} ∩ {x : X | E + c * T / 4 < H (x + T • v)}
      ∩ Metric.ball x₀ (2 * ρ / 3) := by
    refine ⟨⟨?_, ?_⟩, hx₁⟩
    · change H (x₀ - (T / 2) • v) < E
      linarith
    · change E + c * T / 4 < H (x₀ - (T / 2) • v + T • v)
      linarith
  obtain ⟨ρ', hρ', hsub⟩ := Metric.isOpen_iff.mp hopen _ hmem
  refine ⟨v, c, T, c * T / 4, x₀ - (T / 2) • v, ρ', hc, hT, by positivity, hρ', fun x hx => ?_⟩
  obtain ⟨⟨hxa, hxb⟩, hxc⟩ := hsub hx
  exact ⟨le_of_lt hxa, le_of_lt hxb, fun s hs => hD _ (p354_seg_in x₀ v x ρ T s hTv hs hxc)⟩

/-- Module M5: the normalised shell volumes are bounded below by a positive constant. -/
theorem p354_pos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X) [μ.IsAddHaarMeasure]
    (H : X → ℝ) (hH : ContDiff ℝ 1 H) (E : ℝ) (x₀ : X) (hx₀E : H x₀ = E)
    (hx₀ : fderiv ℝ H x₀ ≠ 0) (a : ℝ) (ha : 0 < a)
    (hK : IsCompact (H ⁻¹' Set.Icc (E - a) (E + a))) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0),
      κ ≤ (∫ _x in H ⁻¹' Set.Icc E (E + δ), (1:ℝ) ∂μ) / δ := by
  obtain ⟨v, c, T, η, x₁, ρ', hc, hT, hη, hρ', hgeo⟩ := p354_pos_geom H hH E x₀ hx₀E hx₀
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall x₀
  have hμpos : 0 < μ.real (Metric.ball x₁ ρ') :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ x₁ hρ').ne'
      (MeasureTheory.measure_ball_lt_top).ne
  refine ⟨μ.real (Metric.ball x₁ ρ') / (3 * c) / T, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min ha hη)] with δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδa : δ < a := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have hδη : δ < η := lt_of_lt_of_le hδ.2 (min_le_right _ _)
  have hSm : MeasurableSet (H ⁻¹' Set.Icc E (E + δ)) :=
    measurableSet_Icc.preimage hH.continuous.measurable
  have hFm : Measurable ((H ⁻¹' Set.Icc E (E + δ)).indicator (fun _ : X => (1:ℝ))) :=
    measurable_const.indicator hSm
  have hFb : ∀ x, |(H ⁻¹' Set.Icc E (E + δ)).indicator (fun _ : X => (1:ℝ)) x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ H ⁻¹' Set.Icc E (E + δ)
    · rw [Set.indicator_of_mem hx, abs_one]
    · rw [Set.indicator_of_notMem hx, abs_zero]
      exact zero_le_one
  have hFs : ∀ x, (H ⁻¹' Set.Icc E (E + δ)).indicator (fun _ : X => (1:ℝ)) x ≠ 0 →
      x ∈ Metric.closedBall x₀ R := by
    intro x hx
    have hxS : x ∈ H ⁻¹' Set.Icc E (E + δ) := by
      by_contra h
      exact hx (Set.indicator_of_notMem h _)
    exact hR ⟨by have := hxS.1; linarith, by have := hxS.2; linarith⟩
  have hav := p354_avg μ _ hFm 1 R hFb x₀ hFs v T hT
  have havi := p354_avg_integrable μ _ hFm 1 R hFb x₀ hFs v T
  rw [MeasureTheory.integral_indicator hSm] at hav
  have hlow : ∀ x, (Metric.ball x₁ ρ').indicator (fun _ => δ / (3 * c) / T) x
      ≤ (∫ s in Set.Icc (0:ℝ) T,
          (H ⁻¹' Set.Icc E (E + δ)).indicator (fun _ : X => (1:ℝ)) (x + s • v)) / T := by
    intro x
    by_cases hx : x ∈ Metric.ball x₁ ρ'
    · rw [Set.indicator_of_mem hx]
      obtain ⟨h0, hTE, hder⟩ := hgeo x hx
      have hgc : Continuous fun s : ℝ => H (x + s • v) :=
        hH.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      have hsl : δ / (3 * c) ≤ ∫ s in Set.Icc (0:ℝ) T,
          (H ⁻¹' Set.Icc E (E + δ)).indicator (fun _ : X => (1:ℝ)) (x + s • v) :=
        p354_slice_lower (fun s : ℝ => H (x + s • v))
          (fun s : ℝ => fderiv ℝ H (x + s • v) v) T c (3 * c) hT hgc
          (fun s _ => p354_line_deriv H (hH.differentiable one_ne_zero) x v s)
          (fun s hs => (hder s hs).1) hc (fun s hs => (hder s hs).2) E δ hδ0
          (show H (x + (0:ℝ) • v) ≤ E by rw [zero_smul, add_zero]; exact h0)
          (show E + δ ≤ H (x + T • v) by linarith)
      exact div_le_div_of_nonneg_right hsl hT.le
    · rw [Set.indicator_of_notMem hx]
      exact div_nonneg (MeasureTheory.integral_nonneg fun s =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) _) hT.le
  have hmono := MeasureTheory.integral_mono
    ((MeasureTheory.integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (MeasureTheory.integrableOn_const (MeasureTheory.measure_ball_lt_top).ne)) havi hlow
  rw [MeasureTheory.integral_indicator_const _ Metric.isOpen_ball.measurableSet, ← hav,
    smul_eq_mul] at hmono
  rw [le_div_iff₀ hδ0]
  refine le_trans (le_of_eq ?_) hmono
  ring

/-- Assembly for a general finite-dimensional space with an additive Haar measure. -/
theorem p354_final {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X) [μ.IsAddHaarMeasure]
    (H : X → ℝ) (E : ℝ) (hH : ContDiff ℝ 1 H) (hne : (H ⁻¹' {E}).Nonempty)
    (hreg : ∀ x, H x = E → fderiv ℝ H x ≠ 0)
    (hcomp : ∃ a > (0:ℝ), IsCompact (H ⁻¹' Set.Icc (E - a) (E + a))) :
    ∃ C : ℝ, ∃ ν : MeasureTheory.Measure X, MeasureTheory.IsProbabilityMeasure ν ∧
      ν (H ⁻¹' {E})ᶜ = 0 ∧ ∀ f : X → ℝ, Continuous f → (∃ M : ℝ, ∀ x, |f x| ≤ M) →
        Filter.Tendsto (fun δ : ℝ => C * (∫ x in H ⁻¹' Set.Icc E (E + δ), f x ∂μ) / δ)
          (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (∫ x, f x ∂ν)) := by
  obtain ⟨a, ha, hK⟩ := hcomp
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀E : H x₀ = E := hx₀
  obtain ⟨μ₀, hfin, hnull, hrep⟩ := p354_measure μ H hH.continuous E a ha hK
    (fun f hf hb => p354_global μ H hH E hreg a ha hK f hf hb)
  obtain ⟨κ, hκ, hev⟩ := p354_pos μ H hH E x₀ hx₀E (hreg x₀ hx₀E) a ha hK
  have h1 := hrep (fun _ => (1:ℝ)) continuous_const ⟨1, fun _ => by rw [abs_one]⟩
  have hm : κ ≤ ∫ _x : X, (1:ℝ) ∂μ₀ := ge_of_tendsto h1 hev
  rw [MeasureTheory.integral_const, smul_eq_mul, mul_one] at hm
  have hmpos : 0 < μ₀.real Set.univ := lt_of_lt_of_le hκ hm
  have hinv : (0:ℝ) ≤ 1 / μ₀.real Set.univ := by positivity
  have huniv : μ₀ Set.univ = ENNReal.ofReal (μ₀.real Set.univ) := by
    rw [MeasureTheory.measureReal_def, ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top μ₀ _)]
  refine ⟨1 / μ₀.real Set.univ, ENNReal.ofReal (1 / μ₀.real Set.univ) • μ₀, ⟨?_⟩, ?_, ?_⟩
  · rw [MeasureTheory.Measure.smul_apply, smul_eq_mul, huniv, ← ENNReal.ofReal_mul hinv,
      one_div, inv_mul_cancel₀ hmpos.ne', ENNReal.ofReal_one]
  · rw [MeasureTheory.Measure.smul_apply, hnull, smul_zero]
  · intro f hf hb
    have h2 := (hrep f hf hb).const_mul (1 / μ₀.real Set.univ)
    have h3 : ∫ x, f x ∂(ENNReal.ofReal (1 / μ₀.real Set.univ) • μ₀)
        = 1 / μ₀.real Set.univ * ∫ x, f x ∂μ₀ := by
      rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal hinv, smul_eq_mul]
    rw [h3]
    refine h2.congr fun δ => ?_
    rw [mul_div_assoc]

end Mo449468Corrected

open OMA.S_mo_449468 Mo449468Corrected MeasureTheory Filter Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_449468.main := by
  intro d N _ _ H E hH hne hreg hcomp
  exact p354_final (MeasureTheory.volume : MeasureTheory.Measure (OMA.S_mo_449468.Phase d N))
    H E (hH.of_le le_top) hne hreg hcomp
