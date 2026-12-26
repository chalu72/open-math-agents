import OMAStatements.S_mo_69590

import Mathlib

/-!
# The isomorphism theorem for atomless σ-finite measures on standard Borel spaces

If μ = 0 take ν = 0. Otherwise `μ.toFinite` is a probability measure with the same null sets as μ; a Borel
isomorphism e of X with ℝ carries it to an atomless probability measure m on ℝ. Its distribution function F is
continuous. The quantile map Q(u) = inf {t | u ≤ F t} on (0, 1) satisfies F (Q u) = u and Q u ≤ t ↔ u ≤ F t, so Q
is measurable and pushes Lebesgue measure on (0, 1) to m; hence Q (F t) = t for m-almost every t, and the
preimage under F of a Lebesgue null set is m-null. With f = F ∘ e, g = e⁻¹ ∘ Q and ν the image of μ under f all
conditions follow. The argument through distribution function and quantile map is the one sketched by
ckpxgfnksd-max in issue 239024.
-/

namespace Mo69590Corrected
open OMA.S_mo_69590 MeasureTheory unitInterval

/-- The distribution function of an atomless probability measure on the line is continuous. -/
theorem p398_cdf_continuous (m : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure m]
    (h0 : ∀ x : ℝ, m {x} = 0) : Continuous (fun t : ℝ => ProbabilityTheory.cdf m t) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [(ProbabilityTheory.monotone_cdf m).continuousAt_iff_leftLim_eq_rightLim,
    (ProbabilityTheory.cdf m).rightLim_eq]
  have h1 : (ProbabilityTheory.cdf m).measure {x} = 0 := by
    rw [ProbabilityTheory.measure_cdf]
    exact h0 x
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at h1
  have h2 := (ProbabilityTheory.monotone_cdf m).leftLim_le (le_refl x)
  linarith

/-- The quantile map of `F` on the open unit interval (zero elsewhere). -/
noncomputable def p398_Q (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then sInf {t : ℝ | u ≤ F t} else 0

theorem p398_bdd (F : ℝ → ℝ) (hmono : Monotone F)
    (h0 : Filter.Tendsto F Filter.atBot (nhds 0)) (u : ℝ) (hu : 0 < u) :
    BddBelow {t : ℝ | u ≤ F t} := by
  obtain ⟨a, ha⟩ := (h0.eventually (gt_mem_nhds hu)).exists
  refine ⟨a, fun t ht => ?_⟩
  by_contra hlt
  have h1 : F t ≤ F a := hmono (le_of_lt (not_le.mp hlt))
  have h2 : u ≤ F t := ht
  linarith

theorem p398_F_Q (F : ℝ → ℝ) (hmono : Monotone F) (hcont : Continuous F)
    (h0 : Filter.Tendsto F Filter.atBot (nhds 0)) (h1 : Filter.Tendsto F Filter.atTop (nhds 1))
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) : F (p398_Q F u) = u := by
  have hQ : p398_Q F u = sInf {t : ℝ | u ≤ F t} := by
    unfold p398_Q
    rw [if_pos ⟨hu0, hu1⟩]
  rw [hQ]
  have hbdd := p398_bdd F hmono h0 u hu0
  obtain ⟨a, ha⟩ := (h0.eventually (gt_mem_nhds hu0)).exists
  obtain ⟨b, hb⟩ := (h1.eventually (lt_mem_nhds hu1)).exists
  have hne : {t : ℝ | u ≤ F t}.Nonempty := ⟨b, le_of_lt hb⟩
  have hcl : IsClosed {t : ℝ | u ≤ F t} := isClosed_le continuous_const hcont
  have hmem : u ≤ F (sInf {t : ℝ | u ≤ F t}) := IsClosed.csInf_mem hcl hne hbdd
  have hab : a ≤ b := by
    by_contra hlt
    have := hmono (le_of_lt (not_le.mp hlt))
    linarith
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc hab hcont.continuousOn
    (show u ∈ Set.Icc (F a) (F b) from ⟨le_of_lt ha, le_of_lt hb⟩)
  have hsle : sInf {t : ℝ | u ≤ F t} ≤ s := csInf_le hbdd (show u ≤ F s from le_of_eq hs.symm)
  have := hmono hsle
  linarith

theorem p398_Q_le_iff (F : ℝ → ℝ) (hmono : Monotone F) (hcont : Continuous F)
    (h0 : Filter.Tendsto F Filter.atBot (nhds 0)) (h1 : Filter.Tendsto F Filter.atTop (nhds 1))
    (u t : ℝ) (hu0 : 0 < u) (hu1 : u < 1) : p398_Q F u ≤ t ↔ u ≤ F t := by
  constructor
  · intro h
    have h2 := hmono h
    rw [p398_F_Q F hmono hcont h0 h1 u hu0 hu1] at h2
    exact h2
  · intro h
    have hQ : p398_Q F u = sInf {t : ℝ | u ≤ F t} := by
      unfold p398_Q
      rw [if_pos ⟨hu0, hu1⟩]
    rw [hQ]
    exact csInf_le (p398_bdd F hmono h0 u hu0) h

theorem p398_Q_preimage (F : ℝ → ℝ) (hmono : Monotone F) (hcont : Continuous F)
    (h0 : Filter.Tendsto F Filter.atBot (nhds 0)) (h1 : Filter.Tendsto F Filter.atTop (nhds 1))
    (t : ℝ) :
    p398_Q F ⁻¹' Set.Iic t =
      (Set.Ioo 0 1 ∩ Set.Iic (F t)) ∪ ((Set.Ioo 0 1)ᶜ ∩ {_u : ℝ | (0 : ℝ) ≤ t}) := by
  ext u
  simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff, Set.mem_Ioo,
    Set.mem_compl_iff, Set.mem_ofPred_eq]
  by_cases hu : 0 < u ∧ u < 1
  · rw [p398_Q_le_iff F hmono hcont h0 h1 u t hu.1 hu.2]
    constructor
    · intro h
      exact Or.inl ⟨hu, h⟩
    · rintro (h | h)
      · exact h.2
      · exact absurd hu h.1
  · have hQ : p398_Q F u = 0 := by
      unfold p398_Q
      rw [if_neg hu]
    rw [hQ]
    constructor
    · intro h
      exact Or.inr ⟨hu, h⟩
    · rintro (h | h)
      · exact absurd h.1 hu
      · exact h.2

theorem p398_Q_measurable (F : ℝ → ℝ) (hmono : Monotone F) (hcont : Continuous F)
    (h0 : Filter.Tendsto F Filter.atBot (nhds 0)) (h1 : Filter.Tendsto F Filter.atTop (nhds 1)) :
    Measurable (p398_Q F) := by
  refine measurable_of_Iic fun t => ?_
  rw [p398_Q_preimage F hmono hcont h0 h1 t]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (measurableSet_Ioo.compl.inter (MeasurableSet.const _))

/-- The quantile map pushes Lebesgue measure on `(0,1)` to `m`. -/
theorem p398_map_Q (m : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure m]
    (h0 : ∀ x : ℝ, m {x} = 0) :
    MeasureTheory.Measure.map (p398_Q (fun t : ℝ => ProbabilityTheory.cdf m t))
      ((MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioo 0 1)) = m := by
  have hmono : Monotone (fun t : ℝ => ProbabilityTheory.cdf m t) := ProbabilityTheory.monotone_cdf m
  have hcont := p398_cdf_continuous m h0
  have hb := ProbabilityTheory.tendsto_cdf_atBot m
  have ht := ProbabilityTheory.tendsto_cdf_atTop m
  have hQ := p398_Q_measurable _ hmono hcont hb ht
  have : MeasureTheory.IsFiniteMeasure
      ((MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioo 0 1)) :=
    ⟨by
      rw [MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top⟩
  have : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.Measure.map (p398_Q (fun t : ℝ => ProbabilityTheory.cdf m t))
        ((MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioo 0 1))) :=
    MeasureTheory.Measure.isFiniteMeasure_map _ _
  refine MeasureTheory.Measure.ext_of_Iic _ _ fun t => ?_
  rw [MeasureTheory.Measure.map_apply hQ measurableSet_Iic,
    MeasureTheory.Measure.restrict_apply (hQ measurableSet_Iic),
    ← ProbabilityTheory.ofReal_cdf m t]
  have hc0 := ProbabilityTheory.cdf_nonneg m t
  have hc1 := ProbabilityTheory.cdf_le_one m t
  apply le_antisymm
  · have hsub : p398_Q (fun t : ℝ => ProbabilityTheory.cdf m t) ⁻¹' Set.Iic t ∩ Set.Ioo 0 1 ⊆
        Set.Ioc 0 (ProbabilityTheory.cdf m t) := by
      rintro u ⟨hu1, hu2⟩
      exact ⟨hu2.1, (p398_Q_le_iff _ hmono hcont hb ht u t hu2.1 hu2.2).mp hu1⟩
    refine le_trans (MeasureTheory.measure_mono hsub) ?_
    rw [Real.volume_Ioc, sub_zero]
  · have hsub : Set.Ioo 0 (ProbabilityTheory.cdf m t) ⊆
        p398_Q (fun t : ℝ => ProbabilityTheory.cdf m t) ⁻¹' Set.Iic t ∩ Set.Ioo 0 1 := by
      rintro u ⟨hu1, hu2⟩
      have hu3 : u < 1 := lt_of_lt_of_le hu2 hc1
      exact ⟨(p398_Q_le_iff _ hmono hcont hb ht u t hu1 hu3).mpr (le_of_lt hu2), hu1, hu3⟩
    refine le_trans ?_ (MeasureTheory.measure_mono hsub)
    rw [Real.volume_Ioo, sub_zero]

/-- The real-line core: distribution function `F` and quantile map `Q`. -/
theorem p398_real (m : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure m]
    (h0 : ∀ x : ℝ, m {x} = 0) :
    ∃ F Q : ℝ → ℝ, Measurable F ∧ Measurable Q ∧ (∀ x, F x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ t ∂m, Q (F t) = t) ∧
      (∀ s : Set ℝ, MeasurableSet s →
        (MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure ℝ) s = 0 → m (F ⁻¹' s) = 0) := by
  have hmono : Monotone (fun t : ℝ => ProbabilityTheory.cdf m t) := ProbabilityTheory.monotone_cdf m
  have hcont := p398_cdf_continuous m h0
  have hb := ProbabilityTheory.tendsto_cdf_atBot m
  have ht := ProbabilityTheory.tendsto_cdf_atTop m
  have hQ := p398_Q_measurable _ hmono hcont hb ht
  have hF : Measurable (fun t : ℝ => ProbabilityTheory.cdf m t) := hcont.measurable
  have hmap := p398_map_Q m h0
  have hFQ := p398_F_Q _ hmono hcont hb ht
  refine ⟨fun t : ℝ => ProbabilityTheory.cdf m t,
    p398_Q (fun t : ℝ => ProbabilityTheory.cdf m t), hF, hQ,
    fun x => ⟨ProbabilityTheory.cdf_nonneg m x, ProbabilityTheory.cdf_le_one m x⟩, ?_, ?_⟩
  · have key : ∀ᵐ t ∂(MeasureTheory.Measure.map (p398_Q (fun t : ℝ => ProbabilityTheory.cdf m t))
        ((MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioo 0 1))),
        p398_Q (fun t : ℝ => ProbabilityTheory.cdf m t) (ProbabilityTheory.cdf m t) = t := by
      refine (MeasureTheory.ae_map_iff hQ.aemeasurable
        (measurableSet_eq_fun (hQ.comp hF) measurable_id)).mpr ?_
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
      refine Filter.Eventually.of_forall fun u hu => ?_
      exact congrArg (p398_Q (fun t : ℝ => ProbabilityTheory.cdf m t)) (hFQ u hu.1 hu.2)
    rw [hmap] at key
    exact key
  · intro s hs hs0
    have key : (MeasureTheory.Measure.map (p398_Q (fun t : ℝ => ProbabilityTheory.cdf m t))
        ((MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioo 0 1)))
        ((fun t : ℝ => ProbabilityTheory.cdf m t) ⁻¹' s) = 0 := by
      rw [MeasureTheory.Measure.map_apply hQ (hF hs),
        MeasureTheory.Measure.restrict_apply (hQ (hF hs))]
      refine MeasureTheory.measure_mono_null ?_ hs0
      rintro u ⟨hu1, hu2⟩
      have := hFQ u hu2.1 hu2.2
      have hu3 : ProbabilityTheory.cdf m
          (p398_Q (fun t : ℝ => ProbabilityTheory.cdf m t) u) ∈ s := hu1
      rw [this] at hu3
      exact hu3
    rw [hmap] at key
    exact key

end Mo69590Corrected

open OMA.S_mo_69590 Mo69590Corrected MeasureTheory unitInterval in
theorem OMA.solution : type_of% @OMA.S_mo_69590.main := by
  intro X _ _ _ μ _ _
  by_cases hμ : μ = 0
  · subst hμ
    have : Nonempty X := inferInstance
    refine ⟨0, MeasureTheory.Measure.AbsolutelyContinuous.zero _, fun _ => 0,
      fun _ => Classical.arbitrary X, ⟨measurable_const, MeasureTheory.Measure.map_zero _⟩,
      ⟨measurable_const, MeasureTheory.Measure.map_zero _⟩, ?_, ?_⟩
    · rw [MeasureTheory.ae_zero]
      exact Filter.eventually_bot
    · rw [MeasureTheory.ae_zero]
      exact Filter.eventually_bot
  · have : NeZero μ := ⟨hμ⟩
    let e : X ≃ᵐ ℝ := PolishSpace.measurableEquivOfNotCountable not_countable not_countable
    have : MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.map e μ.toFinite) :=
      MeasureTheory.Measure.isProbabilityMeasure_map e.measurable.aemeasurable
    have hatom : ∀ t : ℝ, (MeasureTheory.Measure.map e μ.toFinite) {t} = 0 := by
      intro t
      rw [MeasureTheory.Measure.map_apply e.measurable (measurableSet_singleton t)]
      have hsub : e ⁻¹' {t} ⊆ {e.symm t} := by
        intro x hx
        have hx' : e x = t := hx
        rw [Set.mem_singleton_iff, ← hx', e.symm_apply_apply]
      refine MeasureTheory.measure_mono_null hsub ?_
      rw [MeasureTheory.toFinite_apply_eq_zero_iff]
      exact MeasureTheory.measure_singleton _
    obtain ⟨F, Q, hF, hQ, hF01, hae, hnull⟩ :=
      p398_real (MeasureTheory.Measure.map e μ.toFinite) hatom
    let f : X → unitInterval := fun x => ⟨F (e x), hF01 (e x)⟩
    let g : unitInterval → X := fun y => e.symm (Q y)
    have hf : Measurable f := (hF.comp e.measurable).subtype_mk
    have hg : Measurable g := e.symm.measurable.comp (hQ.comp measurable_subtype_coe)
    have hgf : ∀ᵐ x ∂μ, g (f x) = x := by
      have h1 : ∀ᵐ x ∂μ.toFinite, Q (F (e x)) = e x :=
        MeasureTheory.ae_of_ae_map e.measurable.aemeasurable hae
      have h2 : ∀ᵐ x ∂μ, Q (F (e x)) = e x :=
        (MeasureTheory.absolutelyContinuous_toFinite μ).ae_le h1
      filter_upwards [h2] with x hx
      show e.symm (Q (F (e x))) = x
      rw [hx, e.symm_apply_apply]
    have hemb := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
    refine ⟨MeasureTheory.Measure.map f μ, ?_, f, g, ⟨hf, rfl⟩, ⟨hg, ?_⟩, hgf, ?_⟩
    · refine MeasureTheory.Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
      rw [hemb.comap_apply] at hs0
      have hs' : MeasurableSet (Subtype.val '' s) := hemb.measurableSet_image.mpr hs
      rw [MeasureTheory.Measure.map_apply hf hs]
      have h1 : μ.toFinite (e ⁻¹' (F ⁻¹' (Subtype.val '' s))) = 0 := by
        rw [← MeasureTheory.Measure.map_apply e.measurable (hF hs')]
        exact hnull _ hs' hs0
      rw [MeasureTheory.toFinite_apply_eq_zero_iff] at h1
      refine MeasureTheory.measure_mono_null ?_ h1
      intro x hx
      exact ⟨f x, hx, rfl⟩
    · rw [MeasureTheory.Measure.map_map hg hf]
      have h3 : g ∘ f =ᵐ[μ] id := hgf
      rw [MeasureTheory.Measure.map_congr h3, MeasureTheory.Measure.map_id]
    · refine (MeasureTheory.ae_map_iff hf.aemeasurable
        (measurableSet_eq_fun (hf.comp hg) measurable_id)).mpr ?_
      filter_upwards [hgf] with x hx
      exact congrArg f hx
