import OMAStatements.S_mo_231237

import Mathlib

/-!
# MathOverflow 231237 for probability measures: one-sided differentiation holds

Let g(x) = G(−∞, x) and q(u) = sup {t | g(t) ≤ u} for u in (0, 1) (a quantile function), so that t ≤ q(u) ↔ g(t) ≤ u and
G is the image of Lebesgue measure on (0, 1) under q. With ψ = (dF/dG) ∘ q on (0, 1) one gets, for x ≤ y,
G[x, y) = |[g x, g y]| and F[x, y) = ∫ ψ over [g x, g y]. At an atom x of G the ratio tends to F{x}/G{x} = (dF/dG)(x).
For G-almost every other x: g x lies in (0, 1), q(g x) = x, g(x + h) decreases to g x strictly from above as h → 0+, and
g x avoids the Lebesgue-null set where one-sided Lebesgue differentiation of ψ fails; so the ratio is an average of ψ
over [g x, g(x + h)], which tends to ψ(g x) = (dF/dG)(x).
-/

namespace Mo231237Corrected
open OMA.S_mo_231237

-- ===== shared auxiliary definitions (complete) =====

-- the left-continuous distribution function of G as a real number: g x = G (-inf, x)
noncomputable def p240_g (G : MeasureTheory.Measure ℝ) (x : ℝ) : ℝ := (G (Set.Iio x)).toReal

-- the upper quantile function of G: q u = sup {t | G (-inf, t) ≤ u} for u in (0, 1), and 0 elsewhere
noncomputable def p240_q (G : MeasureTheory.Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Set.Ioo (0 : ℝ) 1 then sSup {t : ℝ | p240_g G t ≤ u} else 0

-- the density dF/dG transported to the unit interval (0 outside (0, 1))
noncomputable def p240_psi (F G : MeasureTheory.Measure ℝ) : ℝ → ENNReal :=
  (Set.Ioo (0 : ℝ) 1).indicator (fun u => F.rnDeriv G (p240_q G u))

-- ===== MODULE M1 distribution function g and quantile function q; G is the image of Lebesgue on (0,1) under q
-- uses: nothing. interface: p240_g_mono, p240_g_nonneg, p240_g_le_one, p240_Ico_eq, p240_tendsto_Ico,
--   p240_q_galois, p240_q_measurable, p240_map_q

theorem p240_g_mono (G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure G] :
    Monotone (p240_g G) := by
  intro x y hxy
  exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top G _) (MeasureTheory.measure_mono (Set.Iio_subset_Iio hxy))

theorem p240_g_nonneg (G : MeasureTheory.Measure ℝ) (x : ℝ) : 0 ≤ p240_g G x := by
  exact ENNReal.toReal_nonneg

theorem p240_g_le_one (G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure G] (x : ℝ) :
    p240_g G x ≤ 1 := by
  have h : G (Set.Iio x) ≤ 1 := MeasureTheory.prob_le_one
  have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h
  rw [ENNReal.toReal_one] at h2
  exact h2

theorem p240_Ico_eq (G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure G] {x y : ℝ}
    (hxy : x ≤ y) : G (Set.Ico x y) = ENNReal.ofReal (p240_g G y - p240_g G x) := by
  have hu : G (Set.Iio y) = G (Set.Iio x) + G (Set.Ico x y) := by
    rw [← Set.Iio_union_Ico_eq_Iio hxy]
    exact MeasureTheory.measure_union
      (Set.disjoint_left.mpr (fun t ht ht' => absurd ht'.1 (not_le.mpr ht))) measurableSet_Ico
  unfold p240_g
  rw [hu, ENNReal.toReal_add (MeasureTheory.measure_ne_top G _) (MeasureTheory.measure_ne_top G _),
    add_sub_cancel_left, ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top G _)]

theorem p240_tendsto_Ico (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] (x : ℝ) :
    Filter.Tendsto (fun h : ℝ => μ (Set.Ico x (x + h))) (nhdsWithin 0 (Set.Ioi 0)) (nhds (μ {x})) := by
  have hI : (⋂ r, ⋂ (_ : r > (0 : ℝ)), Set.Ico x (x + r)) = {x} := by
    ext t
    simp only [Set.mem_iInter, Set.mem_Ico, Set.mem_singleton_iff]
    constructor
    · intro h
      have h1 := (h 1 one_pos).1
      refine le_antisymm ?_ h1
      by_contra hc
      have h2 := (h (t - x) (sub_pos.mpr (not_le.mp hc))).2
      linarith
    · rintro rfl r hr
      exact ⟨le_refl _, by linarith⟩
  have h := MeasureTheory.tendsto_measure_biInter_gt (μ := μ) (s := fun r : ℝ => Set.Ico x (x + r)) (a := 0)
    (fun r _ => measurableSet_Ico.nullMeasurableSet)
    (fun i j _ hij => Set.Ico_subset_Ico_right (by linarith))
    ⟨1, one_pos, MeasureTheory.measure_ne_top μ _⟩
  rw [hI] at h
  exact h

theorem p240_M1_g_add_Ici (G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure G] (t : ℝ) :
    p240_g G t + (G (Set.Ici t)).toReal = 1 := by
  have hadd : G (Set.Iio t) + G (Set.Ici t) = 1 := by
    rw [← Set.compl_Iio, MeasureTheory.measure_add_measure_compl measurableSet_Iio, MeasureTheory.measure_univ]
  have h := congrArg ENNReal.toReal hadd
  rwa [ENNReal.toReal_add (MeasureTheory.measure_ne_top G _) (MeasureTheory.measure_ne_top G _),
    ENNReal.toReal_one] at h

theorem p240_M1_exists_gt (G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure G] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) : ∃ T : ℝ, u < p240_g G T := by
  have h1 : ∀ᶠ s in Filter.atTop, ENNReal.ofReal u < G (Set.Iic s) := by
    have h := MeasureTheory.tendsto_measure_Iic_atTop G
    rw [MeasureTheory.measure_univ] at h
    exact h.eventually (lt_mem_nhds (ENNReal.ofReal_lt_one.mpr hu.2))
  obtain ⟨T, hT⟩ := h1.exists
  refine ⟨T + 1, ?_⟩
  unfold p240_g
  rw [← ENNReal.ofReal_lt_iff_lt_toReal hu.1.le (MeasureTheory.measure_ne_top G _)]
  exact lt_of_lt_of_le hT (MeasureTheory.measure_mono (fun s hs => lt_of_le_of_lt hs (lt_add_one T)))

theorem p240_M1_exists_le (G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure G] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) : ∃ T : ℝ, p240_g G T ≤ u := by
  have h1 : ∀ᶠ s in Filter.atBot, ENNReal.ofReal (1 - u) < G (Set.Ici s) := by
    have h := MeasureTheory.tendsto_measure_Ici_atBot G
    rw [MeasureTheory.measure_univ] at h
    exact h.eventually (lt_mem_nhds (ENNReal.ofReal_lt_one.mpr (by linarith [hu.1])))
  obtain ⟨T, hT⟩ := h1.exists
  refine ⟨T, ?_⟩
  rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith [hu.2]) (MeasureTheory.measure_ne_top G _)] at hT
  linarith [p240_M1_g_add_Ici G T]

theorem p240_q_galois (G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure G] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) : t ≤ p240_q G u ↔ p240_g G t ≤ u := by
  have hq : p240_q G u = sSup {s : ℝ | p240_g G s ≤ u} := by
    unfold p240_q
    rw [if_pos hu]
  rw [hq]
  have hbdd : BddAbove {s : ℝ | p240_g G s ≤ u} := by
    obtain ⟨T, hT⟩ := p240_M1_exists_gt G hu
    refine ⟨T, fun s hs => ?_⟩
    by_contra hc
    exact absurd (lt_of_lt_of_le hT (p240_g_mono G (not_le.mp hc).le)) (not_lt.mpr hs)
  have hne : {s : ℝ | p240_g G s ≤ u}.Nonempty := p240_M1_exists_le G hu
  constructor
  · intro ht
    have hlt : ∀ s, s < t → p240_g G s ≤ u := by
      intro s hs
      obtain ⟨r, hr, hsr⟩ := exists_lt_of_lt_csSup hne (lt_of_lt_of_le hs ht)
      exact le_trans (p240_g_mono G hsr.le) hr
    have hU : (⋃ n : ℕ, Set.Iio (t - 1 / ((n : ℝ) + 1))) = Set.Iio t := by
      ext s
      simp only [Set.mem_iUnion, Set.mem_Iio]
      constructor
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hs
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hs)
        exact ⟨n, by linarith⟩
    have hmono : Monotone (fun n : ℕ => Set.Iio (t - 1 / ((n : ℝ) + 1))) := by
      intro n m hnm
      apply Set.Iio_subset_Iio
      have hnm' : ((n : ℝ) + 1) ≤ ((m : ℝ) + 1) := by exact_mod_cast Nat.succ_le_succ hnm
      have h2 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hnm'
      linarith
    have hle : G (Set.Iio t) ≤ ENNReal.ofReal u := by
      rw [← hU, hmono.measure_iUnion]
      refine iSup_le fun n => ?_
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h3 := hlt (t - 1 / ((n : ℝ) + 1)) (by linarith)
      exact (ENNReal.le_ofReal_iff_toReal_le (MeasureTheory.measure_ne_top G _) hu.1.le).mpr h3
    exact (ENNReal.le_ofReal_iff_toReal_le (MeasureTheory.measure_ne_top G _) hu.1.le).mp hle
  · intro ht
    exact le_csSup hbdd ht

theorem p240_q_measurable (G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure G] :
    Measurable (p240_q G) := by
  refine measurable_of_Ici fun t => ?_
  have h : p240_q G ⁻¹' Set.Ici t =
      (Set.Ioo (0 : ℝ) 1 ∩ Set.Ici (p240_g G t)) ∪ ((Set.Ioo (0 : ℝ) 1)ᶜ ∩ {_u : ℝ | t ≤ 0}) := by
    ext u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · have h1 := p240_q_galois G hu t
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, h1, hu,
        true_and, not_true_eq_false, false_and, or_false]
    · have h1 : p240_q G u = 0 := by
        unfold p240_q
        rw [if_neg hu]
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, h1, hu,
        false_and, not_false_eq_true, true_and, false_or]
      rfl
  rw [h]
  exact (measurableSet_Ioo.inter measurableSet_Ici).union (measurableSet_Ioo.compl.inter (MeasurableSet.const _))

theorem p240_map_q (G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure G] :
    MeasureTheory.Measure.map (p240_q G) (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) = G := by
  refine (MeasureTheory.Measure.ext_of_Ici G _ fun t => ?_).symm
  rw [MeasureTheory.Measure.map_apply (p240_q_measurable G) measurableSet_Ici,
    MeasureTheory.Measure.restrict_apply (p240_q_measurable G measurableSet_Ici)]
  have hset : p240_q G ⁻¹' Set.Ici t ∩ Set.Ioo (0 : ℝ) 1 = Set.Ici (p240_g G t) ∩ Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(p240_q_galois G h2 t).mp h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(p240_q_galois G h2 t).mpr h1, h2⟩
  rw [hset]
  have hvol : MeasureTheory.volume (Set.Ici (p240_g G t) ∩ Set.Ioo (0 : ℝ) 1) =
      ENNReal.ofReal (1 - p240_g G t) := by
    apply le_antisymm
    · calc MeasureTheory.volume (Set.Ici (p240_g G t) ∩ Set.Ioo (0 : ℝ) 1)
          ≤ MeasureTheory.volume (Set.Ico (p240_g G t) 1) :=
            MeasureTheory.measure_mono (fun u hu => ⟨hu.1, hu.2.2⟩)
        _ = ENNReal.ofReal (1 - p240_g G t) := Real.volume_Ico
    · calc ENNReal.ofReal (1 - p240_g G t) = MeasureTheory.volume (Set.Ioo (p240_g G t) 1) := Real.volume_Ioo.symm
        _ ≤ MeasureTheory.volume (Set.Ici (p240_g G t) ∩ Set.Ioo (0 : ℝ) 1) :=
            MeasureTheory.measure_mono
              (fun u hu => ⟨hu.1.le, lt_of_le_of_lt (p240_g_nonneg G t) hu.1, hu.2⟩)
  rw [hvol, show 1 - p240_g G t = (G (Set.Ici t)).toReal by linarith [p240_M1_g_add_Ici G t],
    ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top G _)]

-- ===== MODULE M2 transport: interval ratios of F and G become Lebesgue averages of psi
-- uses: M1. interface: p240_psi_measurable, p240_lintegral_psi, p240_G_Ico, p240_F_Ico

theorem p240_M2_setLIntegral (G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure G]
    {f : ℝ → ENNReal} (hf : Measurable f) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ t in s, f t ∂G =
      ∫⁻ u in p240_q G ⁻¹' s, f (p240_q G u) ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have h := MeasureTheory.setLIntegral_map (μ := MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) hs hf
    (p240_q_measurable G)
  rwa [p240_map_q G] at h

theorem p240_psi_measurable (F G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure G] :
    Measurable (p240_psi F G) := by
  unfold p240_psi
  exact ((MeasureTheory.Measure.measurable_rnDeriv F G).comp (p240_q_measurable G)).indicator measurableSet_Ioo

theorem p240_lintegral_psi (F G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure F]
    [MeasureTheory.IsProbabilityMeasure G] :
    ∫⁻ u, p240_psi F G u ∂MeasureTheory.volume ≠ ⊤ := by
  unfold p240_psi
  rw [MeasureTheory.lintegral_indicator measurableSet_Ioo]
  have h := MeasureTheory.lintegral_map (μ := MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))
    (MeasureTheory.Measure.measurable_rnDeriv F G) (p240_q_measurable G)
  rw [p240_map_q G] at h
  rw [← h]
  exact (MeasureTheory.Measure.lintegral_rnDeriv_lt_top F G).ne

theorem p240_G_Ico (G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure G] {x y : ℝ}
    (hxy : x ≤ y) : G (Set.Ico x y) = MeasureTheory.volume (Set.Icc (p240_g G x) (p240_g G y)) := by
  rw [p240_Ico_eq G hxy, Real.volume_Icc]

theorem p240_F_Ico (F G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure F]
    [MeasureTheory.IsProbabilityMeasure G] (hFG : MeasureTheory.Measure.AbsolutelyContinuous F G) (x y : ℝ) :
    F (Set.Ico x y) = ∫⁻ u in Set.Icc (p240_g G x) (p240_g G y), p240_psi F G u ∂MeasureTheory.volume := by
  have hF : F (Set.Ico x y) = ∫⁻ t in Set.Ico x y, F.rnDeriv G t ∂G := by
    conv_lhs => rw [← MeasureTheory.Measure.withDensity_rnDeriv_eq F G hFG]
    exact MeasureTheory.withDensity_apply _ measurableSet_Ico
  rw [hF, p240_M2_setLIntegral G (MeasureTheory.Measure.measurable_rnDeriv F G) measurableSet_Ico,
    MeasureTheory.Measure.restrict_restrict (p240_q_measurable G measurableSet_Ico)]
  have hset : p240_q G ⁻¹' Set.Ico x y ∩ Set.Ioo (0 : ℝ) 1 =
      Set.Ico (p240_g G x) (p240_g G y) ∩ Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨(p240_q_galois G h3 x).mp h1, ?_⟩, h3⟩
      by_contra hc
      exact absurd ((p240_q_galois G h3 y).mpr (not_lt.mp hc)) (not_le.mpr h2)
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨(p240_q_galois G h3 x).mpr h1, ?_⟩, h3⟩
      by_contra hc
      exact absurd ((p240_q_galois G h3 y).mp (not_lt.mp hc)) (not_le.mpr h2)
  have hae : (Set.Ico (p240_g G x) (p240_g G y) ∩ Set.Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[MeasureTheory.volume]
      (Set.Ioo (0 : ℝ) 1 ∩ Set.Icc (p240_g G x) (p240_g G y) : Set ℝ) := by
    rw [Set.inter_comm (Set.Ioo (0 : ℝ) 1)]
    exact MeasureTheory.Ico_ae_eq_Icc.inter (Filter.EventuallyEq.refl _ _)
  rw [hset, MeasureTheory.Measure.restrict_congr_set hae]
  unfold p240_psi
  rw [MeasureTheory.lintegral_indicator measurableSet_Ioo,
    MeasureTheory.Measure.restrict_restrict measurableSet_Ioo]

-- ===== MODULE M3 exceptional sets: G-almost every point is good
-- uses: M1. interface: p240_g_q, p240_ae_pos_right, p240_ae_g_pos, p240_ae_not_mem_null, p240_q_g

theorem p240_M3_Iic (G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure G] (x : ℝ) :
    (G (Set.Iic x)).toReal = p240_g G x + (G {x}).toReal := by
  have hu : G (Set.Iic x) = G (Set.Iio x) + G {x} := by
    rw [← Set.Iio_union_right]
    exact MeasureTheory.measure_union (Set.disjoint_singleton_right.mpr (fun h => lt_irrefl x h))
      (measurableSet_singleton x)
  unfold p240_g
  rw [hu, ENNReal.toReal_add (MeasureTheory.measure_ne_top G _) (MeasureTheory.measure_ne_top G _)]

theorem p240_M3_ae_of_q (G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure G] {p : ℝ → Prop}
    (hp : MeasurableSet {x | p x})
    (h : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)), p (p240_q G u)) : ∀ᵐ x ∂G, p x := by
  have h1 : ∀ᵐ x ∂(MeasureTheory.Measure.map (p240_q G) (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))),
      p x := by
    rw [MeasureTheory.ae_map_iff (p240_q_measurable G).aemeasurable hp]
    exact h
  rwa [p240_map_q G] at h1

theorem p240_g_q (G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure G] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (h0 : G {p240_q G u} = 0) : p240_g G (p240_q G u) = u := by
  have h1 : p240_g G (p240_q G u) ≤ u := (p240_q_galois G hu _).mp le_rfl
  refine le_antisymm h1 ?_
  have h2 : ∀ h : ℝ, 0 < h → u ≤ p240_g G (p240_q G u) + (G (Set.Ico (p240_q G u) (p240_q G u + h))).toReal := by
    intro h hh
    have h3 : ¬ (p240_q G u + h ≤ p240_q G u) := by linarith
    rw [p240_q_galois G hu] at h3
    have h4 := p240_Ico_eq G (show p240_q G u ≤ p240_q G u + h by linarith)
    rw [h4, ENNReal.toReal_ofReal (sub_nonneg.mpr (p240_g_mono G (by linarith)))]
    linarith
  have h5 : Filter.Tendsto
      (fun h : ℝ => p240_g G (p240_q G u) + (G (Set.Ico (p240_q G u) (p240_q G u + h))).toReal)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (p240_g G (p240_q G u) + (G {p240_q G u}).toReal)) :=
    tendsto_const_nhds.add
      ((ENNReal.tendsto_toReal (MeasureTheory.measure_ne_top G _)).comp (p240_tendsto_Ico G (p240_q G u)))
  rw [h0, ENNReal.toReal_zero, add_zero] at h5
  exact ge_of_tendsto h5 (by filter_upwards [self_mem_nhdsWithin] with h hh using h2 h hh)

theorem p240_ae_pos_right (G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure G] :
    ∀ᵐ x ∂G, ∀ y : ℝ, x < y → G (Set.Ico x y) ≠ 0 := by
  have hg : Measurable (p240_g G) := (p240_g_mono G).measurable
  have h1 : ∀ r : ℚ, ∀ᵐ x ∂G, x < (r : ℝ) → p240_g G x < p240_g G (r : ℝ) := by
    intro r
    apply p240_M3_ae_of_q G
    · have hs : {x : ℝ | x < (r : ℝ) → p240_g G x < p240_g G (r : ℝ)} =
          Set.Ici (r : ℝ) ∪ {x : ℝ | p240_g G x < p240_g G (r : ℝ)} := by
        ext x
        constructor
        · intro h
          by_cases hx : x < (r : ℝ)
          · exact Or.inr (h hx)
          · exact Or.inl (not_lt.mp hx)
        · rintro (h | h) hx
          · exact absurd hx (not_lt.mpr h)
          · exact h
      rw [hs]
      exact measurableSet_Ici.union (measurableSet_lt hg measurable_const)
    · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun u hu hlt => ?_
      have h2 : p240_g G (p240_q G u) ≤ u := (p240_q_galois G hu _).mp le_rfl
      have h3 : ¬ ((r : ℝ) ≤ p240_q G u) := not_le.mpr hlt
      rw [p240_q_galois G hu] at h3
      linarith
  rw [← MeasureTheory.ae_all_iff] at h1
  filter_upwards [h1] with x hx y hxy h0
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hxy
  have h2 := hx r hr1
  have h4 : G (Set.Ico x (r : ℝ)) = 0 := MeasureTheory.measure_mono_null (Set.Ico_subset_Ico_right hr2.le) h0
  rw [p240_Ico_eq G hr1.le] at h4
  have h5 := ENNReal.ofReal_eq_zero.mp h4
  linarith

theorem p240_ae_g_pos (G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure G] :
    ∀ᵐ x ∂G, G {x} = 0 → 0 < p240_g G x := by
  have hmono : Monotone (fun x : ℝ => G (Set.Iic x)) :=
    fun a b hab => MeasureTheory.measure_mono (Set.Iic_subset_Iic.mpr hab)
  have h1 : ∀ᵐ x ∂G, 0 < G (Set.Iic x) := by
    apply p240_M3_ae_of_q G (measurableSet_lt measurable_const hmono.measurable)
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_
    by_contra hc
    have hz : G (Set.Iic (p240_q G u)) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hc)
    have h0 : G {p240_q G u} = 0 :=
      MeasureTheory.measure_mono_null (Set.singleton_subset_iff.mpr Set.self_mem_Iic) hz
    have h2 := p240_g_q G hu h0
    have h3 := p240_M3_Iic G (p240_q G u)
    rw [hz, h0, ENNReal.toReal_zero, add_zero] at h3
    linarith [hu.1]
  filter_upwards [h1] with x hx h0
  have h3 := p240_M3_Iic G x
  rw [h0, ENNReal.toReal_zero, add_zero] at h3
  rw [← h3]
  exact ENNReal.toReal_pos hx.ne' (MeasureTheory.measure_ne_top G _)

theorem p240_ae_not_mem_null (G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure G]
    {N : Set ℝ} (hN : MeasureTheory.volume N = 0) :
    ∀ᵐ x ∂G, G {x} = 0 → p240_g G x ∉ N := by
  obtain ⟨N', hNN', hN'm, hN'0⟩ := MeasureTheory.exists_measurable_superset_of_null hN
  have hg : Measurable (p240_g G) := (p240_g_mono G).measurable
  have hmono : Monotone (fun x : ℝ => (G (Set.Iic x)).toReal) :=
    fun a b hab => ENNReal.toReal_mono (MeasureTheory.measure_ne_top G _)
      (MeasureTheory.measure_mono (Set.Iic_subset_Iic.mpr hab))
  have h1 : ∀ᵐ x ∂G, (G (Set.Iic x)).toReal = p240_g G x → p240_g G x ∉ N' := by
    apply p240_M3_ae_of_q G
    · have hs : {x : ℝ | (G (Set.Iic x)).toReal = p240_g G x → p240_g G x ∉ N'} =
          {x : ℝ | (G (Set.Iic x)).toReal = p240_g G x}ᶜ ∪ (p240_g G ⁻¹' N')ᶜ := by
        ext x
        constructor
        · intro h
          by_cases hc : (G (Set.Iic x)).toReal = p240_g G x
          · exact Or.inr (h hc)
          · exact Or.inl hc
        · rintro (h | h) hc
          · exact absurd hc h
          · exact h
      rw [hs]
      exact (measurableSet_eq_fun hmono.measurable hg).compl.union (hg hN'm).compl
    · have h2 : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)), u ∉ N' :=
        MeasureTheory.measure_eq_zero_iff_ae_notMem.mp
          (nonpos_iff_eq_zero.mp (le_trans (MeasureTheory.Measure.restrict_apply_le _ _) hN'0.le))
      filter_upwards [h2, MeasureTheory.ae_restrict_mem measurableSet_Ioo] with u hu1 hu2 heq
      have h3 := p240_M3_Iic G (p240_q G u)
      have h0 : G {p240_q G u} = 0 := by
        have h4 : (G {p240_q G u}).toReal = 0 := by linarith
        rcases (ENNReal.toReal_eq_zero_iff _).mp h4 with h5 | h5
        · exact h5
        · exact absurd h5 (MeasureTheory.measure_ne_top G _)
      rw [p240_g_q G hu2 h0]
      exact hu1
  filter_upwards [h1] with x hx h0 hmem
  have h3 := p240_M3_Iic G x
  rw [h0, ENNReal.toReal_zero, add_zero] at h3
  exact hx h3 (hNN' hmem)

theorem p240_q_g (G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure G] {x : ℝ}
    (h0 : 0 < p240_g G x) (hx : ∀ y : ℝ, x < y → G (Set.Ico x y) ≠ 0) :
    p240_g G x ∈ Set.Ioo (0 : ℝ) 1 ∧ p240_q G (p240_g G x) = x := by
  have hlt : ∀ y : ℝ, x < y → p240_g G x < p240_g G y := by
    intro y hy
    have h1 := hx y hy
    rw [p240_Ico_eq G hy.le] at h1
    have h2 := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h1)
    linarith
  have h1 : p240_g G x < 1 := lt_of_lt_of_le (hlt (x + 1) (by linarith)) (p240_g_le_one G _)
  have hu : p240_g G x ∈ Set.Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
  refine ⟨hu, le_antisymm ?_ ((p240_q_galois G hu x).mpr le_rfl)⟩
  by_contra hc
  have h2 := (p240_q_galois G hu _).mp (le_refl (p240_q G (p240_g G x)))
  linarith [hlt _ (not_le.mp hc)]

-- ===== MODULE M4 limits at a single point: atoms, right continuity of g, Lebesgue differentiation from the right
-- uses: M1. interface: p240_atom, p240_tendsto_g_right, p240_leb

theorem p240_atom (F G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure F]
    [MeasureTheory.IsProbabilityMeasure G] (hFG : MeasureTheory.Measure.AbsolutelyContinuous F G) {x : ℝ} (hx : G {x} ≠ 0) :
    Filter.Tendsto (fun h : ℝ => F (Set.Ico x (x + h)) / G (Set.Ico x (x + h)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (F.rnDeriv G x)) := by
  have hF : F {x} = F.rnDeriv G x * G {x} := by
    conv_lhs => rw [← MeasureTheory.Measure.withDensity_rnDeriv_eq F G hFG]
    rw [MeasureTheory.withDensity_apply _ (measurableSet_singleton x), MeasureTheory.lintegral_singleton]
  have h := ENNReal.Tendsto.div (p240_tendsto_Ico F x) (Or.inr hx) (p240_tendsto_Ico G x)
    (Or.inl (MeasureTheory.measure_ne_top G _))
  rw [hF, ENNReal.mul_div_cancel_right hx (MeasureTheory.measure_ne_top G _)] at h
  exact h

theorem p240_tendsto_g_right (G : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure G] {x : ℝ}
    (h0 : G {x} = 0) (hx : ∀ y : ℝ, x < y → G (Set.Ico x y) ≠ 0) :
    Filter.Tendsto (fun h : ℝ => p240_g G (x + h)) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin (p240_g G x) (Set.Ioi (p240_g G x))) := by
  have hrep : ∀ h : ℝ, 0 < h → p240_g G (x + h) = p240_g G x + (G (Set.Ico x (x + h))).toReal := by
    intro h hh
    rw [p240_Ico_eq G (by linarith : x ≤ x + h),
      ENNReal.toReal_ofReal (sub_nonneg.mpr (p240_g_mono G (by linarith)))]
    ring
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h5 : Filter.Tendsto (fun h : ℝ => p240_g G x + (G (Set.Ico x (x + h))).toReal)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (p240_g G x + (G {x}).toReal)) :=
      tendsto_const_nhds.add
        ((ENNReal.tendsto_toReal (MeasureTheory.measure_ne_top G _)).comp (p240_tendsto_Ico G x))
    rw [h0, ENNReal.toReal_zero, add_zero] at h5
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh using (hrep h hh).symm
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : (0 : ℝ) < h := hh
    have h1 := hx (x + h) (by linarith)
    rw [p240_Ico_eq G (by linarith : x ≤ x + h)] at h1
    have h2 := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h1)
    show p240_g G x < p240_g G (x + h)
    linarith

theorem p240_leb {f : ℝ → ENNReal} (hf : Measurable f) (h'f : ∫⁻ y, f y ∂MeasureTheory.volume ≠ ⊤) :
    ∀ᵐ u ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      Filter.Tendsto (fun v : ℝ => (∫⁻ y in Set.Icc u v, f y ∂MeasureTheory.volume) /
        MeasureTheory.volume (Set.Icc u v)) (nhdsWithin u (Set.Ioi u)) (nhds (f u)) := by
  have h := VitaliFamily.ae_tendsto_lintegral_div
    (IsUnifLocDoublingMeasure.vitaliFamily (MeasureTheory.volume : MeasureTheory.Measure ℝ) 1) hf.aemeasurable h'f
  filter_upwards [h] with u hu
  exact hu.comp (Real.tendsto_Icc_vitaliFamily_right u)

end Mo231237Corrected

open OMA.S_mo_231237 Mo231237Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_231237.main := by
  intro F G hF hG hFG
  have hleb := p240_leb (p240_psi_measurable F G) (p240_lintegral_psi F G)
  have hN : MeasureTheory.volume {u : ℝ | ¬ Filter.Tendsto (fun v : ℝ =>
      (∫⁻ y in Set.Icc u v, p240_psi F G y ∂MeasureTheory.volume) / MeasureTheory.volume (Set.Icc u v))
      (nhdsWithin u (Set.Ioi u)) (nhds (p240_psi F G u))} = 0 := MeasureTheory.ae_iff.mp hleb
  filter_upwards [p240_ae_pos_right G, p240_ae_g_pos G, p240_ae_not_mem_null G hN] with x h1 h2 h3
  by_cases hx : G {x} = 0
  · have h0 := h2 hx
    obtain ⟨hmem, hq⟩ := p240_q_g G h0 h1
    have hN' := h3 hx
    simp only [not_not] at hN'
    have hpsi : p240_psi F G (p240_g G x) = F.rnDeriv G x := by
      unfold p240_psi
      rw [Set.indicator_of_mem hmem, hq]
    rw [hpsi] at hN'
    have hcomp := hN'.comp (p240_tendsto_g_right G hx h1)
    refine Filter.Tendsto.congr' ?_ hcomp
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hle : x ≤ x + h := le_of_lt (lt_add_of_pos_right x hh)
    simp only [Function.comp_apply]
    rw [p240_F_Ico F G hFG x (x + h), p240_G_Ico G hle]
  · exact p240_atom F G hFG hx
