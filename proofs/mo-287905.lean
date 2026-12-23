import OMAStatements.S_mo_287905

import Mathlib

/-!
# MathOverflow 287905 with an integrable weight

Take f constant, f = c = |M| + 1, and A = c². For 0 < ε < 1/2 the inner boundary is the two points ε and 1 − ε, so the
boundary integral is L = 2A > M. For a given r choose e with e^(1−r) = 1/(8A) and K with K^(−r) = 1/(4A); let ρ be the
boundary distance where that distance is below e and the constant K elsewhere. On (0,1), ρ^(−r) is at most the sum of
x^(−r) on (0,e), its mirror image and 1/(4A); this majorant is integrable, and (1−r)·∫ ≤ 2A·e^(1−r) + (1−r)·A·K^(−r)
= 1/4 + (1−r)/4 < 1. A construction of this kind is described in a comment to issue 269734.
-/

namespace Mo287905Corrected
open OMA.S_mo_287905 Set MeasureTheory MeasureTheory.Measure Filter Topology InnerProductSpace

theorem mo287905_strip (r e : ℝ) (hr1 : r < 1) (he : 0 < e) :
    MeasureTheory.Integrable (Set.indicator (Set.Ioo (0 : ℝ) e) (fun x : ℝ => x ^ (-r)))
      MeasureTheory.volume ∧
    (∫ x : ℝ, Set.indicator (Set.Ioo (0 : ℝ) e) (fun x : ℝ => x ^ (-r)) x)
      = e ^ (1 - r) / (1 - r) := by
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ (-r)) MeasureTheory.volume 0 e :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-r)) (Set.Ioo 0 e)
      MeasureTheory.volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le he.le).1 h1).mono_set
      Set.Ioo_subset_Ioc_self
  refine ⟨h2.integrable_indicator measurableSet_Ioo, ?_⟩
  rw [MeasureTheory.integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le he.le,
    integral_rpow (Or.inl (by linarith))]
  have h3 : -r + 1 = 1 - r := by ring
  rw [h3, Real.zero_rpow (by linarith), sub_zero]

theorem mo287905_innerBoundary (e : ℝ) (h0 : 0 < e) (h1 : e < 1 / 2) :
    innerBoundary e = {e} ∪ {1 - e} := by
  ext x
  change ((0 < x ∧ x < 1) ∧ min x (1 - x) = e) ↔ (x = e ∨ x = 1 - e)
  constructor
  · rintro ⟨_, h⟩
    rcases min_choice x (1 - x) with h2 | h2
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · subst h
      exact ⟨⟨h0, by linarith⟩, min_eq_left (by linarith)⟩
    · subst h
      exact ⟨⟨by linarith, by linarith⟩, by rw [min_eq_right (by linarith)]; ring⟩

theorem mo287905_boundary_integral (a e : ℝ) (h0 : 0 < e) (h1 : e < 1 / 2) :
    (∫ _x in innerBoundary e, a ∂(MeasureTheory.Measure.hausdorffMeasure 0)) = 2 * a := by
  have hd : Disjoint ({e} : Set ℝ) {1 - e} := by
    rw [Set.disjoint_singleton]
    intro h
    linarith
  rw [mo287905_innerBoundary e h0 h1, MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def,
    MeasureTheory.measure_union hd (measurableSet_singleton _),
    MeasureTheory.Measure.hausdorffMeasure_zero_singleton,
    MeasureTheory.Measure.hausdorffMeasure_zero_singleton, smul_eq_mul]
  norm_num

theorem mo287905_harmonic (c : ℝ) (s : Set ℝ) :
    InnerProductSpace.HarmonicOnNhd (fun _ : ℝ => c) s := by
  intro x _
  refine ⟨contDiffAt_const, ?_⟩
  rw [InnerProductSpace.laplacian_const]

theorem mo287905_weight (A r : ℝ) (hA : 1 ≤ A) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ (ρ : ℝ → ℝ) (ε : ℝ),
        Measurable ρ ∧ 0 < ε ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < ρ x) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, boundaryDistance x < ε →
          boundaryDistance x ≤ ρ x ∧ ρ x ≤ 2 * boundaryDistance x) ∧
        MeasureTheory.IntegrableOn (fun x => A * ρ x ^ (-r)) (Set.Ioo (0 : ℝ) 1) ∧
        (1 - r) * (∫ x in Set.Ioo (0 : ℝ) 1, A * ρ x ^ (-r)) < 1 := by
  have hA0 : 0 < A := by linarith
  have hr2 : 0 < 1 - r := by linarith
  obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 < e ∧ e ^ (1 - r) = 1 / (8 * A) := by
    refine ⟨(1 / (8 * A)) ^ (1 - r)⁻¹, by positivity, ?_⟩
    exact Real.rpow_inv_rpow (by positivity) hr2.ne'
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 < K ∧ K ^ (-r) = 1 / (4 * A) := by
    refine ⟨(1 / (4 * A)) ^ (-r)⁻¹, by positivity, ?_⟩
    exact Real.rpow_inv_rpow (by positivity) (by linarith)
  have hbm : Measurable boundaryDistance :=
    measurable_id.min (measurable_const.sub measurable_id)
  have hbpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < boundaryDistance x := fun x hx =>
    lt_min hx.1 (by linarith [hx.2])
  obtain ⟨hgi, hgv⟩ := mo287905_strip r e hr1 he0
  set g : ℝ → ℝ := Set.indicator (Set.Ioo (0 : ℝ) e) (fun x : ℝ => x ^ (-r)) with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x =>
    Set.indicator_nonneg (fun y hy => Real.rpow_nonneg hy.1.le _) x
  have hgi2 : MeasureTheory.Integrable (fun x => g (1 - x)) MeasureTheory.volume :=
    hgi.comp_sub_left 1
  have hgv2 : (∫ x : ℝ, g (1 - x)) = e ^ (1 - r) / (1 - r) := by
    rw [MeasureTheory.integral_sub_left_eq_self g MeasureTheory.volume 1, hgv]
  let ρ : ℝ → ℝ := fun x => if boundaryDistance x < e then boundaryDistance x else K
  have hρm : Measurable ρ :=
    Measurable.ite (measurableSet_lt hbm measurable_const) hbm measurable_const
  have hρpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < ρ x := by
    intro x hx
    by_cases h : boundaryDistance x < e
    · simpa only [ρ, if_pos h] using hbpos x hx
    · simpa only [ρ, if_neg h] using hK0
  have hle : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      A * ρ x ^ (-r) ≤ A * (g x + g (1 - x) + 1 / (4 * A)) := by
    intro x hx
    refine mul_le_mul_of_nonneg_left ?_ hA0.le
    have hk : (0 : ℝ) ≤ 1 / (4 * A) := by positivity
    have ha := hg0 x
    have hb := hg0 (1 - x)
    by_cases h : boundaryDistance x < e
    · simp only [ρ, if_pos h]
      rcases min_choice x (1 - x) with h2 | h2
      · have h3 : boundaryDistance x = x := h2
        rw [h3] at h ⊢
        have h4 : g x = x ^ (-r) := Set.indicator_of_mem (show x ∈ Set.Ioo 0 e from ⟨hx.1, h⟩) _
        linarith
      · have h3 : boundaryDistance x = 1 - x := h2
        rw [h3] at h ⊢
        have h4 : g (1 - x) = (1 - x) ^ (-r) :=
          Set.indicator_of_mem (show 1 - x ∈ Set.Ioo 0 e from ⟨by linarith [hx.2], h⟩) _
        linarith
    · simp only [ρ, if_neg h, hK]
      linarith
  have hsum : MeasureTheory.Integrable (fun x => g x + g (1 - x)) MeasureTheory.volume :=
    hgi.add hgi2
  have hci : MeasureTheory.IntegrableOn (fun _ : ℝ => 1 / (4 * A)) (Set.Ioo (0 : ℝ) 1)
      MeasureTheory.volume :=
    MeasureTheory.integrableOn_const measure_Ioo_lt_top.ne enorm_ne_top
  have hGi : MeasureTheory.IntegrableOn (fun x => A * (g x + g (1 - x) + 1 / (4 * A)))
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume :=
    (hsum.integrableOn.add hci).const_mul A
  have hfi : MeasureTheory.IntegrableOn (fun x => A * ρ x ^ (-r)) (Set.Ioo (0 : ℝ) 1)
      MeasureTheory.volume := by
    refine MeasureTheory.Integrable.mono' hGi
      ((hρm.pow_const (-r)).const_mul A).aestronglyMeasurable ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).2
      (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hA0.le (Real.rpow_nonneg (hρpos x hx).le _))]
    exact hle x hx
  refine ⟨ρ, e, hρm, he0, hρpos, ?_, hfi, ?_⟩
  · intro x hx h
    have h1 := hbpos x hx
    simp only [ρ, if_pos h]
    exact ⟨le_refl _, by linarith⟩
  · have h1 : (∫ x in Set.Ioo (0 : ℝ) 1, A * ρ x ^ (-r)) ≤
        ∫ x in Set.Ioo (0 : ℝ) 1, A * (g x + g (1 - x) + 1 / (4 * A)) :=
      MeasureTheory.setIntegral_mono_on hfi hGi measurableSet_Ioo hle
    have h2 : (∫ x in Set.Ioo (0 : ℝ) 1, (g x + g (1 - x))) ≤ 2 * (e ^ (1 - r) / (1 - r)) := by
      refine (MeasureTheory.setIntegral_le_integral hsum
        (Filter.Eventually.of_forall fun x => add_nonneg (hg0 x) (hg0 (1 - x)))).trans ?_
      rw [MeasureTheory.integral_add hgi hgi2, hgv, hgv2]
      linarith
    have h3 : (∫ x in Set.Ioo (0 : ℝ) 1, A * (g x + g (1 - x) + 1 / (4 * A)))
        = A * ((∫ x in Set.Ioo (0 : ℝ) 1, (g x + g (1 - x))) + 1 / (4 * A)) := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hsum.integrableOn hci,
        MeasureTheory.setIntegral_const]
      simp
    rw [h3] at h1
    rw [he] at h2
    have h4 : (∫ x in Set.Ioo (0 : ℝ) 1, A * ρ x ^ (-r)) ≤
        A * (2 * (1 / (8 * A) / (1 - r)) + 1 / (4 * A)) :=
      h1.trans (mul_le_mul_of_nonneg_left (by linarith) hA0.le)
    have h5 : (1 - r) * (A * (2 * (1 / (8 * A) / (1 - r)) + 1 / (4 * A))) = 1 / 4 + (1 - r) / 4 := by
      field_simp
      ring
    have h6 := mul_le_mul_of_nonneg_left h4 hr2.le
    rw [h5] at h6
    linarith

end Mo287905Corrected

open OMA.S_mo_287905 Mo287905Corrected Set MeasureTheory MeasureTheory.Measure Filter Topology InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_287905.main := by
  intro M
  have hM := abs_nonneg M
  have hA : 1 ≤ |(|M| + 1)| ^ 2 := by
    rw [sq_abs]
    nlinarith
  refine ⟨fun _ => |M| + 1, 2 * |(|M| + 1)| ^ 2, mo287905_harmonic _ _, ?_, ?_, ?_⟩
  · rw [sq_abs]
    nlinarith [le_abs_self M]
  · refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with e he
    exact (mo287905_boundary_integral _ e he.1 he.2).symm
  · intro r hr0 hr1
    exact mo287905_weight _ r hA hr0 hr1
