import OMAStatements.S_mo_296640

import Mathlib

/-!
# MathOverflow 296640: for n ≥ 2 a continuous density on the simplex with prescribed values at the face centroids exists

General lemma: on a compact metric space with a finite nonzero Borel measure without atoms, finitely many distinct
points c_i and values a_i ≥ 0, there is a continuous g ≥ 0 with integral 1 and g(c_i) = a_i: a Lagrange-type
interpolant G, cut off by max(0, 1 - k·D) with D the product of the distances to the points, plus a multiple of D.
The (n-1)-dimensional Hausdorff measure of the simplex is finite and nonzero (Lipschitz maps from and to regions
of R^(n-1)) and has no atoms for n ≥ 2; the centroids of different faces are different.
-/

namespace MO296640Corrected
open OMA.S_mo_296640 MeasureTheory

theorem p93_key {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    [MeasureTheory.NullSingletonClass μ]
    (hμ : μ Set.univ ≠ 0) {ι : Type*} [Fintype ι] (c : ι → X) (hc : Function.Injective c)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧ (∫ x, g x ∂μ) = 1 ∧ ∀ i, g (c i) = a i := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : X → ℝ, D = fun x => ∏ i, dist x (c i) := ⟨_, rfl⟩
  have hDc : Continuous D := by
    rw [hD]
    exact continuous_finsetProd _ (fun i _ => continuous_id.dist continuous_const)
  have hD0 : ∀ x, 0 ≤ D x := fun x => by
    rw [hD]
    exact Finset.prod_nonneg (fun i _ => dist_nonneg)
  have hDz : ∀ i, D (c i) = 0 := fun i => by
    rw [hD]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (dist_self _)
  have hDpos : ∀ x, x ∉ Set.range c → 0 < D x := by
    intro x hx
    rw [hD]
    apply Finset.prod_pos
    intro i _
    exact dist_pos.mpr (fun h => hx ⟨i, h.symm⟩)
  obtain ⟨G, hG⟩ : ∃ G : X → ℝ, G = fun x => ∑ i, a i *
      ∏ j ∈ Finset.univ.erase i, (dist x (c j) / dist (c i) (c j)) := ⟨_, rfl⟩
  have hGc : Continuous G := by
    rw [hG]
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul
      (continuous_finsetProd _ (fun j _ => (continuous_id.dist continuous_const).div_const _)))
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    rw [hG]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (ha i)
      (Finset.prod_nonneg (fun j _ => div_nonneg dist_nonneg dist_nonneg)))
  have hGv : ∀ i, G (c i) = a i := by
    intro i
    rw [hG]
    show ∑ k, a k * ∏ j ∈ Finset.univ.erase k, (dist (c i) (c j) / dist (c k) (c j)) = a i
    rw [Finset.sum_eq_single i]
    · rw [Finset.prod_eq_one, mul_one]
      intro j hj
      exact div_self (dist_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj) (hc h).symm))
    · intro k _ hk
      rw [Finset.prod_eq_zero (i := i) (Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ _⟩)
        (by rw [dist_self, zero_div]), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hint : ∀ h : X → ℝ, Continuous h → MeasureTheory.Integrable h μ := fun h hh =>
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → X → ℝ, F = fun (k : ℕ) x => G x * max 0 (1 - (k : ℝ) * D x) := ⟨_, rfl⟩
  have hFc : ∀ k, Continuous (F k) := fun k => by
    rw [hF]
    exact hGc.mul (continuous_const.max (continuous_const.sub (continuous_const.mul hDc)))
  have hae : ∀ᵐ x ∂μ, x ∉ Set.range c := (Set.finite_range c).countable.ae_notMem μ
  have hlim : Filter.Tendsto (fun k => ∫ x, F k x ∂μ) Filter.atTop (nhds (∫ _, (0:ℝ) ∂μ)) := by
    apply MeasureTheory.tendsto_integral_of_dominated_convergence G
    · exact fun k => (hFc k).aestronglyMeasurable
    · exact hint G hGc
    · intro k
      refine Filter.Eventually.of_forall (fun x => ?_)
      rw [hF]
      show ‖G x * max 0 (1 - (k : ℝ) * D x)‖ ≤ G x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG0 x) (le_max_left _ _))]
      have h1 : max 0 (1 - (k : ℝ) * D x) ≤ 1 :=
        max_le zero_le_one (by nlinarith [hD0 x, (Nat.cast_nonneg k : (0:ℝ) ≤ k)])
      nlinarith [hG0 x]
    · filter_upwards [hae] with x hx
      have hpos := hDpos x hx
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / D x)
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_ge_atTop N] with k hk
      have h3 : 1 ≤ (k : ℝ) * D x := by
        have h1 : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
        have h2 : 1 / D x < k := lt_of_lt_of_le hN h1
        rw [div_lt_iff₀ hpos] at h2
        exact h2.le
      rw [hF]
      show (0:ℝ) = G x * max 0 (1 - (k : ℝ) * D x)
      rw [max_eq_left (by linarith), mul_zero]
  rw [MeasureTheory.integral_zero] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  have hDint : 0 < ∫ x, D x ∂μ := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hD0 (hint D hDc)]
    have hsub : (Set.univ : Set X) ⊆ Set.range c ∪ Function.support D := by
      intro x _
      by_cases hx : x ∈ Set.range c
      · exact Or.inl hx
      · exact Or.inr (hDpos x hx).ne'
    have h1 : μ Set.univ ≤ μ (Set.range c) + μ (Function.support D) :=
      (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
    rw [(Set.finite_range c).measure_zero μ, zero_add] at h1
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hμ) h1
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (1 - ∫ x, F k x ∂μ) / ∫ x, D x ∂μ := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    exact div_nonneg (by linarith) hDint.le
  have hFk0 : ∀ x, 0 ≤ F k x := fun x => by
    rw [hF]
    exact mul_nonneg (hG0 x) (le_max_left _ _)
  refine ⟨fun x => F k x + κ * D x, (hFc k).add (continuous_const.mul hDc), ?_, ?_, ?_⟩
  · intro x
    exact add_nonneg (hFk0 x) (mul_nonneg hκ0 (hD0 x))
  · rw [MeasureTheory.integral_add (hint _ (hFc k)) ((hint _ hDc).const_mul κ),
      MeasureTheory.integral_const_mul, hκ]
    rw [div_mul_cancel₀ _ hDint.ne']
    ring
  · intro i
    show F k (c i) + κ * D (c i) = a i
    rw [hDz i, hF]
    show G (c i) * max 0 (1 - (k : ℝ) * D (c i)) + κ * 0 = a i
    rw [hDz i, hGv i, mul_zero, sub_zero, mul_zero, add_zero, max_eq_right zero_le_one, mul_one]

theorem p93_center_ne(n : ℕ) (I : Finset (Fin n)) (hI : I.Nonempty) (j : Fin n) :
    ((center n I hI : Δ n) : Fin n → ℝ) j ≠ 0 ↔ j ∈ I := by
  classical
  have hcard : (Fintype.card (↥I) : ℝ) ≠ 0 := by
    rw [Fintype.card_coe]
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hI)
  have h1 : ((center n I hI : Δ n) : Fin n → ℝ) j
      = (Finset.univ.filter (fun x : ↥I => x.val = j)).sum
          (fun _ => (Fintype.card (↥I) : ℝ)⁻¹) := by
    unfold center
    exact FunOnFinite.linearMap_apply_apply _ _ _ _ _
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  constructor
  · intro h
    have h2 : (Finset.univ.filter (fun x : ↥I => x.val = j)).card ≠ 0 := by
      intro h0
      rw [h0] at h
      exact h (by rw [Nat.cast_zero, zero_mul])
    obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp h2
    rw [← (Finset.mem_filter.mp hx).2]
    exact x.2
  · intro hj
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨⟨j, hj⟩, ?_⟩))
      (inv_ne_zero hcard)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

theorem p93_center_inj (n : ℕ) (I J : Finset (Fin n)) (hI : I.Nonempty) (hJ : J.Nonempty)
    (h : center n I hI = center n J hJ) : I = J := by
  ext j
  rw [← p93_center_ne n I hI j, ← p93_center_ne n J hJ j, h]

theorem p93_haus_pi (m : ℕ) :
    (MeasureTheory.Measure.hausdorffMeasure (m : ℝ) : MeasureTheory.Measure (Fin m → ℝ))
      = MeasureTheory.volume := by
  have h := MeasureTheory.hausdorffMeasure_pi_real (ι := Fin m)
  rwa [Fintype.card_fin] at h

theorem p93_fin (m : ℕ) :
    MeasureTheory.Measure.hausdorffMeasure (m : ℝ)
      (Set.univ : Set (stdSimplex ℝ (Fin (m + 1)))) < ⊤ := by
  have h1 := (isometry_subtype_coe (s := stdSimplex ℝ (Fin (m + 1)))).hausdorffMeasure_image
    (d := (m : ℝ)) (Or.inl (Nat.cast_nonneg m)) Set.univ
  rw [← h1, Set.image_univ, Subtype.range_coe]
  obtain ⟨φ, hφd⟩ : ∃ φ : (Fin m → ℝ) → (Fin (m + 1) → ℝ),
      φ = fun y => Fin.snoc (α := fun _ => ℝ) y (1 - ∑ i, y i) := ⟨_, rfl⟩
  have hφ : LipschitzWith ((m : NNReal) + 1) φ := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    have hd : (0:ℝ) ≤ dist y z := dist_nonneg
    have hm : (0:ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [hφd]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      rw [Real.dist_eq]
      have h2 : (1 - ∑ i, y i) - (1 - ∑ i, z i) = ∑ i, (z i - y i) := by
        rw [Finset.sum_sub_distrib]
        ring
      rw [h2]
      calc |∑ i, (z i - y i)| ≤ ∑ i, |z i - y i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, dist y z := Finset.sum_le_sum (fun i _ => by
            rw [← Real.dist_eq, dist_comm]
            exact dist_le_pi_dist y z i)
        _ = (m : ℝ) * dist y z := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := by
            push_cast
            nlinarith
    · simp only [Fin.snoc_castSucc]
      calc dist (y j) (z j) ≤ dist y z := dist_le_pi_dist y z j
        _ ≤ _ := by
            push_cast
            nlinarith
  have hsub : stdSimplex ℝ (Fin (m + 1)) ⊆ φ '' Set.Icc 0 1 := by
    intro x hx
    refine ⟨fun i => x (Fin.castSucc i), ⟨fun i => hx.1 _, fun i => ?_⟩, ?_⟩
    · have h3 := Finset.single_le_sum (f := x) (fun j _ => hx.1 j) (Finset.mem_univ (Fin.castSucc i))
      rw [hx.2] at h3
      exact h3
    · rw [hφd]
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
        have h4 := hx.2
        rw [Fin.sum_univ_castSucc] at h4
        linarith
      · simp only [Fin.snoc_castSucc]
  calc MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (stdSimplex ℝ (Fin (m + 1)))
      ≤ MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (φ '' Set.Icc 0 1) :=
        MeasureTheory.measure_mono hsub
    _ ≤ (((m : NNReal) + 1 : NNReal) : ENNReal) ^ (m : ℝ)
          * MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (Set.Icc (0 : Fin m → ℝ) 1) :=
        hφ.hausdorffMeasure_image_le (Nat.cast_nonneg m) _
    _ < ⊤ := by
        rw [p93_haus_pi m]
        exact ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg m) ENNReal.coe_ne_top)
          isCompact_Icc.measure_lt_top

theorem p93_pos (m : ℕ) (hm : 0 < m) :
    MeasureTheory.Measure.hausdorffMeasure (m : ℝ)
      (Set.univ : Set (stdSimplex ℝ (Fin (m + 1)))) ≠ 0 := by
  obtain ⟨π, hπd⟩ : ∃ π : stdSimplex ℝ (Fin (m + 1)) → (Fin m → ℝ),
      π = fun x i => x.val (Fin.castSucc i) := ⟨_, rfl⟩
  have hπ : LipschitzWith 1 π := by
    apply LipschitzWith.mk_one
    intro x y
    rw [dist_pi_le_iff dist_nonneg]
    intro i
    rw [hπd]
    exact dist_le_pi_dist x.val y.val (Fin.castSucc i)
  have h1 := hπ.hausdorffMeasure_image_le (Nat.cast_nonneg m) Set.univ
  have hm' : (0:ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsub : Set.pi Set.univ (fun _ : Fin m => Set.Ioo (0:ℝ) (1 / m)) ⊆ π '' Set.univ := by
    intro y hy
    have hy' : ∀ i, 0 < y i ∧ y i < 1 / m := fun i => hy i (Set.mem_univ i)
    have hsum : ∑ i, y i ≤ 1 := by
      calc ∑ i, y i ≤ ∑ _i : Fin m, (1 / (m : ℝ)) := Finset.sum_le_sum (fun i _ => (hy' i).2.le)
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_one_div_cancel hm'.ne'
    refine ⟨⟨Fin.snoc (α := fun _ => ℝ) y (1 - ∑ i, y i), ?_, ?_⟩, Set.mem_univ _, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
        linarith
      · simp only [Fin.snoc_castSucc]
        exact (hy' j).1.le
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      ring
    · rw [hπd]
      funext i
      simp only [Fin.snoc_castSucc]
  have hpos : 0 < MeasureTheory.volume
      (Set.pi Set.univ (fun _ : Fin m => Set.Ioo (0:ℝ) (1 / m))) := by
    refine (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).measure_pos
      MeasureTheory.volume ⟨fun _ => 1 / (2 * m), fun i _ => ⟨by positivity, ?_⟩⟩
    rw [div_lt_div_iff_of_pos_left one_pos (by positivity) hm']
    linarith
  rw [← p93_haus_pi m] at hpos
  have h2 := lt_of_lt_of_le hpos ((MeasureTheory.measure_mono hsub).trans h1)
  intro h0
  rw [h0, mul_zero] at h2
  exact lt_irrefl _ h2

theorem p93_ext (m : ℕ) (hm : 0 < m) (f : Finset (Fin (m + 1)) → ℝ) (hf : ∀ I, 0 ≤ f I) :
    HasExtension (m + 1) f := by
  classical
  have hvol : simplexVolume (m + 1) = (MeasureTheory.Measure.hausdorffMeasure (m : ℝ) :
      MeasureTheory.Measure (Δ (m + 1))) := by
    unfold simplexVolume
    rw [Nat.add_sub_cancel]
  have hfin : MeasureTheory.IsFiniteMeasure (simplexVolume (m + 1)) := ⟨by
    rw [hvol]
    exact p93_fin m⟩
  have hnull : MeasureTheory.NullSingletonClass (simplexVolume (m + 1)) := by
    rw [hvol]
    exact MeasureTheory.Measure.nullSingletonClass_hausdorff _ (Nat.cast_pos.mpr hm)
  have hne : simplexVolume (m + 1) Set.univ ≠ 0 := by
    rw [hvol]
    exact p93_pos m hm
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ := p93_key (simplexVolume (m + 1)) hne
    (fun I : {I : Finset (Fin (m + 1)) // I.Nonempty} => center (m + 1) I.1 I.2)
    (fun I J h => Subtype.ext (p93_center_inj _ _ _ I.2 J.2 h))
    (fun I => f I.1) (fun I => hf I.1)
  exact ⟨g, hg1, hg2, hg3, fun I hI => hg4 ⟨I, hI⟩⟩

end MO296640Corrected

open OMA.S_mo_296640 MO296640Corrected MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_296640.main := by
  intro n hn f hf
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact p93_ext m (by omega) f hf.1
