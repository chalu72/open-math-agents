import OMAStatements.S_mo_257332

import Mathlib

/-!
# Monotone functions: non-measurability and the growth criterion for finite expectation

The criterion is from a comment by ckpxgfnksd-max in issue 235778.
Sufficiency: integrate the bound T(x) ≤ C (1 + Σ x_i).
Necessity: if no constant works, choose x_k with T(x_k) > 2^(k+1) (1 + t_k), t_k = Σ_i (x_k)_i, and let d_k be the
diagonal point with all coordinates t_k, so T(d_k) ≥ T(x_k). The measure with atoms of weight
2^-(k+1) / (1 + t_k) at d_k and the remaining mass at 0 is a probability measure with first moments at most 1,
and every atom contributes at least 1 to the integral of T.
First part: for S ⊆ [0, ∞) the indicator of {1/(1+x₀) < x₁} ∪ {1/(1+x₀) = x₁, x₀ ∈ S} is monotone, and
composing with the curve s ↦ (s, 1/(1+s)) gives the indicator of S; not every S is Borel, by cardinality.
-/

namespace Mo257332Corrected
open OMA.S_mo_257332

-- MODULE 1: a monotone function on the quarter plane that is not Borel measurable
theorem p456_mono (S : Set NNReal) : Monotone (Set.indicator
    {x : Fin 2 → NNReal | (1 + x 0)⁻¹ < x 1 ∨ ((1 + x 0)⁻¹ = x 1 ∧ x 0 ∈ S)} (fun _ => (1 : NNReal))) := by
  intro x y hxy
  by_cases hx : x ∈ {x : Fin 2 → NNReal | (1 + x 0)⁻¹ < x 1 ∨ ((1 + x 0)⁻¹ = x 1 ∧ x 0 ∈ S)}
  · have hy : y ∈ {x : Fin 2 → NNReal | (1 + x 0)⁻¹ < x 1 ∨ ((1 + x 0)⁻¹ = x 1 ∧ x 0 ∈ S)} := by
      have h0 : x 0 ≤ y 0 := hxy 0
      have h1 : x 1 ≤ y 1 := hxy 1
      have hpos : (0 : NNReal) < 1 + x 0 := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right zero_le)
      have hinv : (1 + y 0)⁻¹ ≤ (1 + x 0)⁻¹ := inv_anti₀ hpos (add_le_add_right h0 1)
      rcases hx with hx | ⟨hx1, hx2⟩
      · exact Or.inl (lt_of_le_of_lt hinv (lt_of_lt_of_le hx h1))
      · have h2 : (1 + x 0)⁻¹ ≤ y 1 := hx1 ▸ h1
        rcases lt_or_eq_of_le (le_trans hinv h2) with h | h
        · exact Or.inl h
        · refine Or.inr ⟨h, ?_⟩
          have he : (1 + x 0)⁻¹ = (1 + y 0)⁻¹ := le_antisymm (h ▸ h2) hinv
          have h3 : 1 + x 0 = 1 + y 0 := inv_injective he
          have h4 : x 0 = y 0 := add_left_cancel h3
          rw [← h4]
          exact hx2
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hx]
    exact zero_le

theorem p456_gmeas : Measurable (fun s : NNReal => (fun i : Fin 2 => if i = 0 then s else (1 + s)⁻¹)) := by
  refine measurable_pi_iff.mpr (fun i => ?_)
  by_cases h : i = 0
  · simp only [if_pos h]
    exact measurable_id
  · simp only [if_neg h]
    exact (measurable_const.add measurable_id).inv

theorem p456_allmeas (h : ∀ (n : ℕ) (T : (Fin n → NNReal) → NNReal), Monotone T → Measurable T) (S : Set NNReal) :
    MeasurableSet S := by
  have hT := h 2 _ (p456_mono S)
  have h1 := (hT.comp p456_gmeas) (measurableSet_singleton (1 : NNReal))
  have h2 : S = (Set.indicator {x : Fin 2 → NNReal | (1 + x 0)⁻¹ < x 1 ∨ ((1 + x 0)⁻¹ = x 1 ∧ x 0 ∈ S)}
      (fun _ => (1 : NNReal)) ∘ (fun s : NNReal => (fun i : Fin 2 => if i = 0 then s else (1 + s)⁻¹))) ⁻¹' {1} := by
    ext s
    rw [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff]
    constructor
    · intro hs
      have hin : (fun i : Fin 2 => if i = 0 then s else (1 + s)⁻¹) ∈
          {x : Fin 2 → NNReal | (1 + x 0)⁻¹ < x 1 ∨ ((1 + x 0)⁻¹ = x 1 ∧ x 0 ∈ S)} := Or.inr ⟨rfl, hs⟩
      exact Set.indicator_of_mem hin _
    · intro hs
      by_contra hns
      have hnot : (fun i : Fin 2 => if i = 0 then s else (1 + s)⁻¹) ∉
          {x : Fin 2 → NNReal | (1 + x 0)⁻¹ < x 1 ∨ ((1 + x 0)⁻¹ = x 1 ∧ x 0 ∈ S)} := by
        rintro (h3 | ⟨_, h3⟩)
        · exact lt_irrefl _ h3
        · exact hns h3
      rw [Set.indicator_of_notMem hnot] at hs
      exact zero_ne_one hs
  rw [h2]
  exact h1

theorem p456_notall : ¬ ∀ S : Set NNReal, MeasurableSet S := by
  intro h
  obtain ⟨b, hbc, hb⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := NNReal)
  have h1 : Cardinal.mk {t : Set NNReal | @MeasurableSet NNReal (MeasurableSpace.generateFrom b) t} ≤ Cardinal.continuum :=
    MeasurableSpace.cardinal_measurableSet_le_continuum
      ((Cardinal.le_aleph0_iff_set_countable.mpr hbc).trans Cardinal.aleph0_le_continuum)
  have h2 : {t : Set NNReal | @MeasurableSet NNReal (MeasurableSpace.generateFrom b) t} = Set.univ := by
    refine Set.eq_univ_of_forall (fun t => ?_)
    show @MeasurableSet NNReal (MeasurableSpace.generateFrom b) t
    rw [← hb]
    exact h t
  have h3 : Cardinal.mk NNReal = Cardinal.continuum := Cardinal.mk_Ici_real 0
  rw [h2, Cardinal.mk_univ, Cardinal.mk_set, h3] at h1
  exact absurd h1 (not_le.mpr (Cardinal.cantor _))

theorem p456_claim1 : ¬ ∀ (n : ℕ) (T : (Fin n → NNReal) → NNReal), Monotone T → Measurable T :=
  fun h => p456_notall (p456_allmeas h)

-- MODULE 2: linear growth gives a finite integral
theorem p456_suff (n : ℕ) (T : (Fin n → NNReal) → NNReal) (C : NNReal) (hC : ∀ x, T x ≤ C * (1 + ∑ i, x i))
    (μ : MeasureTheory.Measure (Fin n → NNReal)) (hμ : MeasureTheory.IsProbabilityMeasure μ)
    (hm : ∀ i, ∫⁻ x, (x i : ENNReal) ∂μ ≠ ⊤) : ∫⁻ x, (T x : ENNReal) ∂μ ≠ ⊤ := by
  have hle : ∀ x : Fin n → NNReal, (T x : ENNReal) ≤ (C : ENNReal) * (1 + ∑ i, (x i : ENNReal)) := by
    intro x
    have h0 := ENNReal.coe_le_coe.mpr (hC x)
    rwa [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one, ENNReal.ofNNReal_finsetSum] at h0
  have hmeas : ∀ i : Fin n, Measurable (fun x : Fin n → NNReal => (x i : ENNReal)) :=
    fun i => (measurable_pi_apply i).coe_nnreal_ennreal
  have h1 : ∫⁻ x, (C : ENNReal) * (1 + ∑ i, (x i : ENNReal)) ∂μ = (C : ENNReal) * (1 + ∑ i, ∫⁻ x, (x i : ENNReal) ∂μ) := by
    rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.coe_ne_top,
      MeasureTheory.lintegral_add_left (f := fun _ => (1 : ENNReal)) measurable_const,
      MeasureTheory.lintegral_one, MeasureTheory.measure_univ,
      MeasureTheory.lintegral_finsetSum _ (fun i _ => hmeas i)]
  have h2 : ∫⁻ x, (T x : ENNReal) ∂μ ≤ (C : ENNReal) * (1 + ∑ i, ∫⁻ x, (x i : ENNReal) ∂μ) :=
    h1 ▸ MeasureTheory.lintegral_mono hle
  have h3 : (C : ENNReal) * (1 + ∑ i, ∫⁻ x, (x i : ENNReal) ∂μ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.mpr (fun i _ => hm i)⟩)
  exact ne_top_of_le_ne_top h3 h2

-- MODULE 3: a countable mixture of point masses, the remaining mass at the origin
noncomputable def p456_mu {n : ℕ} (d : ℕ → Fin n → NNReal) (w : ℕ → ENNReal) : MeasureTheory.Measure (Fin n → NNReal) :=
  MeasureTheory.Measure.sum (fun k => w k • MeasureTheory.Measure.dirac (d k)) +
    (1 - ∑' k, w k) • MeasureTheory.Measure.dirac 0

theorem p456_lint {n : ℕ} (d : ℕ → Fin n → NNReal) (w : ℕ → ENNReal) (f : (Fin n → NNReal) → ENNReal)
    (hf : Measurable f) : ∫⁻ x, f x ∂(p456_mu d w) = ∑' k, w k * f (d k) + (1 - ∑' k, w k) * f 0 := by
  unfold p456_mu
  simp only [MeasureTheory.lintegral_add_measure, MeasureTheory.lintegral_sum_measure,
    MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_dirac' _ hf, smul_eq_mul]

theorem p456_prob {n : ℕ} (d : ℕ → Fin n → NNReal) (w : ℕ → ENNReal) (hw : ∑' k, w k ≤ 1) :
    MeasureTheory.IsProbabilityMeasure (p456_mu d w) := by
  constructor
  have h := p456_lint d w (fun _ => 1) measurable_const
  rw [MeasureTheory.lintegral_one] at h
  rw [h]
  simp only [mul_one]
  exact add_tsub_cancel_of_le hw

-- MODULE 4: without linear growth there is a law with finite first moments and infinite integral of T
theorem p456_diag (n : ℕ) (T : (Fin n → NNReal) → NNReal) (hT : Monotone T)
    (hno : ¬ ∃ C : NNReal, ∀ x, T x ≤ C * (1 + ∑ i, x i)) :
    ∃ t : ℕ → NNReal, ∀ k, (2 : NNReal) ^ (k + 1) * (1 + t k) < T (fun _ => t k) := by
  have hex : ∀ k : ℕ, ∃ x : Fin n → NNReal, (2 : NNReal) ^ (k + 1) * (1 + ∑ i, x i) < T x := by
    intro k
    by_contra hk
    exact hno ⟨(2 : NNReal) ^ (k + 1), fun x => not_lt.mp (fun hx => hk ⟨x, hx⟩)⟩
  choose xs hxs using hex
  refine ⟨fun k => ∑ i, xs k i, fun k => lt_of_lt_of_le (hxs k) (hT ?_)⟩
  intro j
  exact Finset.single_le_sum (f := fun i => xs k i) (fun i _ => zero_le) (Finset.mem_univ j)

theorem p456_geo : ∑' k : ℕ, (2⁻¹ : ENNReal) ^ (k + 1) = 1 := by
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

theorem p456_blow (n : ℕ) (T : (Fin n → NNReal) → NNReal) (hTm : Measurable T) (t : ℕ → NNReal)
    (ht : ∀ k, (2 : NNReal) ^ (k + 1) * (1 + t k) < T (fun _ => t k)) :
    ∃ μ : MeasureTheory.Measure (Fin n → NNReal), MeasureTheory.IsProbabilityMeasure μ ∧
      (∀ i, ∫⁻ x, (x i : ENNReal) ∂μ ≠ ⊤) ∧ ∫⁻ x, (T x : ENNReal) ∂μ = ⊤ := by
  have ha0 : ∀ k, ((1 + t k : NNReal) : ENNReal) ≠ 0 := by
    intro k
    rw [ENNReal.coe_ne_zero]
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right zero_le))
  have ha1 : ∀ k, (1 : ENNReal) ≤ ((1 + t k : NNReal) : ENNReal) := by
    intro k
    rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
    exact le_add_of_nonneg_right zero_le
  have hat : ∀ k, ((t k : NNReal) : ENNReal) ≤ ((1 + t k : NNReal) : ENNReal) := by
    intro k
    rw [ENNReal.coe_le_coe]
    exact le_add_of_nonneg_left zero_le
  have hw1 : ∀ k, (2⁻¹ : ENNReal) ^ (k + 1) * ((1 + t k : NNReal) : ENNReal)⁻¹ ≤ (2⁻¹ : ENNReal) ^ (k + 1) :=
    fun k => mul_le_of_le_one_right' (ENNReal.inv_le_one.mpr (ha1 k))
  have hsum : ∑' k, (2⁻¹ : ENNReal) ^ (k + 1) * ((1 + t k : NNReal) : ENNReal)⁻¹ ≤ 1 :=
    le_of_le_of_eq (ENNReal.tsum_le_tsum hw1) p456_geo
  refine ⟨p456_mu (fun k => fun _ => t k) (fun k => (2⁻¹ : ENNReal) ^ (k + 1) * ((1 + t k : NNReal) : ENNReal)⁻¹),
    p456_prob _ _ hsum, ?_, ?_⟩
  · intro i
    rw [p456_lint _ _ (fun x => (x i : ENNReal)) (measurable_pi_apply i).coe_nnreal_ennreal]
    simp only [Pi.zero_apply, ENNReal.coe_zero, mul_zero, add_zero]
    refine ne_top_of_le_ne_top ENNReal.one_ne_top (le_of_le_of_eq (ENNReal.tsum_le_tsum (fun k => ?_)) p456_geo)
    rw [mul_assoc]
    refine mul_le_of_le_one_right' ?_
    calc ((1 + t k : NNReal) : ENNReal)⁻¹ * (t k : ENNReal)
        ≤ ((1 + t k : NNReal) : ENNReal)⁻¹ * ((1 + t k : NNReal) : ENNReal) := mul_le_mul' le_rfl (hat k)
      _ = 1 := ENNReal.inv_mul_cancel (ha0 k) ENNReal.coe_ne_top
  · rw [p456_lint _ _ (fun x => (T x : ENNReal)) hTm.coe_nnreal_ennreal]
    refine top_unique (le_trans ?_ le_self_add)
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (one_ne_zero : (1 : ENNReal) ≠ 0)]
    refine ENNReal.tsum_le_tsum (fun k => ?_)
    have h1 : ((2 : NNReal) ^ (k + 1) * (1 + t k) : NNReal) ≤ T (fun _ => t k) := le_of_lt (ht k)
    have h2 : (2 : ENNReal) ^ (k + 1) * ((1 + t k : NNReal) : ENNReal) ≤ (T (fun _ => t k) : ENNReal) := by
      have h3 := ENNReal.coe_le_coe.mpr h1
      rwa [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat] at h3
    have h4 : (2⁻¹ : ENNReal) ^ (k + 1) * ((1 + t k : NNReal) : ENNReal)⁻¹ *
        ((2 : ENNReal) ^ (k + 1) * ((1 + t k : NNReal) : ENNReal)) = 1 := by
      rw [mul_mul_mul_comm, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
      exact ENNReal.inv_mul_cancel (ha0 k) ENNReal.coe_ne_top
    calc (1 : ENNReal) = (2⁻¹ : ENNReal) ^ (k + 1) * ((1 + t k : NNReal) : ENNReal)⁻¹ *
          ((2 : ENNReal) ^ (k + 1) * ((1 + t k : NNReal) : ENNReal)) := h4.symm
      _ ≤ (2⁻¹ : ENNReal) ^ (k + 1) * ((1 + t k : NNReal) : ENNReal)⁻¹ * (T (fun _ => t k) : ENNReal) :=
        mul_le_mul' le_rfl h2

theorem p456_nec (n : ℕ) (T : (Fin n → NNReal) → NNReal) (hT : Monotone T) (hTm : Measurable T)
    (h : ∀ μ : MeasureTheory.Measure (Fin n → NNReal), MeasureTheory.IsProbabilityMeasure μ →
      (∀ i, ∫⁻ x, (x i : ENNReal) ∂μ ≠ ⊤) → ∫⁻ x, (T x : ENNReal) ∂μ ≠ ⊤) :
    ∃ C : NNReal, ∀ x, T x ≤ C * (1 + ∑ i, x i) := by
  by_contra hno
  obtain ⟨t, ht⟩ := p456_diag n T hT hno
  obtain ⟨μ, hμ, hm, htop⟩ := p456_blow n T hTm t ht
  exact h μ hμ hm htop

end Mo257332Corrected

open OMA.S_mo_257332 Mo257332Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_257332.main := by
  refine ⟨p456_claim1, ?_⟩
  intro n T hT hTm
  constructor
  · intro h
    exact p456_nec n T hT hTm h
  · rintro ⟨C, hC⟩ μ hμ hm
    exact p456_suff n T C hC μ hμ hm
