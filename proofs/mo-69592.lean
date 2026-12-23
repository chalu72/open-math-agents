import OMAStatements.S_mo_69592

import Mathlib

/-!
# MathOverflow 69592 with R a rational function

Write S_m = 1 + T + … + T^m. The ball pℤ_p is the kernel of reduction mod p, so it has measure 1/p, and by uniqueness of
Haar measure ∫ over pℤ_p of g equals (1/p)∫ g(px). Splitting ℤ_p into this ball and the units gives
∫ ‖x‖^m dμ = p^m / S_m(p). For f = Σ a_m T^m take Q = ∏ S_m and P = Σ a_m T^m ∏_{j ≠ m} S_j; then P/Q is the integral at
every prime and P(1)/Q(1) = Σ a_m/(m+1) = (1/2)∫_{-1}^{1} f(|x|) dx. For the second part, for odd p one of x − 1, x + 1 is
a unit, so ‖x² − 1‖ = ‖x − 1‖ + ‖x + 1‖ − 1, and translation invariance gives 2p/(p+1) − 1 = (p−1)/(p+1).
-/

namespace Mo69592Corrected
open OMA.S_mo_69592 MeasureTheory

/-- Multiplication by `p` as an additive endomorphism of the `p`-adic integers. -/
noncomputable def mulP (p : ℕ) [Fact p.Prime] : ℤ_[p] →+ ℤ_[p] :=
  AddMonoidHom.mulLeft (p : ℤ_[p])

lemma mulP_apply (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : mulP p x = (p : ℤ_[p]) * x := rfl

lemma p_ne (p : ℕ) [hp : Fact p.Prime] : (p : ℤ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr hp.out.ne_zero

lemma mulP_range (p : ℕ) [Fact p.Prime] :
    Set.range (mulP p) = {x : ℤ_[p] | ‖x‖ < 1} := by
  ext x
  rw [Set.mem_ofPred_eq, PadicInt.norm_lt_one_iff_dvd]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩

lemma ball_meas (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    MeasurableSet {x : ℤ_[p] | ‖x‖ < 1} :=
  (isOpen_lt continuous_norm continuous_const).measurableSet

lemma mulP_emb (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    MeasurableEmbedding (mulP p) := by
  have hc : Continuous (mulP p) := continuous_const.mul continuous_id
  exact (hc.isClosedEmbedding (mul_right_injective₀ (p_ne p))).measurableEmbedding

/-- The open unit ball has measure `1/p`. -/
lemma ball_measure (p : ℕ) [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : MeasureTheory.Measure ℤ_[p]) [μ.IsAddHaarMeasure] [MeasureTheory.IsProbabilityMeasure μ] :
    μ.real {x : ℤ_[p] | ‖x‖ < 1} = (p : ℝ)⁻¹ := by
  let φ : ℤ_[p] →+ ZMod p := (PadicInt.toZMod : ℤ_[p] →+* ZMod p).toAddMonoidHom
  have hs : Function.Surjective φ := ZMod.ringHom_surjective (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  have hk : (φ.ker : Set ℤ_[p]) = {x : ℤ_[p] | ‖x‖ < 1} := by
    ext x
    have h : x ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) ↔ ‖x‖ < 1 := by
      rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    exact h
  have hi : φ.ker.index = p := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hs]
    simp
  have : φ.ker.FiniteIndex := ⟨by rw [hi]; exact hp.out.ne_zero⟩
  have h := AddSubgroup.index_mul_measure φ.ker (by rw [hk]; exact ball_meas p) μ
  rw [hi, hk, MeasureTheory.measure_univ] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at h2
  exact eq_inv_of_mul_eq_one_right h2

/-- Scaling: integration over the open unit ball. -/
lemma ball_integral (p : ℕ) [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : MeasureTheory.Measure ℤ_[p]) [μ.IsAddHaarMeasure] [MeasureTheory.IsProbabilityMeasure μ]
    (g : ℤ_[p] → ℝ) :
    ∫ x in {x : ℤ_[p] | ‖x‖ < 1}, g x ∂μ = (p : ℝ)⁻¹ * ∫ x, g ((p : ℤ_[p]) * x) ∂μ := by
  have he := mulP_emb p
  have h1 : (μ.comap (mulP p)).IsAddLeftInvariant :=
    MeasureTheory.Measure.IsAddLeftInvariant.comap μ he
  have h2 : MeasureTheory.IsFiniteMeasure (μ.comap (mulP p)) := ⟨by
    rw [he.comap_apply]; exact MeasureTheory.measure_lt_top _ _⟩
  have h3 := MeasureTheory.Measure.isAddInvariant_eq_smul_of_compactSpace (μ.comap (mulP p)) μ
  set c := MeasureTheory.Measure.addHaarScalarFactor (μ.comap (mulP p)) μ
  have h4 : (c : ℝ) = (p : ℝ)⁻¹ := by
    rw [← ball_measure p μ, ← mulP_range p, ← Set.image_univ, MeasureTheory.measureReal_def,
      ← he.comap_apply, h3]
    simp
  rw [← mulP_range p, ← he.map_comap, he.integral_map, h3, MeasureTheory.integral_smul_nnreal_measure,
    NNReal.smul_def, h4]
  rfl

lemma cont_integrable (p : ℕ) [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : MeasureTheory.Measure ℤ_[p]) [MeasureTheory.IsProbabilityMeasure μ]
    (g : ℤ_[p] → ℝ) (hg : Continuous g) : MeasureTheory.Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-- The moments of the `p`-adic norm. -/
lemma padic_moment (p : ℕ) [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : MeasureTheory.Measure ℤ_[p]) [μ.IsAddHaarMeasure] [MeasureTheory.IsProbabilityMeasure μ]
    (m : ℕ) :
    ∫ x : ℤ_[p], ‖x‖ ^ m ∂μ = (p : ℝ) ^ m / ∑ i ∈ Finset.range (m + 1), (p : ℝ) ^ i := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hint := cont_integrable p μ (fun x => ‖x‖ ^ m) (continuous_norm.pow m)
  have h1 := MeasureTheory.integral_add_compl (ball_meas p) hint
  have h2 : ∫ x in {x : ℤ_[p] | ‖x‖ < 1}ᶜ, ‖x‖ ^ m ∂μ = 1 - (p : ℝ)⁻¹ := by
    have h3 : ∫ x in {x : ℤ_[p] | ‖x‖ < 1}ᶜ, ‖x‖ ^ m ∂μ
        = ∫ x in {x : ℤ_[p] | ‖x‖ < 1}ᶜ, (1 : ℝ) ∂μ := by
      refine MeasureTheory.setIntegral_congr_fun (ball_meas p).compl ?_
      intro x hx
      have hx' : ‖x‖ = 1 := le_antisymm (PadicInt.norm_le_one x) (not_lt.mp hx)
      simp only [hx', one_pow]
    rw [h3, MeasureTheory.setIntegral_const, MeasureTheory.probReal_compl_eq_one_sub (ball_meas p),
      ball_measure p μ, smul_eq_mul, mul_one]
  rw [h2, ball_integral p μ] at h1
  have h4 : ∀ x : ℤ_[p], ‖(p : ℤ_[p]) * x‖ ^ m = ((p : ℝ)⁻¹) ^ m * ‖x‖ ^ m := by
    intro x
    rw [_root_.norm_mul, PadicInt.norm_p, mul_pow]
  simp only [h4] at h1
  rw [MeasureTheory.integral_const_mul] at h1
  set I := ∫ x : ℤ_[p], ‖x‖ ^ m ∂μ
  have hS : (∑ i ∈ Finset.range (m + 1), (p : ℝ) ^ i) * ((p : ℝ) - 1) = (p : ℝ) ^ (m + 1) - 1 :=
    geom_sum_mul _ _
  have hSpos : 0 < ∑ i ∈ Finset.range (m + 1), (p : ℝ) ^ i :=
    Finset.sum_pos (fun i _ => pow_pos hp0 i) ⟨0, by simp⟩
  set S := ∑ i ∈ Finset.range (m + 1), (p : ℝ) ^ i
  rw [eq_div_iff hSpos.ne']
  have hpm : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp0 m
  have h5 : I * ((p : ℝ) ^ (m + 1) - 1) = (p : ℝ) ^ m * ((p : ℝ) - 1) := by
    rw [inv_pow] at h1
    field_simp at h1
    rw [pow_succ]
    linear_combination -h1
  have h6 : ((p : ℝ) - 1) ≠ 0 := by linarith
  apply mul_right_cancel₀ h6
  rw [mul_assoc, hS, h5]

/-- For odd `p` at least one of `x - 1`, `x + 1` is a unit. -/
lemma norm_sq_sub_one (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (x : ℤ_[p]) :
    ‖x ^ 2 - 1‖ = ‖x - 1‖ + ‖x + 1‖ - 1 := by
  have h0 : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
  rw [h0, _root_.norm_mul]
  have h : ‖x - 1‖ = 1 ∨ ‖x + 1‖ = 1 := by
    by_contra hcon
    rw [not_or] at hcon
    have h1 : ‖-(x - 1)‖ < 1 := by
      rw [norm_neg]
      exact lt_of_le_of_ne (PadicInt.norm_le_one _) hcon.1
    have h2 : ‖x + 1‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hcon.2
    have h3 := PadicInt.norm_lt_one_add h1 h2
    have h4 : -(x - 1) + (x + 1) = ((2 : ℕ) : ℤ_[p]) := by push_cast; ring
    rw [h4, PadicInt.norm_natCast_lt_one_iff] at h3
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h3)
  rcases h with h | h <;> rw [h] <;> ring

lemma second_integral (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (μ : MeasureTheory.Measure ℤ_[p]) [μ.IsAddHaarMeasure]
    [MeasureTheory.IsProbabilityMeasure μ] :
    ∫ x : ℤ_[p], ‖x ^ 2 - 1‖ ∂μ = ((p : ℝ) - 1) / ((p : ℝ) + 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hm := padic_moment p μ 1
  simp only [pow_one] at hm
  have hS : ∑ i ∈ Finset.range (1 + 1), (p : ℝ) ^ i = (p : ℝ) + 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  rw [hS] at hm
  have i1 := cont_integrable p μ (fun x => ‖x - 1‖) (continuous_id.sub continuous_const).norm
  have i2 := cont_integrable p μ (fun x => ‖x + 1‖) (continuous_id.add continuous_const).norm
  have e1 : ∫ x : ℤ_[p], ‖x - 1‖ ∂μ = ∫ x : ℤ_[p], ‖x‖ ∂μ :=
    MeasureTheory.integral_sub_right_eq_self (fun x : ℤ_[p] => ‖x‖) 1
  have e2 : ∫ x : ℤ_[p], ‖x + 1‖ ∂μ = ∫ x : ℤ_[p], ‖x‖ ∂μ :=
    MeasureTheory.integral_add_right_eq_self (fun x : ℤ_[p] => ‖x‖) 1
  simp only [norm_sq_sub_one p hp2]
  have i3 := cont_integrable p μ (fun x => ‖x - 1‖ + ‖x + 1‖)
    ((continuous_id.sub continuous_const).norm.add (continuous_id.add continuous_const).norm)
  rw [MeasureTheory.integral_sub i3 (MeasureTheory.integrable_const _),
    MeasureTheory.integral_add i1 i2, e1, e2, hm, MeasureTheory.integral_const,
    MeasureTheory.probReal_univ, one_smul]
  field_simp
  ring

/-- `S_m = 1 + X + ... + X^m`. -/
noncomputable def geoS (m : ℕ) : Polynomial ℤ := ∑ i ∈ Finset.range (m + 1), Polynomial.X ^ i

lemma geoS_aeval (m : ℕ) (t : ℝ) :
    Polynomial.aeval t (geoS m) = ∑ i ∈ Finset.range (m + 1), t ^ i := by
  simp only [geoS, map_sum, map_pow, Polynomial.aeval_X]

lemma geoS_pos (m : ℕ) (t : ℝ) (ht : 0 < t) : 0 < Polynomial.aeval t (geoS m) := by
  rw [geoS_aeval]
  exact Finset.sum_pos (fun i _ => pow_pos ht i) ⟨0, by simp⟩

noncomputable def denQ (f : Polynomial ℤ) : Polynomial ℤ :=
  ∏ m ∈ Finset.range (f.natDegree + 1), geoS m

noncomputable def numP (f : Polynomial ℤ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (f.natDegree + 1), Polynomial.C (f.coeff m) * Polynomial.X ^ m *
    ∏ j ∈ (Finset.range (f.natDegree + 1)).erase m, geoS j

lemma denQ_pos (f : Polynomial ℤ) (t : ℝ) (ht : 0 < t) : 0 < Polynomial.aeval t (denQ f) := by
  rw [denQ, map_prod]
  exact Finset.prod_pos (fun m _ => geoS_pos m t ht)

lemma ratio_eq (f : Polynomial ℤ) (t : ℝ) (ht : 0 < t) :
    Polynomial.aeval t (numP f) / Polynomial.aeval t (denQ f) =
      ∑ m ∈ Finset.range (f.natDegree + 1),
        (f.coeff m : ℝ) * (t ^ m / ∑ i ∈ Finset.range (m + 1), t ^ i) := by
  rw [div_eq_iff (denQ_pos f t ht).ne', numP, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have h1 : Polynomial.aeval t (denQ f) = Polynomial.aeval t (geoS m) *
      Polynomial.aeval t (∏ j ∈ (Finset.range (f.natDegree + 1)).erase m, geoS j) := by
    rw [denQ, ← Finset.mul_prod_erase _ _ hm, map_mul]
  have h2 := (geoS_pos m t ht).ne'
  rw [h1, ← geoS_aeval, map_mul, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  simp only [algebraMap_int_eq, eq_intCast]
  field_simp

lemma aeval_expand (f : Polynomial ℤ) (t : ℝ) : Polynomial.aeval t f =
    ∑ m ∈ Finset.range (f.natDegree + 1), (f.coeff m : ℝ) * t ^ m := by
  rw [Polynomial.aeval_eq_sum_range]
  exact Finset.sum_congr rfl (fun m _ => zsmul_eq_mul _ _)

lemma padic_poly (f : Polynomial ℤ) (p : ℕ) [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (μ : MeasureTheory.Measure ℤ_[p]) [μ.IsAddHaarMeasure]
    [MeasureTheory.IsProbabilityMeasure μ] :
    ∫ x : ℤ_[p], Polynomial.aeval ‖x‖ f ∂μ =
      Polynomial.aeval (p : ℝ) (numP f) / Polynomial.aeval (p : ℝ) (denQ f) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [ratio_eq f p hp0]
  simp only [aeval_expand f]
  have hi : ∀ m ∈ Finset.range (f.natDegree + 1),
      MeasureTheory.Integrable (fun x : ℤ_[p] => (f.coeff m : ℝ) * ‖x‖ ^ m) μ :=
    fun m _ => cont_integrable p μ _ (continuous_const.mul (continuous_norm.pow m))
  rw [MeasureTheory.integral_finsetSum _ hi]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [MeasureTheory.integral_const_mul, padic_moment p μ m]

lemma abs_moment (m : ℕ) : ∫ x in (-1 : ℝ)..(1 : ℝ), |x| ^ m = 2 / ((m : ℝ) + 1) := by
  have hc : Continuous (fun x : ℝ => |x| ^ m) := continuous_abs.pow m
  have h1 : ∫ x in (0 : ℝ)..(1 : ℝ), |x| ^ m = 1 / ((m : ℝ) + 1) := by
    have h : ∫ x in (0 : ℝ)..(1 : ℝ), |x| ^ m = ∫ x in (0 : ℝ)..(1 : ℝ), x ^ m := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le zero_le_one] at hx
      simp only [abs_of_nonneg hx.1]
    rw [h, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
  have h2 : ∫ x in (-1 : ℝ)..(0 : ℝ), |x| ^ m = 1 / ((m : ℝ) + 1) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (fun x : ℝ => |x| ^ m)
    simp only [abs_neg, neg_zero] at h
    rw [← h, h1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1), h1, h2]
  ring

lemma arch_poly (f : Polynomial ℤ) :
    (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..(1 : ℝ), Polynomial.aeval |x| f =
      Polynomial.aeval (1 : ℝ) (numP f) / Polynomial.aeval (1 : ℝ) (denQ f) := by
  rw [ratio_eq f 1 one_pos]
  simp only [aeval_expand f]
  have hi : ∀ m ∈ Finset.range (f.natDegree + 1), IntervalIntegrable
      (fun x : ℝ => (f.coeff m : ℝ) * |x| ^ m) MeasureTheory.volume (-1) 1 :=
    fun m _ => (continuous_const.mul (continuous_abs.pow m)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hi, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [intervalIntegral.integral_const_mul, abs_moment m]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  ring

lemma ratio_tendsto (P Q : Polynomial ℤ) (h : Polynomial.aeval (1 : ℝ) Q ≠ 0) :
    Filter.Tendsto (fun t : ℝ => Polynomial.aeval t P / Polynomial.aeval t Q) (nhds 1)
      (nhds (Polynomial.aeval (1 : ℝ) P / Polynomial.aeval (1 : ℝ) Q)) :=
  Filter.Tendsto.div (Polynomial.continuous_aeval P).continuousAt.tendsto
    (Polynomial.continuous_aeval Q).continuousAt.tendsto h

lemma arch_second : (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..(1 : ℝ), |x ^ 2 - 1| = 2 / 3 := by
  have h : ∫ x in (-1 : ℝ)..(1 : ℝ), |x ^ 2 - 1| = ∫ x in (-1 : ℝ)..(1 : ℝ), (1 - x ^ 2) := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have h1 : x ^ 2 - 1 ≤ 0 := by nlinarith [hx.1, hx.2]
    simp only [abs_of_nonpos h1, neg_sub]
  rw [h, intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((continuous_pow 2).intervalIntegrable _ _), integral_pow, intervalIntegral.integral_const]
  norm_num

lemma second_tendsto :
    Filter.Tendsto (fun t : ℝ => (t - 1) / (t + 1)) (nhds 1) (nhds 0) := by
  have h : ContinuousAt (fun t : ℝ => (t - 1) / (t + 1)) 1 :=
    (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const)
      (by norm_num)
  have h2 := h.tendsto
  simp only [sub_self, zero_div] at h2
  exact h2

end Mo69592Corrected

open OMA.S_mo_69592 Mo69592Corrected MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_69592.main := by
  refine ⟨fun f => ?_, ?_, second_tendsto, arch_second, by norm_num⟩
  · have hQ : Polynomial.aeval (1 : ℝ) (denQ f) ≠ 0 := (denQ_pos f 1 one_pos).ne'
    refine ⟨fun t : ℝ => Polynomial.aeval t (numP f) / Polynomial.aeval t (denQ f),
      ⟨numP f, denQ f, hQ, rfl⟩, ?_, ?_⟩
    · intro p _ _ _ μ _ _
      exact padic_poly f p μ
    · rw [arch_poly f]
      exact ratio_tendsto (numP f) (denQ f) hQ
  · intro p _ hp2 _ _ μ _ _
    exact second_integral p hp2 μ
