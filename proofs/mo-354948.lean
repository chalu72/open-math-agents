import OMAStatements.S_mo_354948

import Mathlib

/-!
# MathOverflow 354948 with smooth test functions: no weak solution with square-integrable derivatives

Suppose ut, ux in L²(μ) satisfy the weak identity for all smooth compactly supported φ with support in (0, 2) × ℝ.
Take φ_n = s ∘ g_n with s a smooth transition function and g_n(z) = n·z₁(1 − z₁) − 1 − z₂²/n². Then φ_n = 1 on the
rectangle carrying the forcing, the support of φ_n lies in (0, 1) × [−n², n²], and the derivative of φ_n lives where
0 ≤ g_n ≤ 1, i.e. within distance of order 1/n of z₁ ∈ {0, 1}. There the coefficient z₁²(z₁ − 1)²·exp(−z₂²) is of order
1/n², so |coeff · ∂φ_n| ≤ (C/n)·exp(−z₂²/2) for both partial derivatives. The identity gives
1/4 = ∫ forcing = −∫ coeff·(−ut ∂₁φ_n + ux ∂₂φ_n) ≤ (C/n)·∫(|ut| + |ux|)·exp(−z₂²/2) dμ, and the last integral is finite
by the Cauchy–Schwarz inequality. For large n this is a contradiction.
-/

namespace Mo354948Corrected
open OMA.S_mo_354948

theorem mo354948_coeff_pos : ∀ z ∈ Domain, 0 < coeff z := by
  intro z hz
  obtain ⟨⟨h0, -⟩, -⟩ := hz
  unfold coeff
  split_ifs with h
  · positivity
  · have h1 : z.1 ≠ 0 := h0.ne'
    have h2 : z.1 - 1 ≠ 0 := sub_ne_zero.mpr h
    positivity

theorem mo354948_dom_meas : MeasurableSet Domain :=
  measurableSet_Ioo.prod MeasurableSet.univ

theorem mo354948_coeff_meas : Measurable coeff := by
  unfold coeff
  exact (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const
    (by fun_prop)).mul (by fun_prop)

noncomputable def mo354948_h (z : ℝ × ℝ) : ℝ := Real.exp (-(z.2 ^ 2) / 2)

theorem mo354948_h_cont : Continuous mo354948_h := by
  unfold mo354948_h
  fun_prop

theorem mo354948_h_memLp :
    MeasureTheory.MemLp mo354948_h 2 (MeasureTheory.volume.restrict Domain) := by
  rw [MeasureTheory.memLp_two_iff_integrable_sq mo354948_h_cont.aestronglyMeasurable]
  have e : (fun z : ℝ × ℝ => mo354948_h z ^ 2) = fun z : ℝ × ℝ => Real.exp (-1 * z.2 ^ 2) := by
    funext z
    unfold mo354948_h
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hD : (MeasureTheory.volume.restrict Domain : MeasureTheory.Measure (ℝ × ℝ)) =
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioo 0 2)).prod
        (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
    unfold Domain
    rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict,
      MeasureTheory.Measure.restrict_univ]
  rw [e, hD]
  exact (integrable_exp_neg_mul_sq one_pos).comp_snd _

theorem mo354948_coeff_memLp :
    MeasureTheory.MemLp coeff 2 (MeasureTheory.volume.restrict Domain) := by
  refine MeasureTheory.MemLp.of_le_mul (c := 4) mo354948_h_memLp
    mo354948_coeff_meas.aestronglyMeasurable ?_
  refine MeasureTheory.ae_restrict_of_forall_mem mo354948_dom_meas (fun z hz => ?_)
  obtain ⟨⟨h0, h2⟩, -⟩ := hz
  have hc : 0 ≤ (if z.1 = 1 then (1 : ℝ) else z.1 ^ 2 * (z.1 - 1) ^ 2) ∧
      (if z.1 = 1 then (1 : ℝ) else z.1 ^ 2 * (z.1 - 1) ^ 2) ≤ 4 := by
    split_ifs with h
    · exact ⟨by norm_num, by norm_num⟩
    · refine ⟨by positivity, ?_⟩
      have a1 : z.1 ^ 2 ≤ 4 := by nlinarith
      have a2 : (z.1 - 1) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg z.1, sq_nonneg (z.1 - 1)]
  have he : Real.exp (-(z.2 ^ 2)) ≤ Real.exp (-(z.2 ^ 2) / 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg z.2])
  unfold coeff mo354948_h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc.1 (Real.exp_pos _).le),
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul hc.2 he (Real.exp_pos _).le (by norm_num)

theorem mo354948_rect_meas :
    MeasurableSet (Set.Ioo (1/4 : ℝ) (1/2) ×ˢ Set.Ioo (0 : ℝ) 1) :=
  measurableSet_Ioo.prod measurableSet_Ioo

theorem mo354948_rect_vol :
    (MeasureTheory.volume.restrict Domain) (Set.Ioo (1/4 : ℝ) (1/2) ×ˢ Set.Ioo (0 : ℝ) 1) =
      ENNReal.ofReal (1/4) := by
  have hsub : Set.Ioo (1/4 : ℝ) (1/2) ×ˢ Set.Ioo (0 : ℝ) 1 ⊆ Domain := by
    rintro z ⟨⟨a, b⟩, -⟩
    exact ⟨⟨by linarith, by linarith⟩, Set.mem_univ _⟩
  rw [MeasureTheory.Measure.restrict_apply mo354948_rect_meas, Set.inter_eq_left.mpr hsub,
    MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Ioo,
    Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem mo354948_forcing_memLp :
    MeasureTheory.MemLp forcing 2 (MeasureTheory.volume.restrict Domain) := by
  unfold forcing
  exact MeasureTheory.memLp_indicator_const 2 mo354948_rect_meas (1 : ℝ)
    (Or.inr (by rw [mo354948_rect_vol]; exact ENNReal.ofReal_ne_top))

theorem mo354948_forcing_int :
    MeasureTheory.Integrable forcing (MeasureTheory.volume.restrict Domain) := by
  unfold forcing
  exact (MeasureTheory.integrableOn_const
    (by rw [mo354948_rect_vol]; exact ENNReal.ofReal_ne_top)).integrable_indicator
    mo354948_rect_meas

theorem mo354948_forcing_integral :
    ∫ z, forcing z ∂(MeasureTheory.volume.restrict Domain) = 1/4 := by
  unfold forcing
  rw [MeasureTheory.integral_indicator_const _ mo354948_rect_meas, MeasureTheory.measureReal_def,
    mo354948_rect_vol, ENNReal.toReal_ofReal (by norm_num)]
  simp only [one_div, smul_eq_mul, mul_one]

theorem mo354948_forcing_compact : HasCompactSupport forcing := by
  refine HasCompactSupport.of_support_subset_isCompact
    (K := Set.Icc (1/4 : ℝ) (1/2) ×ˢ Set.Icc (0 : ℝ) 1) (isCompact_Icc.prod isCompact_Icc) ?_
  unfold forcing
  exact Set.support_indicator_subset.trans (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)

theorem mo354948_ds : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M ∧
    (deriv Real.smoothTransition t ≠ 0 → 0 ≤ t ∧ t ≤ 1) := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Set.Icc 0 1))
  have hz : ∀ t : ℝ, ¬ (0 ≤ t ∧ t ≤ 1) → deriv Real.smoothTransition t = 0 := by
    intro t ht
    rcases lt_or_ge t 0 with h | h
    · have hev : Real.smoothTransition =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds h] with x hx
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
      rw [hev.deriv_eq, deriv_const]
    · have h1 : 1 < t := by
        by_contra h1
        exact ht ⟨h, not_lt.mp h1⟩
      have hev : Real.smoothTransition =ᶠ[nhds t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h1] with x hx
        exact Real.smoothTransition.one_of_one_le (le_of_lt hx)
      rw [hev.deriv_eq, deriv_const]
  refine ⟨|C|, abs_nonneg _, fun t => ⟨?_, fun hne => ?_⟩⟩
  · by_cases ht : 0 ≤ t ∧ t ≤ 1
    · exact (hC t ht).trans (le_abs_self C)
    · rw [hz t ht, abs_zero]
      exact abs_nonneg _
  · by_contra h
    exact hne (hz t h)

noncomputable def mo354948_g (n : ℝ) (z : ℝ × ℝ) : ℝ :=
  n * (z.1 * (1 - z.1)) - 1 - z.2 ^ 2 / n ^ 2

noncomputable def mo354948_phi (n : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (mo354948_g n z)

theorem mo354948_g_contDiff (n : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (mo354948_g n) := by
  unfold mo354948_g
  fun_prop

theorem mo354948_phi_contDiff (n : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (mo354948_phi n) :=
  Real.smoothTransition.contDiff.comp (mo354948_g_contDiff n)

theorem mo354948_g_region (n : ℝ) (hn : 16 ≤ n) (z : ℝ × ℝ) (hz : 0 ≤ mo354948_g n z) :
    0 < z.1 ∧ z.1 < 1 ∧ |z.2| ≤ n ^ 2 := by
  unfold mo354948_g at hz
  have hn0 : 0 < n := by linarith
  have hq : 0 ≤ z.2 ^ 2 / n ^ 2 := by positivity
  have hw : 0 < z.1 * (1 - z.1) := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith
  have h1 : 0 < z.1 := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith
  have h2 : z.1 < 1 := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith
  refine ⟨h1, h2, ?_⟩
  have h3 : z.2 ^ 2 / n ^ 2 ≤ n := by
    nlinarith [mul_nonneg hn0.le (sq_nonneg (z.1 - 1/2))]
  have h4 : z.2 ^ 2 ≤ n * n ^ 2 := by
    rwa [div_le_iff₀ (by positivity)] at h3
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right (show n ≤ n ^ 2 by nlinarith) (sq_nonneg n)]

theorem mo354948_phi_support (n : ℝ) :
    tsupport (mo354948_phi n) ⊆ {z | 0 ≤ mo354948_g n z} := by
  refine closure_minimal (fun z hz => ?_)
    (isClosed_le continuous_const (mo354948_g_contDiff n).continuous)
  by_contra h
  exact hz (Real.smoothTransition.zero_of_nonpos (le_of_lt (not_le.mp h)))

theorem mo354948_phi_compact (n : ℝ) (hn : 16 ≤ n) : HasCompactSupport (mo354948_phi n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (K := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-(n ^ 2)) (n ^ 2)) (isCompact_Icc.prod isCompact_Icc) ?_
  intro z hz
  have h := mo354948_g_region n hn z (mo354948_phi_support n (subset_tsupport _ hz))
  exact ⟨⟨h.1.le, h.2.1.le⟩, abs_le.mp h.2.2⟩

theorem mo354948_phi_tsupport (n : ℝ) (hn : 16 ≤ n) : tsupport (mo354948_phi n) ⊆ Domain := by
  intro z hz
  have h := mo354948_g_region n hn z (mo354948_phi_support n hz)
  exact ⟨⟨h.1, by linarith [h.2.1]⟩, Set.mem_univ _⟩

theorem mo354948_phi_one (n : ℝ) (hn : 16 ≤ n) (z : ℝ × ℝ)
    (hz : z ∈ Set.Ioo (1/4 : ℝ) (1/2) ×ˢ Set.Ioo (0 : ℝ) 1) : mo354948_phi n z = 1 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := hz
  refine Real.smoothTransition.one_of_one_le ?_
  unfold mo354948_g
  have hq : z.2 ^ 2 / n ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hw : 3/16 ≤ z.1 * (1 - z.1) := by
    nlinarith [mul_pos (sub_pos.mpr a) (show 0 < 3/4 - z.1 by linarith)]
  nlinarith [mul_le_mul hn hw (by norm_num) (by linarith : (0 : ℝ) ≤ n)]

theorem mo354948_phi_hasFDerivAt (n : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (mo354948_phi n)
      (deriv Real.smoothTransition (mo354948_g n z) •
        ((n * (1 - 2 * z.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (2 * z.2 / n ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have hg : HasFDerivAt (mo354948_g n) _ z :=
    (((h1.mul ((hasFDerivAt_const (1 : ℝ) z).sub h1)).const_mul n).sub_const 1).sub
      ((h2.pow 2).mul_const ((n ^ 2)⁻¹))
  have hs : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (mo354948_g n z))
      (mo354948_g n z) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hc := hs.comp_hasFDerivAt z hg
  refine hc.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [zero_sub, smul_neg, Pi.sub_apply, smul_add, Nat.add_one_sub_one, pow_one, nsmul_eq_mul,
    Nat.cast_ofNat, smul_apply, sub_apply, add_apply, neg_apply, ContinuousLinearMap.coe_fst',
    smul_eq_mul, ContinuousLinearMap.coe_snd']
  ring

theorem mo354948_fderiv1 (n : ℝ) (z : ℝ × ℝ) :
    (fderiv ℝ (mo354948_phi n) z) (1, 0) =
      deriv Real.smoothTransition (mo354948_g n z) * (n * (1 - 2 * z.1)) := by
  rw [(mo354948_phi_hasFDerivAt n z).fderiv]
  simp only [smul_apply, sub_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero,
    sub_zero]

theorem mo354948_fderiv2 (n : ℝ) (z : ℝ × ℝ) :
    (fderiv ℝ (mo354948_phi n) z) (0, 1) =
      deriv Real.smoothTransition (mo354948_g n z) * (-(2 * z.2 / n ^ 2)) := by
  rw [(mo354948_phi_hasFDerivAt n z).fderiv]
  simp only [smul_apply, sub_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero,
    zero_sub, mul_neg]

theorem mo354948_expfact (t : ℝ) (ht : 0 ≤ t) : (2 + t) ^ 2 * Real.exp (-t / 2) ≤ 8 := by
  have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ t / 2 by positivity)
  have h2 : Real.exp (-t / 2) * Real.exp (t / 2) = 1 := by
    rw [← Real.exp_add, show -t / 2 + t / 2 = 0 by ring, Real.exp_zero]
  have h3 := Real.exp_pos (-t / 2)
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le]

theorem mo354948_bound1 (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M ∧
      (deriv Real.smoothTransition t ≠ 0 → 0 ≤ t ∧ t ≤ 1))
    (n : ℝ) (hn : 16 ≤ n) (z : ℝ × ℝ) :
    |coeff z * (deriv Real.smoothTransition (mo354948_g n z) * (n * (1 - 2 * z.1)))| ≤
      16 * M / n * mo354948_h z := by
  have hn0 : 0 < n := by linarith
  by_cases hD : deriv Real.smoothTransition (mo354948_g n z) = 0
  · rw [hD, zero_mul, mul_zero, abs_zero]
    unfold mo354948_h
    positivity
  · obtain ⟨hg0, hg1⟩ := (hM _).2 hD
    obtain ⟨h0, h1, -⟩ := mo354948_g_region n hn z hg0
    have hd := (hM (mo354948_g n z)).1
    generalize deriv Real.smoothTransition (mo354948_g n z) = d at hd
    unfold mo354948_g at hg1
    have ht0 : 0 ≤ z.2 ^ 2 := sq_nonneg _
    have hq : z.2 ^ 2 / n ^ 2 ≤ z.2 ^ 2 := div_le_self ht0 (by nlinarith)
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = z.1 * (1 - z.1) := ⟨_, rfl⟩
    rw [← hw] at hg1
    have hw0 : 0 < w := by
      rw [hw]
      exact mul_pos h0 (by linarith)
    have hnw : n * w ≤ 2 + z.2 ^ 2 := by linarith
    have hsq : (n * w) ^ 2 ≤ (2 + z.2 ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hnw 2
    have habs : |1 - 2 * z.1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hE := mo354948_expfact (z.2 ^ 2) ht0
    have hexp : Real.exp (-(z.2 ^ 2)) = Real.exp (-(z.2 ^ 2) / 2) * Real.exp (-(z.2 ^ 2) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = Real.exp (-(z.2 ^ 2) / 2) := ⟨_, rfl⟩
    rw [← hEdef] at hE hexp
    have hE0 : 0 < E := by
      rw [hEdef]
      exact Real.exp_pos _
    have hc : coeff z = w ^ 2 * (E * E) := by
      unfold coeff
      rw [if_neg h1.ne, hexp, hw]
      ring
    rw [hc]
    unfold mo354948_h
    rw [← hEdef]
    calc |w ^ 2 * (E * E) * (d * (n * (1 - 2 * z.1)))|
        = w ^ 2 * (E * E) * (|d| * (n * |1 - 2 * z.1|)) := by
          rw [abs_mul, abs_mul d, abs_mul n, abs_of_nonneg (by positivity : 0 ≤ w ^ 2 * (E * E)),
            abs_of_pos hn0]
      _ ≤ w ^ 2 * (E * E) * (M * (n * 1)) := by gcongr
      _ = (n * w) ^ 2 * (E * E) * M / n := by field_simp
      _ ≤ (2 + z.2 ^ 2) ^ 2 * (E * E) * M / n := by gcongr
      _ = ((2 + z.2 ^ 2) ^ 2 * E) * E * M / n := by ring
      _ ≤ 8 * E * M / n := by gcongr
      _ ≤ 16 * M / n * E := by
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hn0]
          nlinarith [mul_nonneg hM0 hE0.le]

theorem mo354948_bound2 (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M ∧
      (deriv Real.smoothTransition t ≠ 0 → 0 ≤ t ∧ t ≤ 1))
    (n : ℝ) (hn : 16 ≤ n) (z : ℝ × ℝ) :
    |coeff z * (deriv Real.smoothTransition (mo354948_g n z) * (-(2 * z.2 / n ^ 2)))| ≤
      16 * M / n * mo354948_h z := by
  have hn0 : 0 < n := by linarith
  by_cases hD : deriv Real.smoothTransition (mo354948_g n z) = 0
  · rw [hD, zero_mul, mul_zero, abs_zero]
    unfold mo354948_h
    positivity
  · obtain ⟨hg0, -⟩ := (hM _).2 hD
    obtain ⟨h0, h1, -⟩ := mo354948_g_region n hn z hg0
    have hd := (hM (mo354948_g n z)).1
    generalize deriv Real.smoothTransition (mo354948_g n z) = d at hd
    have ht0 : 0 ≤ z.2 ^ 2 := sq_nonneg _
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = z.1 * (1 - z.1) := ⟨_, rfl⟩
    have hw0 : 0 < w := by
      rw [hw]
      exact mul_pos h0 (by linarith)
    have hw4 : w ≤ 1/4 := by
      rw [hw]
      nlinarith [sq_nonneg (z.1 - 1/2)]
    have hw1 : w ^ 2 ≤ 1 := by nlinarith
    have hz2 : |z.2| ≤ (2 + z.2 ^ 2) ^ 2 := by
      nlinarith [sq_abs z.2, sq_nonneg (|z.2| - 1), abs_nonneg z.2, sq_nonneg (z.2 ^ 2)]
    have hnn : n ≤ n ^ 2 := by nlinarith
    have hE := mo354948_expfact (z.2 ^ 2) ht0
    have hexp : Real.exp (-(z.2 ^ 2)) = Real.exp (-(z.2 ^ 2) / 2) * Real.exp (-(z.2 ^ 2) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = Real.exp (-(z.2 ^ 2) / 2) := ⟨_, rfl⟩
    rw [← hEdef] at hE hexp
    have hE0 : 0 < E := by
      rw [hEdef]
      exact Real.exp_pos _
    have hc : coeff z = w ^ 2 * (E * E) := by
      unfold coeff
      rw [if_neg h1.ne, hexp, hw]
      ring
    rw [hc]
    unfold mo354948_h
    rw [← hEdef]
    calc |w ^ 2 * (E * E) * (d * (-(2 * z.2 / n ^ 2)))|
        = w ^ 2 * (E * E) * (|d| * (2 * |z.2| / n ^ 2)) := by
          rw [abs_mul, abs_mul d, abs_neg, abs_div, abs_mul 2,
            abs_of_nonneg (by positivity : 0 ≤ w ^ 2 * (E * E)),
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity : 0 < n ^ 2)]
      _ ≤ 1 * (E * E) * (M * (2 * (2 + z.2 ^ 2) ^ 2 / n)) := by gcongr
      _ = 2 * (((2 + z.2 ^ 2) ^ 2 * E) * E * M / n) := by ring
      _ ≤ 2 * (8 * E * M / n) := by gcongr
      _ = 16 * M / n * E := by ring

noncomputable def mo354948_A (ut ux : ℝ × ℝ → ℝ) (n : ℝ) (z : ℝ × ℝ) : ℝ :=
  coeff z * (-ut z * (deriv Real.smoothTransition (mo354948_g n z) * (n * (1 - 2 * z.1))) +
    ux z * (deriv Real.smoothTransition (mo354948_g n z) * (-(2 * z.2 / n ^ 2))))

theorem mo354948_key (ut ux : ℝ × ℝ → ℝ)
    (hut : MeasureTheory.MemLp ut 2 (MeasureTheory.volume.restrict Domain))
    (hux : MeasureTheory.MemLp ux 2 (MeasureTheory.volume.restrict Domain))
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M ∧
      (deriv Real.smoothTransition t ≠ 0 → 0 ≤ t ∧ t ≤ 1))
    (n : ℝ) (hn : 16 ≤ n)
    (H : (∫ z, coeff z * (-ut z * (fderiv ℝ (mo354948_phi n) z) (1,0) +
        ux z * (fderiv ℝ (mo354948_phi n) z) (0,1)) + forcing z * mo354948_phi n z
        ∂(MeasureTheory.volume.restrict Domain)) = 0) :
    1/4 ≤ 16 * M / n *
      ∫ z, (|ut z| + |ux z|) * mo354948_h z ∂(MeasureTheory.volume.restrict Domain) := by
  have hF : MeasureTheory.Integrable (fun z => (|ut z| + |ux z|) * mo354948_h z)
      (MeasureTheory.volume.restrict Domain) := by
    have a := hut.norm.integrable_mul mo354948_h_memLp
    have b := hux.norm.integrable_mul mo354948_h_memLp
    have e : (fun z => (|ut z| + |ux z|) * mo354948_h z) =
        (fun x => ‖ut x‖) * mo354948_h + (fun x => ‖ux x‖) * mo354948_h := by
      funext z
      simp only [Pi.add_apply, Pi.mul_apply, Real.norm_eq_abs]
      ring
    rw [e]
    exact a.add b
  have hforc : ∀ z, forcing z * mo354948_phi n z = forcing z := by
    intro z
    by_cases hz : z ∈ Set.Ioo (1/4 : ℝ) (1/2) ×ˢ Set.Ioo (0 : ℝ) 1
    · rw [mo354948_phi_one n hn z hz, mul_one]
    · unfold forcing
      rw [Set.indicator_of_notMem hz, zero_mul]
  simp only [mo354948_fderiv1, mo354948_fderiv2, hforc] at H
  have H' : (∫ z, mo354948_A ut ux n z + forcing z ∂(MeasureTheory.volume.restrict Domain)) = 0 := H
  have hA : ∀ᵐ z ∂(MeasureTheory.volume.restrict Domain),
      ‖mo354948_A ut ux n z‖ ≤ 16 * M / n * ((|ut z| + |ux z|) * mo354948_h z) := by
    refine Filter.Eventually.of_forall (fun z => ?_)
    have b1 := mo354948_bound1 M hM0 hM n hn z
    have b2 := mo354948_bound2 M hM0 hM n hn z
    rw [Real.norm_eq_abs]
    unfold mo354948_A
    generalize deriv Real.smoothTransition (mo354948_g n z) * (n * (1 - 2 * z.1)) = X1 at b1
    generalize deriv Real.smoothTransition (mo354948_g n z) * (-(2 * z.2 / n ^ 2)) = X2 at b2
    calc |coeff z * (-ut z * X1 + ux z * X2)|
        = |-(ut z * (coeff z * X1)) + ux z * (coeff z * X2)| := by
          congr 1
          ring
      _ ≤ |ut z| * |coeff z * X1| + |ux z| * |coeff z * X2| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_neg, abs_mul (ut z), abs_mul (ux z)]
      _ ≤ |ut z| * (16 * M / n * mo354948_h z) + |ux z| * (16 * M / n * mo354948_h z) := by
          gcongr
      _ = 16 * M / n * ((|ut z| + |ux z|) * mo354948_h z) := by ring
  have hAm : MeasureTheory.AEStronglyMeasurable (mo354948_A ut ux n)
      (MeasureTheory.volume.restrict Domain) := by
    have hd : Continuous fun z : ℝ × ℝ => deriv Real.smoothTransition (mo354948_g n z) :=
      ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)).comp
        (mo354948_g_contDiff n).continuous
    have c1 : Continuous fun z : ℝ × ℝ => n * (1 - 2 * z.1) := by fun_prop
    have c2 : Continuous fun z : ℝ × ℝ => -(2 * z.2 / n ^ 2) := by fun_prop
    exact mo354948_coeff_meas.aestronglyMeasurable.mul
      ((hut.aestronglyMeasurable.neg.mul (hd.mul c1).aestronglyMeasurable).add
        (hux.aestronglyMeasurable.mul (hd.mul c2).aestronglyMeasurable))
  have hAi : MeasureTheory.Integrable (mo354948_A ut ux n)
      (MeasureTheory.volume.restrict Domain) :=
    MeasureTheory.Integrable.mono' (hF.const_mul (16 * M / n)) hAm hA
  rw [MeasureTheory.integral_add hAi mo354948_forcing_int, mo354948_forcing_integral] at H'
  have hle := MeasureTheory.norm_integral_le_of_norm_le (hF.const_mul (16 * M / n)) hA
  rw [MeasureTheory.integral_const_mul, Real.norm_eq_abs] at hle
  have hval : ∫ z, mo354948_A ut ux n z ∂(MeasureTheory.volume.restrict Domain) = -(1/4) := by
    linarith
  rw [hval, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1/4)] at hle
  exact hle

end Mo354948Corrected

open OMA.S_mo_354948 Mo354948Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_354948.main := by
  intro μ
  refine ⟨mo354948_coeff_pos, mo354948_coeff_memLp, mo354948_forcing_memLp,
    mo354948_forcing_compact, ?_⟩
  rintro ⟨ut, ux, hut, hux, H⟩
  obtain ⟨M, hM0, hM⟩ := mo354948_ds
  have key : ∀ n : ℝ, 16 ≤ n → 1/4 ≤ 16 * M / n *
      ∫ z, (|ut z| + |ux z|) * mo354948_h z ∂(MeasureTheory.volume.restrict Domain) :=
    fun n hn => mo354948_key ut ux hut hux M hM0 hM n hn
      (H _ (mo354948_phi_contDiff n) (mo354948_phi_compact n hn) (mo354948_phi_tsupport n hn))
  generalize (∫ z, (|ut z| + |ux z|) * mo354948_h z ∂(MeasureTheory.volume.restrict Domain)) = I
    at key
  have hn : (16 : ℝ) ≤ 17 + 64 * M * |I| := by
    nlinarith [mul_nonneg hM0 (abs_nonneg I)]
  have h := key _ hn
  have hpos : (0 : ℝ) < 17 + 64 * M * |I| := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos] at h
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self I) hM0, mul_nonneg hM0 (abs_nonneg I)]
