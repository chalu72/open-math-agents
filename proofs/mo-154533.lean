import OMAStatements.S_mo_154533

import Mathlib

/-!
# MathOverflow 154533 with φ holomorphic to the left of the strip: the statement is still false

Take φ(s) = exp(i(π/2)(s² − 3s)), an entire function with φ(0) = 1, and the strip 1 < Re s < 2. Since
|φ(σ+iy)| = exp(π(3/2 − σ)y), the bound C e^{π|y|/2} holds on the strip. F = Γφ decays exponentially, uniformly on
3/2 ≤ Re s ≤ 7/4 (a Beta-integral comparison with the line Re s = 5/2 and the reflection formula; no Stirling formula). By
Cauchy's theorem the lines 3/2 and 7/4 give the same function g, hence g(x) = O(x^(−7/4)). If g had a finite limit at 0+, its
Mellin transform would be analytic on 0 < Re s < 7/4, equal to F on Re s = 3/2 by Fourier inversion, hence equal to F on
Re s = 1/2 by the identity theorem, and bounded there; but |F(1/2+iy)|² = π e^{2πy}/cosh(πy) is unbounded.
-/

namespace Mo154533Corrected
open OMA.S_mo_154533 Complex Filter Topology

/-- The entire function of the counterexample. -/
noncomputable def mqPhi (s : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (s ^ 2 - 3 * s))

noncomputable def mqF (s : ℂ) : ℂ := Complex.Gamma s * mqPhi s

theorem mqPhi_diff : Differentiable ℂ mqPhi := by
  unfold mqPhi
  fun_prop

theorem mqPhi_norm (s : ℂ) :
    ‖mqPhi s‖ = Real.exp (Real.pi * (3 / 2 - s.re) * s.im) := by
  unfold mqPhi
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im, pow_two, Complex.re_ofNat, Complex.im_ofNat]
  ring

theorem mqBeta_le (s : ℂ) (d : ℝ) :
    ‖Complex.betaIntegral s d‖ ≤ ‖Complex.betaIntegral (s.re : ℂ) d‖ := by
  have h1 : Complex.betaIntegral (s.re : ℂ) d =
      ((∫ t in (0:ℝ)..1, t ^ (s.re - 1) * (1 - t) ^ (d - 1) : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h1t : (0:ℝ) ≤ 1 - t := by linarith [ht.2]
    simp only [Complex.ofReal_mul]
    rw [Complex.ofReal_cpow ht.1, Complex.ofReal_cpow h1t]
    push_cast
    rfl
  rw [h1, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  unfold Complex.betaIntegral
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq ?_)
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t : ℝ, t ≠ 1 := by
    simp [MeasureTheory.ae_iff]
  filter_upwards [hne] with t ht1 ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  have h1t : (0:ℝ) < 1 - t := by
    have := lt_of_le_of_ne ht.2 ht1
    linarith
  have e : (1 - (t:ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_mul, e, Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
    Complex.norm_cpow_eq_rpow_re_of_pos h1t]
  simp

theorem mqGamma_mono (s : ℂ) (d : ℝ) (hs : 0 < s.re) (hd : 0 < d) :
    ‖Complex.Gamma s‖ * Real.Gamma (s.re + d) ≤ ‖Complex.Gamma (s + d)‖ * Real.Gamma s.re := by
  have hd' : 0 < Real.Gamma d := Real.Gamma_pos_of_pos hd
  have hs' : 0 < Real.Gamma s.re := Real.Gamma_pos_of_pos hs
  have hsd : 0 < Real.Gamma (s.re + d) := Real.Gamma_pos_of_pos (by linarith)
  have e1 := congrArg norm (Complex.Gamma_mul_Gamma_eq_betaIntegral (s := s) (t := (d:ℂ)) hs
    (by simpa using hd))
  have e2 := congrArg norm (Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (s.re:ℂ)) (t := (d:ℂ))
    (by simpa using hs) (by simpa using hd))
  rw [← Complex.ofReal_add] at e2
  simp only [norm_mul, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hd', abs_of_pos hs', abs_of_pos hsd] at e1 e2
  have hb := mqBeta_le s d
  refine le_of_mul_le_mul_right ?_ hd'
  calc ‖Complex.Gamma s‖ * Real.Gamma (s.re + d) * Real.Gamma d
      = (‖Complex.Gamma s‖ * Real.Gamma d) * Real.Gamma (s.re + d) := by ring
    _ = ‖Complex.Gamma (s + d)‖ * Real.Gamma (s.re + d) * ‖Complex.betaIntegral s d‖ := by
        rw [e1]; ring
    _ ≤ ‖Complex.Gamma (s + d)‖ * Real.Gamma (s.re + d) * ‖Complex.betaIntegral (s.re : ℂ) d‖ :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ‖Complex.Gamma (s + d)‖ * (Real.Gamma (s.re + d) * ‖Complex.betaIntegral (s.re : ℂ) d‖) :=
        by ring
    _ = ‖Complex.Gamma (s + d)‖ * Real.Gamma s.re * Real.Gamma d := by rw [← e2]; ring

theorem mqGamma_half (y : ℝ) :
    ‖Complex.Gamma (1 / 2 + y * Complex.I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * y) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + y * Complex.I)
  have e : (1:ℂ) - (1 / 2 + y * Complex.I) = (starRingEnd ℂ) (1 / 2 + y * Complex.I) := by
    apply Complex.ext
    · simp; norm_num
    · simp
  have e2 : (Real.pi : ℂ) * (1 / 2 + y * Complex.I) =
      ((Real.pi * y : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) / 2 := by push_cast; ring
  rw [e, Complex.Gamma_conj, Complex.mul_conj, e2, Complex.sin_add_pi_div_two, Complex.cos_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_div, Complex.ofReal_inj, Complex.normSq_eq_norm_sq] at h
  exact h

theorem mqGamma_half_le (y : ℝ) :
    ‖Complex.Gamma (1 / 2 + y * Complex.I)‖ ≤ 3 * Real.exp (-(Real.pi / 2 * |y|)) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mqGamma_half, mul_pow, ← Real.exp_nat_mul]
  have hc : Real.exp (Real.pi * |y|) / 2 ≤ Real.cosh (Real.pi * y) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos, Real.cosh_eq]
    have := Real.exp_pos (-(Real.pi * |y|))
    linarith
  rw [div_le_iff₀ (Real.cosh_pos _)]
  have e : Real.exp ((2:ℕ) * -(Real.pi / 2 * |y|)) * Real.exp (Real.pi * |y|) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]; congr 1; push_cast; ring
  have h0 := Real.exp_pos ((2:ℕ) * -(Real.pi / 2 * |y|))
  have h4 := Real.pi_le_four
  nlinarith [mul_le_mul_of_nonneg_left hc h0.le]

theorem mqGamma_five_half (y : ℝ) :
    ‖Complex.Gamma (5 / 2 + y * Complex.I)‖ ≤ 192 * Real.exp (|y| / 4) *
      Real.exp (-(Real.pi / 2 * |y|)) := by
  have h1 : Complex.Gamma (5 / 2 + y * Complex.I) = (3 / 2 + y * Complex.I) *
      ((1 / 2 + y * Complex.I) * Complex.Gamma (1 / 2 + y * Complex.I)) := by
    have n1 : (1 / 2 + y * Complex.I : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.re h; norm_num at this
    have n2 : (3 / 2 + y * Complex.I : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.re h; norm_num at this
    rw [← Complex.Gamma_add_one _ n1,
      show (1 / 2 + y * Complex.I + 1 : ℂ) = 3 / 2 + y * Complex.I by ring,
      ← Complex.Gamma_add_one _ n2]
    congr 1; ring
  have hn : ∀ c : ℝ, 0 ≤ c → c ≤ 2 → ‖(c + y * Complex.I : ℂ)‖ ≤ 8 * Real.exp (|y| / 8) := by
    intro c hc hc2
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hc]
    have := Real.add_one_le_exp (|y| / 8)
    linarith
  have a1 := hn (3/2) (by norm_num) (by norm_num)
  have a2 := hn (1/2) (by norm_num) (by norm_num)
  push_cast at a1 a2
  rw [h1, norm_mul, norm_mul]
  have e : Real.exp (|y| / 4) = Real.exp (|y| / 8) * Real.exp (|y| / 8) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  calc _ ≤ (8 * Real.exp (|y| / 8)) * ((8 * Real.exp (|y| / 8)) *
        (3 * Real.exp (-(Real.pi / 2 * |y|)))) := by
        gcongr
        exact mqGamma_half_le y
    _ = _ := by ring

theorem mqF_bound : ∃ K : ℝ, 0 < K ∧ ∀ σ y : ℝ, 3 / 2 ≤ σ → σ ≤ 7 / 4 →
    ‖mqF (σ + y * Complex.I)‖ ≤ K * Real.exp (-(1 / 2) * |y|) := by
  have hcont : ContinuousOn Real.Gamma (Set.Icc (3/2) (7/4)) := fun t ht =>
    (Real.differentiableAt_Gamma (fun m => by
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m
      have := ht.1
      intro h; linarith)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hG : 0 < Real.Gamma (5/2) := Real.Gamma_pos_of_pos (by norm_num)
  have hM0 : 0 < M := lt_of_lt_of_le
    (by rw [Real.norm_eq_abs]; exact abs_pos.mpr (Real.Gamma_pos_of_pos (by norm_num)).ne')
    (hM (3/2) ⟨le_rfl, by norm_num⟩)
  refine ⟨192 * M / Real.Gamma (5/2), by positivity, fun σ y h1 h2 => ?_⟩
  have hre : (σ + y * Complex.I : ℂ).re = σ := by simp
  have him : (σ + y * Complex.I : ℂ).im = y := by simp
  have g1 := mqGamma_mono (σ + y * Complex.I) (5/2 - σ) (by rw [hre]; linarith) (by linarith)
  rw [hre, show σ + (5/2 - σ) = 5/2 by ring,
    show (σ + y * Complex.I + ((5/2 - σ : ℝ) : ℂ) : ℂ) = 5/2 + y * Complex.I by push_cast; ring] at g1
  have g2 : Real.Gamma σ ≤ M := (le_abs_self _).trans (hM σ ⟨h1, h2⟩)
  have g3 : ‖Complex.Gamma (σ + y * Complex.I)‖ ≤
      (192 * Real.exp (|y| / 4) * Real.exp (-(Real.pi / 2 * |y|))) * M / Real.Gamma (5/2) := by
    rw [le_div_iff₀ hG]
    refine g1.trans ?_
    exact mul_le_mul (mqGamma_five_half y) g2 (Real.Gamma_pos_of_pos (by linarith)).le
      (by positivity)
  have g4 : ‖mqPhi (σ + y * Complex.I)‖ ≤ Real.exp (Real.pi / 4 * |y|) := by
    rw [mqPhi_norm, hre, him]
    refine Real.exp_le_exp.mpr ?_
    have : (3/2 - σ) * y ≤ 1/4 * |y| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg y)
      rw [abs_le]; constructor <;> linarith
    have := mul_le_mul_of_nonneg_left this Real.pi_pos.le
    linarith
  unfold mqF
  rw [norm_mul]
  refine (mul_le_mul g3 g4 (norm_nonneg _) (by positivity)).trans ?_
  have e : Real.exp (|y| / 4) * Real.exp (-(Real.pi / 2 * |y|)) * Real.exp (Real.pi / 4 * |y|) ≤
      Real.exp (-(1 / 2) * |y|) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right (le_of_lt Real.pi_gt_three) (abs_nonneg y)
    linarith
  calc _ = 192 * M / Real.Gamma (5/2) * (Real.exp (|y| / 4) * Real.exp (-(Real.pi / 2 * |y|)) *
        Real.exp (Real.pi / 4 * |y|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e (by positivity)

theorem mqF_diffAt (s : ℂ) (hs : 0 < s.re) : DifferentiableAt ℂ mqF s := by
  refine (Complex.differentiableAt_Gamma s fun m h => ?_).mul mqPhi_diff.differentiableAt
  rw [h] at hs
  simp at hs
  linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

theorem mqExp_int (c : ℝ) (hc : 0 < c) :
    MeasureTheory.Integrable fun y : ℝ => Real.exp (-c * |y|) := by
  rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ))]
  refine MeasureTheory.IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic (a := c) hc 0).congr_fun (fun y hy => ?_)
      measurableSet_Iic
    simp only [abs_of_nonpos (Set.mem_Iic.mp hy)]
    congr 1; ring
  · refine (integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0).congr_fun (fun y hy => ?_)
      measurableSet_Ioi
    simp only [abs_of_pos (Set.mem_Ioi.mp hy)]

theorem mqLine_cont (σ : ℝ) (hσ : 0 < σ) :
    Continuous fun y : ℝ => mqF (σ + y * Complex.I) := by
  rw [continuous_iff_continuousAt]
  intro y
  have h1 : ContinuousAt mqF (σ + y * Complex.I) :=
    (mqF_diffAt _ (by simpa using hσ)).continuousAt
  have h2 : Continuous fun y : ℝ => (σ + y * Complex.I : ℂ) := by fun_prop
  exact ContinuousAt.comp (f := fun y : ℝ => (σ + y * Complex.I : ℂ)) h1 h2.continuousAt

theorem mqLine_int (σ : ℝ) (h1 : 3 / 2 ≤ σ) (h2 : σ ≤ 7 / 4) :
    MeasureTheory.Integrable fun y : ℝ => mqF (σ + y * Complex.I) := by
  obtain ⟨K, hK, h⟩ := mqF_bound
  exact ((mqExp_int (1/2) (by norm_num)).const_mul K).mono'
    (mqLine_cont σ (by linarith)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => h σ y h1 h2)

theorem mqCpow_norm (x : ℝ) (hx : 0 < x) (σ y : ℝ) :
    ‖(x : ℂ) ^ (-((σ : ℂ) + y * Complex.I))‖ = x ^ (-σ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

theorem mqInv_bound (σ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 0 < x → ‖mellinInv σ mqF x‖ ≤ B * x ^ (-σ) := by
  refine ⟨(1 / (2 * Real.pi)) * ∫ y : ℝ, ‖mqF (σ + y * Complex.I)‖,
    mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun y => norm_nonneg _),
    fun x hx => ?_⟩
  unfold mellinInv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  rw [← MeasureTheory.integral_mul_const]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [norm_smul, mqCpow_norm x hx]
  ring

theorem mqShift (x : ℝ) (hx : 0 < x) :
    mellinInv (3 / 2) mqF x = mellinInv (7 / 4) mqF x := by
  obtain ⟨K, hK, hKb⟩ := mqF_bound
  set G : ℂ → ℂ := fun s => (x : ℂ) ^ (-s) • mqF s with hGdef
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hGd : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ G s := fun s hs =>
    (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hx0)).smul (mqF_diffAt s hs)
  set K2 : ℝ := (x ^ (-(3/2) : ℝ) + x ^ (-(7/4) : ℝ)) * K with hK2
  have hK2p : 0 < K2 := by positivity
  have hGb : ∀ σ y : ℝ, 3 / 2 ≤ σ → σ ≤ 7 / 4 →
      ‖G (σ + y * Complex.I)‖ ≤ K2 * Real.exp (-(1 / 2) * |y|) := by
    intro σ y h1 h2
    have hp : x ^ (-σ) ≤ x ^ (-(3/2) : ℝ) + x ^ (-(7/4) : ℝ) := by
      have p1 : 0 < x ^ (-(3/2) : ℝ) := Real.rpow_pos_of_pos hx _
      have p2 : 0 < x ^ (-(7/4) : ℝ) := Real.rpow_pos_of_pos hx _
      rcases le_total x 1 with h | h
      · have := Real.rpow_le_rpow_of_exponent_ge hx h (show (-(7/4) : ℝ) ≤ -σ by linarith)
        linarith
      · have := Real.rpow_le_rpow_of_exponent_le h (show -σ ≤ (-(3/2) : ℝ) by linarith)
        linarith
    rw [hGdef]
    simp only [norm_smul, mqCpow_norm x hx]
    rw [hK2, mul_assoc]
    exact mul_le_mul hp (hKb σ y h1 h2) (norm_nonneg _) (by positivity)
  have hGi : ∀ σ : ℝ, 3 / 2 ≤ σ → σ ≤ 7 / 4 →
      MeasureTheory.Integrable fun y : ℝ => G (σ + y * Complex.I) := by
    intro σ h1 h2
    refine ((mqExp_int (1/2) (by norm_num)).const_mul K2).mono' ?_
      (Filter.Eventually.of_forall fun y => hGb σ y h1 h2)
    refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun y => ?_)
    have h3 : ContinuousAt G (σ + y * Complex.I) :=
      (hGd _ (by simp; linarith)).continuousAt
    have h4 : Continuous fun y : ℝ => (σ + y * Complex.I : ℂ) := by fun_prop
    exact ContinuousAt.comp (f := fun y : ℝ => (σ + y * Complex.I : ℂ)) h3 h4.continuousAt
  have hrect : ∀ T : ℝ,
      (∫ t : ℝ in (3/2)..(7/4), G (t + ((-T : ℝ) : ℂ) * Complex.I)) -
      (∫ t : ℝ in (3/2)..(7/4), G (t + (T : ℂ) * Complex.I)) +
      Complex.I • (∫ y : ℝ in (-T)..T, G (((7/4 : ℝ) : ℂ) + y * Complex.I)) -
      Complex.I • (∫ y : ℝ in (-T)..T, G (((3/2 : ℝ) : ℂ) + y * Complex.I)) = 0 := by
    intro T
    refine Complex.integral_boundary_rect_eq_zero_of_differentiableOn G ⟨3/2, -T⟩ ⟨7/4, T⟩ ?_
    intro s hs
    have hs1 := (Complex.mem_reProdIm.mp hs).1
    rw [Set.uIcc_of_le (by norm_num : (3/2:ℝ) ≤ 7/4)] at hs1
    exact (hGd s (by have := hs1.1; linarith)).differentiableWithinAt
  have hdec : Tendsto (fun T : ℝ => K2 * Real.exp (-(1/2) * |T|) * |(7/4:ℝ) - 3/2|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => -(1/2) * |T|) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) Filter.tendsto_abs_atTop_atTop
    have h2 := ((Real.tendsto_exp_atBot.comp h1).const_mul K2).mul_const |(7/4:ℝ) - 3/2|
    simpa using h2
  have hside : ∀ e : ℝ, |e| = 1 → Tendsto (fun T : ℝ =>
      ∫ t : ℝ in (3/2)..(7/4), G (t + ((e * T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro e he
    refine squeeze_zero_norm (fun T => ?_) hdec
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le (by norm_num : (3/2:ℝ) ≤ 7/4)] at ht
    have := hGb t (e * T) ht.1.le ht.2
    rwa [abs_mul, he, one_mul] at this
  have hs1 := hside (-1) (by norm_num)
  have hs2 := hside 1 (by norm_num)
  simp only [neg_mul, one_mul] at hs1 hs2
  have hv : ∀ σ : ℝ, 3 / 2 ≤ σ → σ ≤ 7 / 4 → Tendsto (fun T : ℝ =>
      ∫ y : ℝ in (-T)..T, G ((σ : ℂ) + y * Complex.I)) atTop
      (𝓝 (∫ y : ℝ, G ((σ : ℂ) + y * Complex.I))) := fun σ h1 h2 =>
    MeasureTheory.intervalIntegral_tendsto_integral (hGi σ h1 h2) Filter.tendsto_neg_atTop_atBot
      Filter.tendsto_id
  have hlim := ((hs1.sub hs2).add ((hv (7/4) (by norm_num) le_rfl).const_smul Complex.I)).sub
    ((hv (3/2) le_rfl (by norm_num)).const_smul Complex.I)
  have hz := tendsto_nhds_unique hlim
    ((tendsto_const_nhds (x := (0:ℂ))).congr fun T => (hrect T).symm)
  rw [sub_zero, zero_add, ← smul_sub, smul_eq_zero] at hz
  have hz2 := sub_eq_zero.mp (hz.resolve_left Complex.I_ne_zero)
  unfold mellinInv
  exact congrArg _ hz2.symm

theorem mqInv_cont (σ : ℝ) (h1 : 3 / 2 ≤ σ) (h2 : σ ≤ 7 / 4) :
    MeasureTheory.Integrable (fun y : ℝ => mqF (σ + 2 * Real.pi * y * Complex.I)) ∧
    Continuous (FourierTransformInv.fourierInv
      (fun y : ℝ => mqF (σ + 2 * Real.pi * y * Complex.I)) : ℝ → ℂ) := by
  have hi : MeasureTheory.Integrable (fun y : ℝ => mqF (σ + 2 * Real.pi * y * Complex.I)) := by
    have := (mqLine_int σ h1 h2).comp_mul_left' (R := 2 * Real.pi) (by positivity)
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only
    push_cast
    rfl
  refine ⟨hi, ?_⟩
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hi.comp_neg

theorem mqInv_zero_side (σ u : ℝ) :
    Real.exp (-σ * u) • mellinInv σ mqF (Real.exp (-u)) =
    FourierTransformInv.fourierInv
      (fun y : ℝ => mqF (σ + 2 * Real.pi * y * Complex.I)) u := by
  rw [mellinInv_eq_fourierInv σ mqF (Real.exp_pos (-u)), Real.log_exp, neg_neg,
    ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Real.exp_pos (-u)).le, ← Real.exp_mul,
    ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
  rw [show -σ * u + -u * -σ = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_smul]

theorem mqInv_contOn : ContinuousOn (mellinInv (3 / 2) mqF) (Set.Ioi 0) := by
  have h := (mqInv_cont (3/2) le_rfl (by norm_num)).2
  have h2 : ContinuousOn (fun x : ℝ => ((x : ℂ) ^ (-((3/2 : ℝ) : ℂ))) •
      (FourierTransformInv.fourierInv
        (fun y : ℝ => mqF (((3/2 : ℝ) : ℂ) + 2 * Real.pi * y * Complex.I)) : ℝ → ℂ)
        (-Real.log x)) (Set.Ioi 0) := by
    have c1 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-((3/2 : ℝ) : ℂ))) (Set.Ioi 0) := by
      intro x hx
      exact (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (Or.inl (by simpa using hx))).continuousWithinAt
    have c2 : ContinuousOn (fun x : ℝ => -Real.log x) (Set.Ioi 0) :=
      ContinuousOn.neg (Real.continuousOn_log.mono fun x hx => (Set.mem_Ioi.mp hx).ne')
    exact c1.smul (h.comp_continuousOn c2)
  exact h2.congr fun x hx => mellinInv_eq_fourierInv (3/2) mqF hx

theorem mqGlobal (L : ℂ) (hL : Tendsto (mellinInv (3 / 2) mqF) (𝓝[>] 0) (𝓝 L)) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 < x → ‖mellinInv (3 / 2) mqF x‖ ≤ B ∧
      ‖mellinInv (3 / 2) mqF x‖ ≤ B * x ^ (-(7 / 4) : ℝ) := by
  obtain ⟨B, hB, hb⟩ := mqInv_bound (7/4)
  have h1 : ∀ᶠ x in 𝓝[>] (0:ℝ), ‖mellinInv (3 / 2) mqF x‖ < ‖L‖ + 1 :=
    hL.norm.eventually_lt_const (by linarith)
  obtain ⟨e, he, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h1
  have he : (0:ℝ) < e := he
  have hp : 0 < e ^ (-(7/4) : ℝ) := Real.rpow_pos_of_pos he _
  refine ⟨B * e ^ (-(7/4) : ℝ) + ‖L‖ + 1 + B, by positivity, fun x hx => ⟨?_, ?_⟩⟩
  · rcases lt_or_ge x e with h | h
    · have h3 : ‖mellinInv (3 / 2) mqF x‖ < ‖L‖ + 1 := h2 ⟨hx, h⟩
      nlinarith [mul_nonneg hB hp.le]
    · have h3 := hb x hx
      rw [← mqShift x hx] at h3
      have h4 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos he h (by norm_num : (-(7/4) : ℝ) ≤ 0)) hB
      nlinarith [norm_nonneg L]
  · rw [mqShift x hx]
    refine (hb x hx).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hx _).le)
    nlinarith [norm_nonneg L, mul_nonneg hB hp.le]

theorem mqMellin_line (B : ℝ) (hB : 0 < B) (hb : ∀ x : ℝ, 0 < x → ‖mellinInv (3 / 2) mqF x‖ ≤ B ∧
      ‖mellinInv (3 / 2) mqF x‖ ≤ B * x ^ (-(7 / 4) : ℝ)) (y : ℝ) :
    mellin (mellinInv (3 / 2) mqF) (((3 / 2 : ℝ) : ℂ) + y * Complex.I) =
      mqF (((3 / 2 : ℝ) : ℂ) + y * Complex.I) := by
  obtain ⟨hi, hc⟩ := mqInv_cont (3/2) le_rfl (by norm_num)
  set h : ℝ → ℂ := fun y : ℝ => mqF (((3/2 : ℝ) : ℂ) + 2 * Real.pi * y * Complex.I) with hh
  have hbd : ∀ u : ℝ, ‖(FourierTransformInv.fourierInv h : ℝ → ℂ) u‖ ≤
      B * Real.exp (-(1/4) * |u|) := by
    intro u
    rw [hh, ← mqInv_zero_side, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    obtain ⟨b1, b2⟩ := hb _ (Real.exp_pos (-u))
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, mul_comm]
      refine mul_le_mul b1 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hB.le
    · rw [abs_of_nonpos hu]
      rw [← Real.exp_mul] at b2
      refine (mul_le_mul_of_nonneg_left b2 (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
  have hinv : MeasureTheory.Integrable (FourierTransformInv.fourierInv h : ℝ → ℂ) :=
    ((mqExp_int (1/4) (by norm_num)).const_mul B).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall hbd)
  have hfw : MeasureTheory.Integrable (FourierTransform.fourier h : ℝ → ℂ) := by
    refine hinv.comp_neg.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [Real.fourierInv_eq_fourier_neg, neg_neg]
  have hcont : Continuous h := by
    have h5 := (mqLine_cont (3/2) (by norm_num)).comp
      (by fun_prop : Continuous fun y : ℝ => 2 * Real.pi * y)
    refine h5.congr fun y => ?_
    simp only [Function.comp, hh]
    push_cast
    rfl
  have hre : (((3 / 2 : ℝ) : ℂ) + y * Complex.I).re = 3/2 := by simp
  have him : (((3 / 2 : ℝ) : ℂ) + y * Complex.I).im = y := by simp
  rw [mellin_eq_fourier, hre, him]
  have hfun : (fun u : ℝ => Real.exp (-(3/2) * u) • mellinInv (3 / 2) mqF (Real.exp (-u))) =
      FourierTransformInv.fourierInv h := funext fun u => mqInv_zero_side (3/2) u
  rw [hfun, hcont.fourier_fourierInv_eq hi hfw, hh]
  simp only
  congr 3
  push_cast
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem mqNoLimit (L : ℂ) (hL : Tendsto (mellinInv (3 / 2) mqF) (𝓝[>] 0) (𝓝 L)) : False := by
  obtain ⟨B, hB, hb⟩ := mqGlobal L hL
  have hloc : MeasureTheory.LocallyIntegrableOn (mellinInv (3 / 2) mqF) (Set.Ioi 0) :=
    mqInv_contOn.locallyIntegrableOn measurableSet_Ioi
  have htop : (mellinInv (3 / 2) mqF) =O[atTop] (fun x : ℝ => x ^ (-(7/4) : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound B ?_
    filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx _)]
    exact (hb x hx).2
  have hbot : (mellinInv (3 / 2) mqF) =O[𝓝[>] 0] (fun x : ℝ => x ^ (-(0:ℝ))) := by
    refine Asymptotics.IsBigO.of_bound B ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact (hb x hx).1
  set U : Set ℂ := {s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 7/4} with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt (7/4))).isPreconnected
  have a1 : AnalyticOnNhd ℂ (mellin (mellinInv (3 / 2) mqF)) U :=
    DifferentiableOn.analyticOnNhd (fun s hs =>
      (mellin_differentiableAt_of_isBigO_rpow hloc htop hs.2 hbot
        hs.1).differentiableWithinAt) hUo
  have a2 : AnalyticOnNhd ℂ mqF U :=
    DifferentiableOn.analyticOnNhd (fun s hs =>
      (mqF_diffAt s hs.1).differentiableWithinAt) hUo
  have hz : (((3/2 : ℝ) : ℂ)) ∈ U := by
    constructor <;> simp only [Set.mem_ofPred_eq, Complex.ofReal_re] <;> norm_num
  have ht : Tendsto (fun y : ℝ => ((3/2 : ℝ) : ℂ) + y * Complex.I) (𝓝[≠] 0)
      (𝓝[≠] ((3/2 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun y : ℝ => ((3/2 : ℝ) : ℂ) + y * Complex.I := by fun_prop
      have := hc.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy h
      have h6 := congrArg Complex.im (Set.mem_singleton_iff.mp h)
      simp at h6
      exact hy h6
  have hfr : ∃ᶠ s in 𝓝[≠] (((3/2 : ℝ) : ℂ)), mellin (mellinInv (3 / 2) mqF) s = mqF s :=
    ht.frequently (Filter.Eventually.of_forall fun y => mqMellin_line B hB hb y).frequently
  have heq := a1.eqOn_of_preconnected_of_frequently_eq a2 hUc hz hfr
  set M : ℝ := ∫ t in Set.Ioi (0:ℝ), t ^ (-(1/2) : ℝ) * ‖mellinInv (3 / 2) mqF t‖ with hM
  have hMb : ∀ y : ℝ, ‖mqF (1/2 + y * Complex.I)‖ ≤ M := by
    intro y
    have hmem : (1/2 + y * Complex.I : ℂ) ∈ U := by
      constructor <;> simp only [Set.mem_ofPred_eq] <;> norm_num
    rw [← heq hmem]
    unfold mellin
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [norm_smul]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
    congr 2
    norm_num
  have hy := hMb (M ^ 2)
  have hsq : ‖mqF (1/2 + ((M ^ 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hy 2
  unfold mqF at hsq
  have hre : (1/2 + ((M ^ 2 : ℝ) : ℂ) * Complex.I).re = 1/2 := by
    simp [-Complex.ofReal_pow]
  have him : (1/2 + ((M ^ 2 : ℝ) : ℂ) * Complex.I).im = M ^ 2 := by
    simp [-Complex.ofReal_pow]
  rw [norm_mul, mul_pow, mqGamma_half, mqPhi_norm, hre, him] at hsq
  set Y : ℝ := M ^ 2 with hY
  have hY0 : 0 ≤ Y := sq_nonneg M
  have hpY : 0 ≤ Real.pi * Y := mul_nonneg Real.pi_pos.le hY0
  have hch : Real.cosh (Real.pi * Y) ≤ Real.exp (Real.pi * Y) := by
    rw [Real.cosh_eq]
    have := Real.exp_le_exp.mpr (by linarith : -(Real.pi * Y) ≤ Real.pi * Y)
    linarith
  have e1 : Real.exp (Real.pi * (3/2 - 1/2) * Y) ^ 2 =
      Real.exp (Real.pi * Y) * Real.exp (Real.pi * Y) := by
    rw [pow_two]; congr 2 <;> ring
  rw [e1, div_mul_eq_mul_div, div_le_iff₀ (Real.cosh_pos _)] at hsq
  have hE := Real.exp_pos (Real.pi * Y)
  have h7 : Real.pi * (Real.exp (Real.pi * Y) * Real.exp (Real.pi * Y)) ≤
      Y * Real.exp (Real.pi * Y) := hsq.trans (mul_le_mul_of_nonneg_left hch hY0)
  rw [← mul_assoc] at h7
  have h8 := le_of_mul_le_mul_right h7 hE
  have h9 := Real.add_one_le_exp (Real.pi * Y)
  have h10 := Real.pi_gt_three
  nlinarith

end Mo154533Corrected

open OMA.S_mo_154533 Mo154533Corrected Complex Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154533.main) := by
  intro H
  have h := H mqPhi Set.univ 1 2 2 isOpen_univ isConnected_univ mqPhi_diff.differentiableOn
    (Set.mem_univ _) (Set.subset_univ _) zero_le_one one_lt_two ?_ (3/2) (by norm_num) (by norm_num)
  · refine mqNoLimit (mqPhi 0) (h.congr fun x => ?_)
    unfold mellinInv mqF
    rw [← Complex.coe_smul, smul_eq_mul]
    push_cast
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul]
    ring
  · intro s h1 h2
    rw [mqPhi_norm]
    have h3 : Real.exp (Real.pi * (3/2 - s.re) * s.im) ≤ Real.exp (Real.pi / 2 * |s.im|) := by
      refine Real.exp_le_exp.mpr ?_
      have h4 : (3/2 - s.re) * s.im ≤ 1/2 * |s.im| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_le]; constructor <;> linarith
      have h5 := mul_le_mul_of_nonneg_left h4 Real.pi_pos.le
      linarith
    have h6 := Real.exp_pos (Real.pi / 2 * |s.im|)
    linarith
