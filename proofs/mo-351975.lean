import OMAStatements.S_mo_351975

import Mathlib

/-!
# MO 351975: the series of J_0(n) converges to 3/2

With D_N(t) = Σ_{n ≤ N} cos(nt): Σ_{n ≤ N} J_0(n) = (2/π) ∫_0^(π/2) D_N(sin θ) dθ = (2/π) ∫_0^1 D_N(t) w(t) dt, w(t) = 1/√(1 − t²)
(substitution θ = arcsin t, done from the t side). Since 2 sin(t/2) D_N(t) = sin(t/2) + sin((N + 1/2)t) and ∫_0^π D_N = π,
Σ_{n ≤ N} J_0(n) = 3/2 + (2/π)(∫_0^1 sin((N + 1/2)t) φ1(t) dt − ∫_1^π sin((N + 1/2)t) φ2(t) dt), φ1 = (w − 1)/(2 sin(t/2)),
φ2 = 1/(2 sin(t/2)). φ1 is integrable (|φ1| ≤ (π/2) w) and φ2 is continuous, so both integrals tend to 0 by the
Riemann-Lebesgue lemma.
-/

namespace Mo351975Corrected
open OMA.S_mo_351975

theorem p505_rl (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hf : MeasureTheory.IntegrableOn f (Set.Ioc a b)) :
    Filter.Tendsto (fun N : ℕ => ∫ t in a..b, Real.sin (((N : ℝ) + 1 / 2) * t) * f t)
      Filter.atTop (nhds 0) := by
  have hFi : MeasureTheory.Integrable (fun v : ℝ => ((Set.indicator (Set.Ioc a b) f v : ℝ) : ℂ)) :=
    (hf.integrable_indicator measurableSet_Ioc).ofReal
  have h1 := tendsto_integral_exp_inner_smul_cocompact
    (fun v : ℝ => ((Set.indicator (Set.Ioc a b) f v : ℝ) : ℂ))
  have h2 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1 / 2) / (2 * Real.pi)) Filter.atTop
      (Filter.cocompact ℝ) := by
    refine Filter.Tendsto.mono_right ?_ atTop_le_cocompact
    refine Filter.Tendsto.atTop_div_const (by positivity) ?_
    exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h3 := (Complex.continuous_im.tendsto 0).comp (h1.comp h2)
  have h4 : ∀ N : ℕ, (∫ t in a..b, Real.sin (((N : ℝ) + 1 / 2) * t) * f t) =
      -(Complex.im ∘ (fun w : ℝ => ∫ v : ℝ, Real.fourierChar (-(inner ℝ v w)) •
        ((Set.indicator (Set.Ioc a b) f v : ℝ) : ℂ)) ∘
        (fun N : ℕ => ((N : ℝ) + 1 / 2) / (2 * Real.pi))) N := by
    intro N
    simp only [Function.comp_apply]
    have hi := integral_im (𝕜 := ℂ) ((Real.fourierIntegral_convergent_iff
      (((N : ℝ) + 1 / 2) / (2 * Real.pi))).2 hFi)
    simp only [RCLike.im_to_complex] at hi
    rw [← hi]
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have harg : 2 * Real.pi * -(((N : ℝ) + 1 / 2) / (2 * Real.pi) * v) = -(((N : ℝ) + 1 / 2) * v) := by
      have e : 2 * Real.pi * -(((N : ℝ) + 1 / 2) / (2 * Real.pi) * v) =
          -(((N : ℝ) + 1 / 2) * v) * ((2 * Real.pi) / (2 * Real.pi)) := by ring
      rw [e, div_self (mul_ne_zero two_ne_zero hpi), mul_one]
    simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.exp_ofReal_mul_I_im,
      harg, Real.sin_neg]
    by_cases hv : v ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]; ring
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv]; ring
  have h5 : Filter.Tendsto (fun N : ℕ => -(Complex.im ∘ (fun w : ℝ => ∫ v : ℝ, Real.fourierChar (-(inner ℝ v w)) •
        ((Set.indicator (Set.Ioc a b) f v : ℝ) : ℂ)) ∘
        (fun N : ℕ => ((N : ℝ) + 1 / 2) / (2 * Real.pi))) N) Filter.atTop (nhds 0) := by
    have := h3.neg
    rw [Complex.zero_im, neg_zero] at this
    exact this
  exact h5.congr (fun N => (h4 N).symm)

theorem p505_w_int : IntervalIntegrable (fun t : ℝ => 1 / √(1 - t ^ 2)) MeasureTheory.volume 0 1 := by
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := Real.arcsin)
    Real.continuous_arcsin.continuousOn ?_ ?_
  · intro x hx
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
    exact Real.hasDerivAt_arcsin (by linarith [hx.1]) (ne_of_lt hx.2)
  · intro x _
    exact div_nonneg zero_le_one (Real.sqrt_nonneg _)

theorem p505_w_val : ∫ t in (0 : ℝ)..1, 1 / √(1 - t ^ 2) = Real.pi / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one Real.continuous_arcsin.continuousOn
    (fun x hx => Real.hasDerivAt_arcsin (by linarith [hx.1]) (ne_of_lt hx.2)) p505_w_int,
    Real.arcsin_one, Real.arcsin_zero, sub_zero]

theorem p505_subst (F : ℝ → ℝ) (hF : Continuous F) :
    ∫ t in (0 : ℝ)..1, F t * (1 / √(1 - t ^ 2)) = ∫ θ in (0 : ℝ)..(Real.pi / 2), F (Real.sin θ) := by
  have hw : MeasureTheory.IntegrableOn (fun t : ℝ => 1 / √(1 - t ^ 2)) (Set.Icc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 p505_w_int
  have hg : Continuous (fun θ : ℝ => F (Real.sin θ)) := hF.comp Real.continuous_sin
  have hg2 : MeasureTheory.IntegrableOn
      (fun x : ℝ => ((fun θ : ℝ => F (Real.sin θ)) ∘ Real.arcsin) x * (1 / √(1 - x ^ 2))) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact MeasureTheory.IntegrableOn.continuousOn_mul (hg.comp Real.continuous_arcsin).continuousOn hw
      isCompact_Icc
  have h := intervalIntegral.integral_comp_mul_deriv''' (a := 0) (b := 1) (f := Real.arcsin)
    (f' := fun t : ℝ => 1 / √(1 - t ^ 2)) (g := fun θ : ℝ => F (Real.sin θ))
    Real.continuous_arcsin.continuousOn
    (fun x hx => (Real.hasDerivAt_arcsin
      (by rw [min_eq_left zero_le_one] at hx; linarith [hx.1])
      (by rw [max_eq_right zero_le_one] at hx; exact ne_of_lt hx.2)).hasDerivWithinAt)
    hg.continuousOn
    (hg.continuousOn.integrableOn_compact (isCompact_uIcc.image Real.continuous_arcsin))
    hg2
  rw [Real.arcsin_zero, Real.arcsin_one] at h
  rw [← h]
  refine intervalIntegral.integral_congr (fun t ht => ?_)
  rw [Set.uIcc_of_le zero_le_one] at ht
  simp only [Function.comp_apply]
  rw [Real.sin_arcsin (by linarith [ht.1]) ht.2]

theorem p505_dir (N : ℕ) (t : ℝ) :
    2 * Real.sin (t / 2) * ∑ n ∈ Finset.range (N + 1), Real.cos ((n : ℝ) * t) =
      Real.sin (t / 2) + Real.sin (((N : ℝ) + 1 / 2) * t) := by
  induction N with
  | zero =>
    have e : (((0 : ℕ) : ℝ) + 1 / 2) * t = t / 2 := by rw [Nat.cast_zero]; ring
    rw [Finset.sum_range_one, e, Nat.cast_zero, zero_mul, Real.cos_zero]; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have e1 : (((k + 1 : ℕ) : ℝ) + 1 / 2) * t = ((k + 1 : ℕ) : ℝ) * t + t / 2 := by ring
    have e2 : ((k : ℝ) + 1 / 2) * t = ((k + 1 : ℕ) : ℝ) * t - t / 2 := by rw [Nat.cast_add, Nat.cast_one]; ring
    rw [e1, e2, Real.sin_add, Real.sin_sub]; ring

theorem p505_intcos (n : ℕ) :
    ∫ t in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * t) = if n = 0 then Real.pi else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, if_true, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one]
  · rw [if_neg hn, intervalIntegral.integral_comp_mul_left (f := Real.cos) (Nat.cast_ne_zero.2 hn),
      integral_cos, mul_zero, Real.sin_zero, Real.sin_nat_mul_pi, sub_zero, smul_zero]

theorem p505_intD (N : ℕ) :
    ∫ t in (0 : ℝ)..Real.pi, ∑ n ∈ Finset.range (N + 1), Real.cos ((n : ℝ) * t) = Real.pi := by
  have hi : ∀ n ∈ Finset.range (N + 1),
      IntervalIntegrable (fun t : ℝ => Real.cos ((n : ℝ) * t)) MeasureTheory.volume 0 Real.pi :=
    fun n _ => Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_finsetSum hi]
  rw [Finset.sum_congr rfl (fun n _ => p505_intcos n),
    Finset.sum_ite_eq' (Finset.range (N + 1)) 0 (fun _ => Real.pi),
    if_pos (Finset.mem_range.2 (Nat.succ_pos N))]

theorem p505_sum (N : ℕ) : ∑ n ∈ Finset.range (N + 1), J0 (n : ℝ) =
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ∑ n ∈ Finset.range (N + 1), Real.cos ((n : ℝ) * Real.sin θ) := by
  have hc : Continuous (fun θ : ℝ => ∑ n ∈ Finset.range (N + 1), Real.cos ((n : ℝ) * Real.sin θ)) :=
    continuous_finsetSum _ (fun n _ => by fun_prop)
  have h1 : ∑ n ∈ Finset.range (N + 1), J0 (n : ℝ) = (1 / Real.pi) *
      ∫ θ in (0 : ℝ)..Real.pi, ∑ n ∈ Finset.range (N + 1), Real.cos ((n : ℝ) * Real.sin θ) := by
    unfold J0
    have hi : ∀ n ∈ Finset.range (N + 1), IntervalIntegrable
        (fun θ : ℝ => Real.cos ((n : ℝ) * Real.sin θ)) MeasureTheory.volume 0 Real.pi :=
      fun n _ => Continuous.intervalIntegrable (by fun_prop) _ _
    rw [← Finset.mul_sum, intervalIntegral.integral_finsetSum hi]
  have h2 : ∫ θ in (Real.pi / 2)..Real.pi, ∑ n ∈ Finset.range (N + 1), Real.cos ((n : ℝ) * Real.sin θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), ∑ n ∈ Finset.range (N + 1), Real.cos ((n : ℝ) * Real.sin θ) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2)
      (fun θ : ℝ => ∑ n ∈ Finset.range (N + 1), Real.cos ((n : ℝ) * Real.sin θ)) Real.pi
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    simp only [Real.sin_pi_sub]
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (Real.pi / 2))
    (hc.intervalIntegrable (Real.pi / 2) Real.pi), h2]
  ring

theorem p505_phi1 : MeasureTheory.IntegrableOn
    (fun t : ℝ => (1 / √(1 - t ^ 2) - 1) * (1 / (2 * Real.sin (t / 2)))) (Set.Ioc 0 1) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hw : MeasureTheory.IntegrableOn (fun t : ℝ => Real.pi / 2 * (1 / √(1 - t ^ 2))) (Set.Ioo 0 1) :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 p505_w_int).mono_set
      Set.Ioo_subset_Ioc_self).const_mul _
  have hm : Measurable (fun t : ℝ => (1 / √(1 - t ^ 2) - 1) * (1 / (2 * Real.sin (t / 2)))) := by
    fun_prop
  refine MeasureTheory.Integrable.mono' hw hm.aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
  have hs0 : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 (by nlinarith [ht.1, ht.2])
  have hs2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith [ht.1, ht.2])
  generalize √(1 - t ^ 2) = s at hs0 hs2 ⊢
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg t]
  have hst : 1 - t ≤ s := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_pos (sub_pos.2 h) (add_pos (sub_pos.2 ht.2) hs0), mul_pos ht.1 (sub_pos.2 ht.2)]
  have hsin : t / Real.pi ≤ Real.sin (t / 2) := by
    have h := Real.mul_le_sin (x := t / 2) (by linarith [ht.1]) (by linarith [ht.2, Real.two_le_pi])
    calc t / Real.pi = 2 / Real.pi * (t / 2) := by ring
      _ ≤ Real.sin (t / 2) := h
  have hsinpos : 0 < Real.sin (t / 2) := lt_of_lt_of_le (div_pos ht.1 Real.pi_pos) hsin
  have h1 : 0 ≤ 1 / s - 1 := by
    rw [sub_nonneg, le_div_iff₀ hs0]; linarith
  have h2 : 1 / s - 1 ≤ t / s := by
    have h : (1 / s - 1) * s ≤ t / s * s := by
      rw [sub_mul, div_mul_cancel₀ _ hs0.ne', div_mul_cancel₀ _ hs0.ne']; linarith
    exact le_of_mul_le_mul_right h hs0
  have h3 : 1 / (2 * Real.sin (t / 2)) ≤ Real.pi / (2 * t) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith [ht.1])]
    have h := (div_le_iff₀ Real.pi_pos).1 hsin
    linarith
  have h4 : 0 ≤ 1 / (2 * Real.sin (t / 2)) := div_nonneg zero_le_one (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h4)]
  calc (1 / s - 1) * (1 / (2 * Real.sin (t / 2))) ≤ t / s * (Real.pi / (2 * t)) :=
        mul_le_mul h2 h3 h4 (div_nonneg ht.1.le hs0.le)
    _ = Real.pi / 2 * (1 / s) := by
        have ht0 : t ≠ 0 := ht.1.ne'
        have hs0' : s ≠ 0 := hs0.ne'
        rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hs0' (mul_ne_zero two_ne_zero ht0))
          (mul_ne_zero two_ne_zero hs0')]
        ring

theorem p505_phi2 : MeasureTheory.IntegrableOn
    (fun t : ℝ => 1 / (2 * Real.sin (t / 2))) (Set.Ioc 1 Real.pi) := by
  refine MeasureTheory.IntegrableOn.mono_set (ContinuousOn.integrableOn_Icc ?_) Set.Ioc_subset_Icc_self
  refine ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop)) ?_
  intro t ht
  have h := Real.sin_pos_of_pos_of_lt_pi (x := t / 2) (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
  exact mul_ne_zero two_ne_zero h.ne'

theorem p505_pt (N : ℕ) (t : ℝ) (h : Real.sin (t / 2) ≠ 0) :
    ∑ n ∈ Finset.range (N + 1), Real.cos ((n : ℝ) * t) =
      1 / 2 + Real.sin (((N : ℝ) + 1 / 2) * t) * (1 / (2 * Real.sin (t / 2))) := by
  have h1 : ∑ n ∈ Finset.range (N + 1), Real.cos ((n : ℝ) * t) =
      (Real.sin (t / 2) + Real.sin (((N : ℝ) + 1 / 2) * t)) / (2 * Real.sin (t / 2)) :=
    eq_div_of_mul_eq (mul_ne_zero two_ne_zero h) (by rw [← p505_dir N t]; ring)
  have h2 : Real.sin (t / 2) / (2 * Real.sin (t / 2)) = 1 / 2 := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero h) two_ne_zero]; ring
  rw [h1, add_div, h2, mul_one_div]

theorem p505_key (N : ℕ) : ∑ n ∈ Finset.range (N + 1), J0 (n : ℝ) = 3 / 2 + 2 / Real.pi *
    ((∫ t in (0 : ℝ)..1, Real.sin (((N : ℝ) + 1 / 2) * t) *
        ((1 / √(1 - t ^ 2) - 1) * (1 / (2 * Real.sin (t / 2))))) -
      ∫ t in (1 : ℝ)..Real.pi, Real.sin (((N : ℝ) + 1 / 2) * t) * (1 / (2 * Real.sin (t / 2)))) := by
  have hD : Continuous (fun t : ℝ => ∑ n ∈ Finset.range (N + 1), Real.cos ((n : ℝ) * t)) :=
    continuous_finsetSum _ (fun n _ => by fun_prop)
  have hsc : Continuous (fun t : ℝ => Real.sin (((N : ℝ) + 1 / 2) * t)) := by fun_prop
  have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hX := p505_subst _ hD
  have hDw : IntervalIntegrable (fun t : ℝ => (∑ n ∈ Finset.range (N + 1), Real.cos ((n : ℝ) * t)) *
      (1 / √(1 - t ^ 2))) MeasureTheory.volume 0 1 := p505_w_int.continuousOn_mul hD.continuousOn
  have hphi1 : IntervalIntegrable (fun t : ℝ => Real.sin (((N : ℝ) + 1 / 2) * t) *
      ((1 / √(1 - t ^ 2) - 1) * (1 / (2 * Real.sin (t / 2))))) MeasureTheory.volume 0 1 :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 p505_phi1).continuousOn_mul
      hsc.continuousOn
  have hphi2 : IntervalIntegrable (fun t : ℝ => Real.sin (((N : ℝ) + 1 / 2) * t) *
      (1 / (2 * Real.sin (t / 2)))) MeasureTheory.volume 1 Real.pi :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi1).2 p505_phi2).continuousOn_mul hsc.continuousOn
  have hw2 : IntervalIntegrable (fun t : ℝ => (1 / √(1 - t ^ 2) - 1) / 2) MeasureTheory.volume 0 1 :=
    (p505_w_int.sub intervalIntegrable_const).div_const 2
  have hA : (∫ t in (0 : ℝ)..1, (∑ n ∈ Finset.range (N + 1), Real.cos ((n : ℝ) * t)) * (1 / √(1 - t ^ 2))) -
      (∫ t in (0 : ℝ)..1, ∑ n ∈ Finset.range (N + 1), Real.cos ((n : ℝ) * t)) =
      (Real.pi / 2 - 1) / 2 + ∫ t in (0 : ℝ)..1, Real.sin (((N : ℝ) + 1 / 2) * t) *
        ((1 / √(1 - t ^ 2) - 1) * (1 / (2 * Real.sin (t / 2)))) := by
    rw [← intervalIntegral.integral_sub hDw (hD.intervalIntegrable 0 1)]
    have hv : ∫ t in (0 : ℝ)..1, (1 / √(1 - t ^ 2) - 1) / 2 = (Real.pi / 2 - 1) / 2 := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub p505_w_int intervalIntegrable_const,
        p505_w_val, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    rw [← hv, ← intervalIntegral.integral_add hw2 hphi1]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le zero_le_one] at ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0]
      have e : (1 : ℝ) - 0 ^ 2 = 1 := by ring
      rw [e, Real.sqrt_one]; ring
    · have hs : Real.sin (t / 2) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2, Real.two_le_pi])).ne'
      rw [p505_pt N t hs]; ring
  have hB : (∫ t in (0 : ℝ)..1, ∑ n ∈ Finset.range (N + 1), Real.cos ((n : ℝ) * t)) +
      (∫ t in (1 : ℝ)..Real.pi, ∑ n ∈ Finset.range (N + 1), Real.cos ((n : ℝ) * t)) = Real.pi := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hD.intervalIntegrable 0 1)
      (hD.intervalIntegrable 1 Real.pi), p505_intD]
  have hC : (∫ t in (1 : ℝ)..Real.pi, ∑ n ∈ Finset.range (N + 1), Real.cos ((n : ℝ) * t)) =
      (Real.pi - 1) / 2 + ∫ t in (1 : ℝ)..Real.pi, Real.sin (((N : ℝ) + 1 / 2) * t) *
        (1 / (2 * Real.sin (t / 2))) := by
    have hv : ∫ _t in (1 : ℝ)..Real.pi, (1 / 2 : ℝ) = (Real.pi - 1) / 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hv, ← intervalIntegral.integral_add intervalIntegrable_const hphi2]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hpi1] at ht
    have hs : Real.sin (t / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])).ne'
    exact p505_pt N t hs
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [p505_sum, ← hX]
  have hfin : (∫ t in (0 : ℝ)..1, (∑ n ∈ Finset.range (N + 1), Real.cos ((n : ℝ) * t)) * (1 / √(1 - t ^ 2))) =
      3 * Real.pi / 4 + ((∫ t in (0 : ℝ)..1, Real.sin (((N : ℝ) + 1 / 2) * t) *
        ((1 / √(1 - t ^ 2) - 1) * (1 / (2 * Real.sin (t / 2))))) -
      ∫ t in (1 : ℝ)..Real.pi, Real.sin (((N : ℝ) + 1 / 2) * t) * (1 / (2 * Real.sin (t / 2)))) := by
    linarith
  have h3 : 2 / Real.pi * (3 * Real.pi / 4) = 3 / 2 := by
    rw [div_mul_eq_mul_div, div_eq_iff hpi]; ring
  rw [hfin, mul_add, h3]

theorem p505_lim : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), J0 (n : ℝ))
    Filter.atTop (nhds (3 / 2)) := by
  have h1 := p505_rl (fun t : ℝ => (1 / √(1 - t ^ 2) - 1) * (1 / (2 * Real.sin (t / 2)))) 0 1
    zero_le_one p505_phi1
  have h2 := p505_rl (fun t : ℝ => 1 / (2 * Real.sin (t / 2))) 1 Real.pi
    (by linarith [Real.two_le_pi]) p505_phi2
  have h3 := ((h1.sub h2).const_mul (2 / Real.pi)).const_add (3 / 2)
  rw [sub_zero, mul_zero, add_zero] at h3
  exact h3.congr (fun N => (p505_key N).symm)

end Mo351975Corrected

open OMA.S_mo_351975 Mo351975Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_351975.main := by
  have h := (Filter.tendsto_add_atTop_iff_nat (f := fun N : ℕ => ∑ n ∈ Finset.range N, J0 (n : ℝ)) 1).1
    p505_lim
  exact ⟨⟨3 / 2, h⟩, h⟩
