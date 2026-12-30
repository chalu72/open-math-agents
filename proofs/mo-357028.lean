import OMAStatements.S_mo_357028

import Mathlib

/-!
# mo-357028: optimal Poincaré constants on the unit square, cases i), ii), iii)

One-dimensional sharp inequalities from a Riccati weight c = −k·tan(k(y−m)): k²∫f² + [c f²] ≤ ∫f'².
Consequences: zero ends give π², zero mean gives π², equal end values with zero mean give 4π².
Case i): Dirichlet in y. Case ii): split u into its x-average (zero ends and zero mean in y: 4π²) and the rest
(zero mean in x: π², Dirichlet in y: π²). Case iii): the rest is periodic in x with zero mean (4π²) plus Dirichlet in y.
-/

namespace Mo357028Corrected
open OMA.S_mo_357028 MeasureTheory

theorem p567_cpar (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) (a b : ℝ) :
    Continuous (fun x => ∫ y in a..b, F x y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF a b

theorem p567_flip (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) :
    Continuous (Function.uncurry (fun y x => F x y)) :=
  hF.comp continuous_swap

theorem p567_sec1 (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) (x : ℝ) :
    Continuous (fun y => F x y) :=
  hF.comp (Continuous.prodMk continuous_const continuous_id)

theorem p567_sec2 (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) (y : ℝ) :
    Continuous (fun x => F x y) :=
  hF.comp (Continuous.prodMk continuous_id continuous_const)

theorem p567_swap (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) (a b c d : ℝ) (hcd : c ≤ d) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  simp only [intervalIntegral.integral_of_le hcd]
  apply MeasureTheory.intervalIntegral_integral_swap
  rw [MeasureTheory.Measure.prod_restrict]
  exact (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.Ioc_subset_Icc_self)

theorem p567_sq_sub (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ) :
    ∫ x in (0 : ℝ)..1, (g x - t) ^ 2 =
      (∫ x in (0 : ℝ)..1, g x ^ 2) - 2 * t * (∫ x in (0 : ℝ)..1, g x) + t ^ 2 := by
  have h1 : ∀ x, (g x - t) ^ 2 = g x ^ 2 - 2 * t * g x + t ^ 2 := fun x => by ring
  have i1 : IntervalIntegrable (fun x => g x ^ 2) MeasureTheory.volume 0 1 := (hg.pow 2).intervalIntegrable (μ := MeasureTheory.volume) _ _
  have i2 : IntervalIntegrable (fun x => 2 * t * g x) MeasureTheory.volume 0 1 :=
    (continuous_const.mul hg).intervalIntegrable (μ := MeasureTheory.volume) _ _
  have i3 : IntervalIntegrable (fun _ : ℝ => t ^ 2) MeasureTheory.volume 0 1 := continuous_const.intervalIntegrable (μ := MeasureTheory.volume) _ _
  simp only [h1]
  rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  simp only [sub_zero, one_smul]

theorem p567_var (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ x in (0 : ℝ)..1, (g x - ∫ z in (0 : ℝ)..1, g z) ^ 2 =
      (∫ x in (0 : ℝ)..1, g x ^ 2) - (∫ z in (0 : ℝ)..1, g z) ^ 2 := by
  rw [p567_sq_sub g hg]; ring

theorem p567_var_le (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ z in (0 : ℝ)..1, g z) ^ 2 ≤ ∫ x in (0 : ℝ)..1, g x ^ 2 := by
  have h := p567_var g hg
  have h0 : 0 ≤ ∫ x in (0 : ℝ)..1, (g x - ∫ z in (0 : ℝ)..1, g z) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun x _ => sq_nonneg _)
  linarith

theorem p567_ubar (U B : ℝ → ℝ → ℝ) (hU : Continuous (Function.uncurry U))
    (hB : Continuous (Function.uncurry B)) (hdy : ∀ x y, HasDerivAt (fun y => U x y) (B x y) y) (y : ℝ) :
    HasDerivAt (fun y => ∫ x in (0 : ℝ)..1, U x y) (∫ x in (0 : ℝ)..1, B x y) y := by
  have key : ∀ y, ∫ x in (0 : ℝ)..1, U x y =
      (∫ x in (0 : ℝ)..1, U x 0) + ∫ s in (0 : ℝ)..y, ∫ x in (0 : ℝ)..1, B x s := by
    intro y
    rw [p567_swap (fun s x => B x s) (p567_flip B hB) 0 y 0 1 zero_le_one]
    have h1 : ∀ x, ∫ s in (0 : ℝ)..y, B x s = U x y - U x 0 := fun x =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hdy x s)
        ((p567_sec1 B hB x).intervalIntegrable (μ := MeasureTheory.volume) _ _)
    simp only [h1]
    rw [intervalIntegral.integral_sub ((p567_sec2 U hU y).intervalIntegrable (μ := MeasureTheory.volume) _ _)
      ((p567_sec2 U hU 0).intervalIntegrable (μ := MeasureTheory.volume) _ _)]
    ring
  rw [funext key]
  exact ((p567_cpar (fun s x => B x s) (p567_flip B hB) 0 1).integral_hasStrictDerivAt 0 y).hasDerivAt.const_add _

theorem p567_dx (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ 1 u) (x y : ℝ) :
    HasDerivAt (fun x => u (x, y)) (fderiv ℝ u (x, y) (1, 0)) x :=
  ((hu.differentiable one_ne_zero (x, y)).hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

theorem p567_dy (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ 1 u) (x y : ℝ) :
    HasDerivAt (fun y => u (x, y)) (fderiv ℝ u (x, y) (0, 1)) y :=
  ((hu.differentiable one_ne_zero (x, y)).hasFDerivAt).comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

theorem p567_cU (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ 1 u) :
    Continuous (Function.uncurry (fun x y => u (x, y))) :=
  hu.continuous

theorem p567_cD (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ 1 u) (v : ℝ × ℝ) :
    Continuous (Function.uncurry (fun x y => fderiv ℝ u (x, y) v)) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem p567_cont (f f' : ℝ → ℝ) (hf : ∀ y, HasDerivAt f (f' y) y) : Continuous f :=
  continuous_iff_continuousAt.mpr (fun y => (hf y).continuousAt)

theorem p567_ricc (f f' c : ℝ → ℝ) (k p q : ℝ) (hpq : p ≤ q)
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : Continuous f')
    (hc : ∀ y ∈ Set.Icc p q, HasDerivAt c (-(k ^ 2 + c y ^ 2)) y) :
    k ^ 2 * (∫ y in p..q, f y ^ 2) + (c q * (f q * f q) - c p * (f p * f p)) ≤ ∫ y in p..q, f' y ^ 2 := by
  have hfc : Continuous f := p567_cont f f' hf
  have hd : ∀ y ∈ Set.uIcc p q, HasDerivAt (fun y => c y * (f y * f y))
      (-(k ^ 2 + c y ^ 2) * (f y * f y) + c y * (f' y * f y + f y * f' y)) y := by
    intro y hy
    rw [Set.uIcc_of_le hpq] at hy
    exact (hc y hy).fun_mul ((hf y).fun_mul (hf y))
  have hcc : ContinuousOn c (Set.uIcc p q) := by
    intro y hy
    rw [Set.uIcc_of_le hpq] at hy
    exact (hc y hy).continuousAt.continuousWithinAt
  have hfo : ContinuousOn f (Set.uIcc p q) := hfc.continuousOn
  have hfo' : ContinuousOn f' (Set.uIcc p q) := hf'.continuousOn
  have hint : IntervalIntegrable
      (fun y => -(k ^ 2 + c y ^ 2) * (f y * f y) + c y * (f' y * f y + f y * f' y)) MeasureTheory.volume p q := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  have hftc : ∫ y in p..q, (-(k ^ 2 + c y ^ 2) * (f y * f y) + c y * (f' y * f y + f y * f' y)) =
      c q * (f q * f q) - c p * (f p * f p) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have i1 : IntervalIntegrable (fun y => f' y ^ 2) MeasureTheory.volume p q := (hf'.pow 2).intervalIntegrable (μ := MeasureTheory.volume) _ _
  have i2 : IntervalIntegrable (fun y => k ^ 2 * f y ^ 2) MeasureTheory.volume p q :=
    (continuous_const.mul (hfc.pow 2)).intervalIntegrable (μ := MeasureTheory.volume) _ _
  have hmono : ∫ y in p..q, (-(k ^ 2 + c y ^ 2) * (f y * f y) + c y * (f' y * f y + f y * f' y)) ≤
      ∫ y in p..q, (f' y ^ 2 - k ^ 2 * f y ^ 2) := by
    apply intervalIntegral.integral_mono_on hpq hint (i1.sub i2)
    intro y _
    nlinarith [sq_nonneg (f' y - c y * f y)]
  rw [hftc, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul] at hmono
  linarith

theorem p567_tan (f f' : ℝ → ℝ) (k m p q : ℝ) (hpq : p ≤ q)
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : Continuous f')
    (hk : ∀ y ∈ Set.Icc p q, |k * (y - m)| < Real.pi / 2) :
    k ^ 2 * (∫ y in p..q, f y ^ 2) +
      (k * Real.tan (k * (p - m)) * f p ^ 2 - k * Real.tan (k * (q - m)) * f q ^ 2) ≤ ∫ y in p..q, f' y ^ 2 := by
  have hc : ∀ y ∈ Set.Icc p q, HasDerivAt (fun y => (-k) * Real.tan (k * (y - m)))
      (-(k ^ 2 + ((-k) * Real.tan (k * (y - m))) ^ 2)) y := by
    intro y hy
    have hcos : Real.cos (k * (y - m)) ≠ 0 := (Real.cos_pos_of_mem_Ioo (abs_lt.mp (hk y hy))).ne'
    have h1 : HasDerivAt (fun y : ℝ => k * (y - m)) (k * 1) y := ((hasDerivAt_id' y).sub_const m).const_mul k
    have h2 : HasDerivAt (fun y => Real.tan (k * (y - m))) (1 / Real.cos (k * (y - m)) ^ 2 * (k * 1)) y :=
      HasDerivAt.comp (h₂ := Real.tan) (h := fun y => k * (y - m)) y (Real.hasDerivAt_tan hcos) h1
    have h3 := h2.const_mul (-k)
    have e : 1 / Real.cos (k * (y - m)) ^ 2 = 1 + Real.tan (k * (y - m)) ^ 2 := by
      rw [← Real.inv_one_add_tan_sq hcos, one_div, inv_inv]
    refine h3.congr_deriv ?_
    rw [e]
    ring
  have h := p567_ricc f f' (fun y => (-k) * Real.tan (k * (y - m))) k p q hpq hf hf' hc
  beta_reduce at h
  linarith

theorem p567_lim (A B K : ℝ) (hK : 0 < K) (h : ∀ k ∈ Set.Ioo 0 K, k ^ 2 * B ≤ A) : K ^ 2 * B ≤ A := by
  have hcl : IsClosed {k : ℝ | k ^ 2 * B ≤ A} := isClosed_le (by fun_prop) continuous_const
  have hsub : closure (Set.Ioo 0 K) ⊆ {k : ℝ | k ^ 2 * B ≤ A} := closure_minimal h hcl
  rw [closure_Ioo hK.ne] at hsub
  exact hsub (Set.right_mem_Icc.mpr hK.le)

theorem p567_half (f f' : ℝ → ℝ) (p q : ℝ) (hpq : p < q)
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : Continuous f') (h0 : f p = 0 ∨ f q = 0) :
    (Real.pi / (2 * (q - p))) ^ 2 * (∫ y in p..q, f y ^ 2) ≤ ∫ y in p..q, f' y ^ 2 := by
  have hL : 0 < q - p := sub_pos.mpr hpq
  apply p567_lim _ _ _ (div_pos Real.pi_pos (by linarith))
  intro k hk
  have hkL : k * (q - p) < Real.pi / 2 := by
    have h2 := hk.2
    rw [lt_div_iff₀ (by linarith)] at h2
    linarith
  have hk0 : 0 ≤ k := hk.1.le
  rcases h0 with h0 | h0
  · have hb : ∀ y ∈ Set.Icc p q, |k * (y - q)| < Real.pi / 2 := by
      intro y hy
      rw [abs_lt]
      constructor <;>
        linarith [mul_nonneg hk0 (sub_nonneg.mpr hy.1), mul_nonneg hk0 (sub_nonneg.mpr hy.2), Real.pi_pos]
    have h := p567_tan f f' k q p q hpq.le hf hf' hb
    have t0 : Real.tan (k * (q - q)) = 0 := by rw [sub_self, mul_zero, Real.tan_zero]
    rw [t0, h0] at h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, sub_zero, add_zero] at h
    exact h
  · have hb : ∀ y ∈ Set.Icc p q, |k * (y - p)| < Real.pi / 2 := by
      intro y hy
      rw [abs_lt]
      constructor <;>
        linarith [mul_nonneg hk0 (sub_nonneg.mpr hy.1), mul_nonneg hk0 (sub_nonneg.mpr hy.2), Real.pi_pos]
    have h := p567_tan f f' k p p q hpq.le hf hf' hb
    have t0 : Real.tan (k * (p - p)) = 0 := by rw [sub_self, mul_zero, Real.tan_zero]
    rw [t0, h0] at h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, sub_zero, add_zero] at h
    exact h

theorem p567_dg (f f' : ℝ → ℝ) (p q : ℝ) (hpq : p < q)
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : Continuous f') (hp : f p = 0) (hq : f q = 0) :
    (Real.pi / (q - p)) ^ 2 * (∫ y in p..q, f y ^ 2) ≤ ∫ y in p..q, f' y ^ 2 := by
  have hfc : Continuous f := p567_cont f f' hf
  have h1 := p567_half f f' p ((p + q) / 2) (by linarith) hf hf' (Or.inl hp)
  have h2 := p567_half f f' ((p + q) / 2) q (by linarith) hf hf' (Or.inr hq)
  have e1 : 2 * ((p + q) / 2 - p) = q - p := by ring
  have e2 : 2 * (q - (p + q) / 2) = q - p := by ring
  rw [e1] at h1
  rw [e2] at h2
  have c2 : Continuous (fun y => f y ^ 2) := hfc.pow 2
  have d2 : Continuous (fun y => f' y ^ 2) := hf'.pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals (c2.intervalIntegrable (μ := MeasureTheory.volume) p ((p + q) / 2))
      (c2.intervalIntegrable (μ := MeasureTheory.volume) _ q),
    ← intervalIntegral.integral_add_adjacent_intervals (d2.intervalIntegrable (μ := MeasureTheory.volume) p ((p + q) / 2))
      (d2.intervalIntegrable (μ := MeasureTheory.volume) _ q), mul_add]
  linarith

theorem p567_shift (f : ℝ → ℝ) (hfc : Continuous f) (t K A : ℝ) (hK : 0 ≤ K)
    (hm : ∫ y in (0 : ℝ)..1, f y = 0)
    (h : K * (∫ y in (0 : ℝ)..1, (f y - t) ^ 2) ≤ A) : K * (∫ y in (0 : ℝ)..1, f y ^ 2) ≤ A := by
  rw [p567_sq_sub f hfc t, hm] at h
  nlinarith [mul_nonneg hK (sq_nonneg t)]

theorem p567_split3 (g : ℝ → ℝ) (hg : Continuous g) (a b : ℝ) :
    ∫ y in (0 : ℝ)..1, g y = (∫ y in (0 : ℝ)..a, g y) + (∫ y in a..b, g y) + ∫ y in b..1, g y := by
  rw [intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ := MeasureTheory.volume) _ _) (hg.intervalIntegrable (μ := MeasureTheory.volume) _ _),
    intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ := MeasureTheory.volume) _ _) (hg.intervalIntegrable (μ := MeasureTheory.volume) _ _)]

theorem p567_N (f f' : ℝ → ℝ) (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : Continuous f')
    (hm : ∫ y in (0 : ℝ)..1, f y = 0) :
    Real.pi ^ 2 * (∫ y in (0 : ℝ)..1, f y ^ 2) ≤ ∫ y in (0 : ℝ)..1, f' y ^ 2 := by
  have hfc : Continuous f := p567_cont f f' hf
  apply p567_shift f hfc (f (1 / 2)) _ _ (sq_nonneg _) hm
  have hg : ∀ y, HasDerivAt (fun y => f y - f (1 / 2)) (f' y) y := fun y => (hf y).sub_const _
  have h1 := p567_half (fun y => f y - f (1 / 2)) f' 0 (1 / 2) (by norm_num1) hg hf' (Or.inr (sub_self _))
  have h2 := p567_half (fun y => f y - f (1 / 2)) f' (1 / 2) 1 (by norm_num1) hg hf' (Or.inl (sub_self _))
  have e1 : Real.pi / (2 * (1 / 2 - 0)) = Real.pi := by ring
  have e2 : Real.pi / (2 * (1 - 1 / 2)) = Real.pi := by ring
  rw [e1] at h1
  rw [e2] at h2
  have hgc : Continuous (fun y => (f y - f (1 / 2)) ^ 2) := by fun_prop
  rw [p567_split3 (fun y => (f y - f (1 / 2)) ^ 2) hgc 0 (1 / 2), p567_split3 (fun y => f' y ^ 2) (hf'.pow 2) 0 (1 / 2)]
  simp only [intervalIntegral.integral_same, zero_add]
  rw [mul_add]
  linarith

theorem p567_absb (k z : ℝ) (hk : 0 ≤ k) (hk4 : k * (1 / 4) < Real.pi / 2) (h1 : -(1 / 4) ≤ z) (h2 : z ≤ 1 / 4) :
    |k * z| < Real.pi / 2 := by
  rw [abs_lt]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h1 hk, mul_le_mul_of_nonneg_left h2 hk]

theorem p567_P (f f' : ℝ → ℝ) (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : Continuous f')
    (h01 : f 0 = f 1) (hm : ∫ y in (0 : ℝ)..1, f y = 0) :
    (2 * Real.pi) ^ 2 * (∫ y in (0 : ℝ)..1, f y ^ 2) ≤ ∫ y in (0 : ℝ)..1, f' y ^ 2 := by
  have hfc : Continuous f := p567_cont f f' hf
  obtain ⟨c, hc, hcz⟩ : ∃ c ∈ Set.Icc (0 : ℝ) (1 / 2), f (c + 1 / 2) - f c = 0 := by
    have hh : Continuous (fun x => f (x + 1 / 2) - f x) := by fun_prop
    have hiv := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1 / 2) hh.continuousOn
    have e : f ((1 : ℝ) / 2 + 1 / 2) = f 0 := by
      rw [h01, show ((1 : ℝ) / 2 + 1 / 2) = 1 by norm_num1]
    have h0 : (0 : ℝ) ∈ Set.uIcc (f (0 + 1 / 2) - f 0) (f ((1 : ℝ) / 2 + 1 / 2) - f (1 / 2)) := by
      rw [e, zero_add, Set.mem_uIcc]
      rcases le_total (f (1 / 2)) (f 0) with h | h
      · left
        constructor <;> linarith
      · right
        constructor <;> linarith
    obtain ⟨c, hc, hcz⟩ := hiv h0
    rw [Set.uIcc_of_le (by norm_num1)] at hc
    exact ⟨c, hc, hcz⟩
  apply p567_shift f hfc (f c) _ _ (sq_nonneg _) hm
  have hg : ∀ y, HasDerivAt (fun y => f y - f c) (f' y) y := fun y => (hf y).sub_const _
  have z1 : f (c + 1 / 2) - f c = 0 := hcz
  have h1 := p567_dg (fun y => f y - f c) f' c (c + 1 / 2) (by linarith) hg hf' (sub_self _) z1
  have e1 : Real.pi / (c + 1 / 2 - c) = 2 * Real.pi := by ring
  rw [e1] at h1
  have h2 : (2 * Real.pi) ^ 2 * ((∫ y in (c + 1 / 2)..1, (f y - f c) ^ 2) + ∫ y in (0 : ℝ)..c, (f y - f c) ^ 2) ≤
      (∫ y in (c + 1 / 2)..1, f' y ^ 2) + ∫ y in (0 : ℝ)..c, f' y ^ 2 := by
    apply p567_lim _ _ _ (by positivity)
    intro k hk
    have hk0 : 0 ≤ k := hk.1.le
    have hk4 : k * (1 / 4) < Real.pi / 2 := by linarith [hk.2]
    have ba : ∀ y ∈ Set.Icc (c + 1 / 2) 1, |k * (y - (c + 3 / 4))| < Real.pi / 2 := fun y hy =>
      p567_absb k _ hk0 hk4 (by linarith [hy.1]) (by linarith [hy.2, hc.1])
    have bb : ∀ y ∈ Set.Icc (0 : ℝ) c, |k * (y - (c - 1 / 4))| < Real.pi / 2 := fun y hy =>
      p567_absb k _ hk0 hk4 (by linarith [hy.1, hc.2]) (by linarith [hy.2])
    have ha := p567_tan (fun y => f y - f c) f' k (c + 3 / 4) (c + 1 / 2) 1 (by linarith [hc.2]) hg hf' ba
    have hb := p567_tan (fun y => f y - f c) f' k (c - 1 / 4) 0 c hc.1 hg hf' bb
    beta_reduce at ha hb
    have e3 : k * (1 - (c + 3 / 4)) = k * (0 - (c - 1 / 4)) := by ring
    have z2 : f c - f c = 0 := sub_self _
    rw [z1, e3, ← h01] at ha
    rw [z2] at hb
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, zero_sub] at ha hb
    linarith
  have hgc : Continuous (fun y => (f y - f c) ^ 2) := by fun_prop
  rw [p567_split3 (fun y => (f y - f c) ^ 2) hgc c (c + 1 / 2), p567_split3 (fun y => f' y ^ 2) (hf'.pow 2) c (c + 1 / 2)]
  linarith

theorem p567_cpar2 (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) :
    Continuous (fun y => ∫ x in (0 : ℝ)..1, F x y) :=
  p567_cpar (fun y x => F x y) (p567_flip F hF) 0 1

theorem p567_mz (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ x in (0 : ℝ)..1, (g x - ∫ z in (0 : ℝ)..1, g z) = 0 := by
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable (μ := MeasureTheory.volume) _ _) (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) _ _),
    intervalIntegral.integral_const]
  simp only [sub_zero, one_smul, sub_self]

theorem p567_zero (U : ℝ → ℝ → ℝ) (y0 : ℝ) (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, U x y0 = 0) :
    ∫ x in (0 : ℝ)..1, U x y0 = 0 := by
  have e := intervalIntegral.integral_congr (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1)
    (f := fun x => U x y0) (g := fun _ => (0 : ℝ))
    (by
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact h x hx)
  rw [e]
  exact intervalIntegral.integral_zero

theorem p567_int_lin (K : ℝ) (a b c : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    ∫ y in (0 : ℝ)..1, (K * (a y - b y) + c y) =
      K * ((∫ y in (0 : ℝ)..1, a y) - ∫ y in (0 : ℝ)..1, b y) + ∫ y in (0 : ℝ)..1, c y := by
  have hab : Continuous (fun y => a y - b y) := ha.sub hb
  have hK : Continuous (fun y => K * (a y - b y)) := continuous_const.mul hab
  rw [intervalIntegral.integral_add (hK.intervalIntegrable (μ := MeasureTheory.volume) _ _) (hc.intervalIntegrable (μ := MeasureTheory.volume) _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (ha.intervalIntegrable (μ := MeasureTheory.volume) _ _) (hb.intervalIntegrable (μ := MeasureTheory.volume) _ _)]

theorem p567_int_lin2 (K : ℝ) (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) :
    ∫ y in (0 : ℝ)..1, (K * (a y - b y)) =
      K * ((∫ y in (0 : ℝ)..1, a y) - ∫ y in (0 : ℝ)..1, b y) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (ha.intervalIntegrable (μ := MeasureTheory.volume) _ _) (hb.intervalIntegrable (μ := MeasureTheory.volume) _ _)]

theorem p567_Esplit (A B : ℝ → ℝ → ℝ) (hA : Continuous (Function.uncurry A)) (hB : Continuous (Function.uncurry B)) :
    ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (A x y ^ 2 + B x y ^ 2) =
      (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, A x y ^ 2) + ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, B x y ^ 2 := by
  have cA2 : Continuous (Function.uncurry (fun x y => A x y ^ 2)) := hA.pow 2
  have cB2 : Continuous (Function.uncurry (fun x y => B x y ^ 2)) := hB.pow 2
  have h : ∀ y, ∫ x in (0 : ℝ)..1, (A x y ^ 2 + B x y ^ 2) =
      (∫ x in (0 : ℝ)..1, A x y ^ 2) + ∫ x in (0 : ℝ)..1, B x y ^ 2 := by
    intro y
    have s1 : Continuous (fun x => A x y ^ 2) := p567_sec2 _ cA2 y
    have s2 : Continuous (fun x => B x y ^ 2) := p567_sec2 _ cB2 y
    exact intervalIntegral.integral_add (s1.intervalIntegrable (μ := MeasureTheory.volume) _ _) (s2.intervalIntegrable (μ := MeasureTheory.volume) _ _)
  simp only [h]
  have c1 : Continuous (fun y => ∫ x in (0 : ℝ)..1, A x y ^ 2) := p567_cpar2 _ cA2
  have c2 : Continuous (fun y => ∫ x in (0 : ℝ)..1, B x y ^ 2) := p567_cpar2 _ cB2
  exact intervalIntegral.integral_add (c1.intervalIntegrable (μ := MeasureTheory.volume) _ _) (c2.intervalIntegrable (μ := MeasureTheory.volume) _ _)

theorem p567_caseI (U A B : ℝ → ℝ → ℝ) (hU : Continuous (Function.uncurry U))
    (hA : Continuous (Function.uncurry A)) (hB : Continuous (Function.uncurry B))
    (hdy : ∀ x y, HasDerivAt (fun y => U x y) (B x y) y)
    (hz : ∀ x ∈ Set.Icc (0 : ℝ) 1, U x 0 = 0 ∧ U x 1 = 0) :
    Real.pi ^ 2 * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, U x y ^ 2) ≤
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (A x y ^ 2 + B x y ^ 2) := by
  have cU2 : Continuous (Function.uncurry (fun x y => U x y ^ 2)) := hU.pow 2
  have cB2 : Continuous (Function.uncurry (fun x y => B x y ^ 2)) := hB.pow 2
  have cE : Continuous (Function.uncurry (fun x y => A x y ^ 2 + B x y ^ 2)) := (hA.pow 2).add (hB.pow 2)
  have c1 : Continuous (fun x => Real.pi ^ 2 * ∫ y in (0 : ℝ)..1, U x y ^ 2) :=
    continuous_const.mul (p567_cpar _ cU2 0 1)
  have c2 : Continuous (fun x => ∫ y in (0 : ℝ)..1, (A x y ^ 2 + B x y ^ 2)) := p567_cpar _ cE 0 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one (c1.intervalIntegrable (μ := MeasureTheory.volume) _ _) (c2.intervalIntegrable (μ := MeasureTheory.volume) _ _)
  intro x hx
  have h := p567_dg (fun y => U x y) (fun y => B x y) 0 1 zero_lt_one (hdy x) (p567_sec1 B hB x)
    (hz x hx).1 (hz x hx).2
  rw [sub_zero, div_one] at h
  have s1 : Continuous (fun y => B x y ^ 2) := p567_sec1 _ cB2 x
  have s2 : Continuous (fun y => A x y ^ 2 + B x y ^ 2) := p567_sec1 _ cE x
  have h2 : ∫ y in (0 : ℝ)..1, B x y ^ 2 ≤ ∫ y in (0 : ℝ)..1, (A x y ^ 2 + B x y ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one (s1.intervalIntegrable (μ := MeasureTheory.volume) _ _) (s2.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (fun y _ => le_add_of_nonneg_left (sq_nonneg (A x y)))
  exact h.trans h2

theorem p567_ub (U B : ℝ → ℝ → ℝ) (hU : Continuous (Function.uncurry U)) (hB : Continuous (Function.uncurry B))
    (hdy : ∀ x y, HasDerivAt (fun y => U x y) (B x y) y)
    (hz : ∀ x ∈ Set.Icc (0 : ℝ) 1, U x 0 = 0 ∧ U x 1 = 0)
    (hmean : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, U x y = 0) :
    (2 * Real.pi) ^ 2 * (∫ y in (0 : ℝ)..1, (∫ x in (0 : ℝ)..1, U x y) ^ 2) ≤
      ∫ y in (0 : ℝ)..1, (∫ x in (0 : ℝ)..1, B x y) ^ 2 := by
  have z0 : ∫ x in (0 : ℝ)..1, U x 0 = 0 := p567_zero U 0 (fun x hx => (hz x hx).1)
  have z1 : ∫ x in (0 : ℝ)..1, U x 1 = 0 := p567_zero U 1 (fun x hx => (hz x hx).2)
  have hm : ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, U x y = 0 := by
    rw [← p567_swap U hU 0 1 0 1 zero_le_one]
    exact hmean
  exact p567_P (fun y => ∫ x in (0 : ℝ)..1, U x y) (fun y => ∫ x in (0 : ℝ)..1, B x y)
    (p567_ubar U B hU hB hdy) (p567_cpar2 B hB) (z0.trans z1.symm) hm

theorem p567_caseIII (U A B : ℝ → ℝ → ℝ) (hU : Continuous (Function.uncurry U))
    (hA : Continuous (Function.uncurry A)) (hB : Continuous (Function.uncurry B))
    (hdx : ∀ x y, HasDerivAt (fun x => U x y) (A x y) x)
    (hdy : ∀ x y, HasDerivAt (fun y => U x y) (B x y) y)
    (hz : ∀ x ∈ Set.Icc (0 : ℝ) 1, U x 0 = 0 ∧ U x 1 = 0)
    (hmean : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, U x y = 0)
    (hper : ∀ y ∈ Set.Icc (0 : ℝ) 1, U 0 y = U 1 y) :
    (2 * Real.pi) ^ 2 * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, U x y ^ 2) ≤
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (A x y ^ 2 + B x y ^ 2) := by
  have hP := p567_ub U B hU hB hdy hz hmean
  have cU2 : Continuous (Function.uncurry (fun x y => U x y ^ 2)) := hU.pow 2
  have cA2 : Continuous (Function.uncurry (fun x y => A x y ^ 2)) := hA.pow 2
  have cB2 : Continuous (Function.uncurry (fun x y => B x y ^ 2)) := hB.pow 2
  have cE : Continuous (Function.uncurry (fun x y => A x y ^ 2 + B x y ^ 2)) := (hA.pow 2).add (hB.pow 2)
  have ca : Continuous (fun y => ∫ x in (0 : ℝ)..1, U x y ^ 2) := p567_cpar2 _ cU2
  have cb : Continuous (fun y => (∫ x in (0 : ℝ)..1, U x y) ^ 2) := (p567_cpar2 U hU).pow 2
  have cc : Continuous (fun y => (∫ x in (0 : ℝ)..1, B x y) ^ 2) := (p567_cpar2 B hB).pow 2
  have ce : Continuous (fun y => ∫ x in (0 : ℝ)..1, (A x y ^ 2 + B x y ^ 2)) := p567_cpar2 _ cE
  have cL : Continuous (fun y => (2 * Real.pi) ^ 2 * ((∫ x in (0 : ℝ)..1, U x y ^ 2) -
      (∫ x in (0 : ℝ)..1, U x y) ^ 2) + (∫ x in (0 : ℝ)..1, B x y) ^ 2) :=
    (continuous_const.mul (ca.sub cb)).add cc
  have hpt : ∀ y ∈ Set.Icc (0 : ℝ) 1, (2 * Real.pi) ^ 2 * ((∫ x in (0 : ℝ)..1, U x y ^ 2) -
      (∫ x in (0 : ℝ)..1, U x y) ^ 2) + (∫ x in (0 : ℝ)..1, B x y) ^ 2 ≤
      ∫ x in (0 : ℝ)..1, (A x y ^ 2 + B x y ^ 2) := by
    intro y hy
    have hx : (2 * Real.pi) ^ 2 * (∫ x in (0 : ℝ)..1, (U x y - ∫ z in (0 : ℝ)..1, U z y) ^ 2) ≤
        ∫ x in (0 : ℝ)..1, A x y ^ 2 :=
      p567_P (fun x => U x y - ∫ z in (0 : ℝ)..1, U z y) (fun x => A x y)
        (fun x => (hdx x y).sub_const _) (p567_sec2 A hA y)
        (congrArg (fun r => r - ∫ z in (0 : ℝ)..1, U z y) (hper y hy))
        (p567_mz (fun x => U x y) (p567_sec2 U hU y))
    rw [p567_var (fun x => U x y) (p567_sec2 U hU y)] at hx
    have hv : (∫ z in (0 : ℝ)..1, B z y) ^ 2 ≤ ∫ x in (0 : ℝ)..1, B x y ^ 2 :=
      p567_var_le (fun x => B x y) (p567_sec2 B hB y)
    have s1 : Continuous (fun x => A x y ^ 2) := p567_sec2 _ cA2 y
    have s2 : Continuous (fun x => B x y ^ 2) := p567_sec2 _ cB2 y
    rw [intervalIntegral.integral_add (s1.intervalIntegrable (μ := MeasureTheory.volume) _ _) (s2.intervalIntegrable (μ := MeasureTheory.volume) _ _)]
    linarith
  have hmono := intervalIntegral.integral_mono_on zero_le_one (cL.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    (ce.intervalIntegrable (μ := MeasureTheory.volume) 0 1) hpt
  rw [p567_int_lin _ _ _ _ ca cb cc] at hmono
  rw [p567_swap (fun x y => U x y ^ 2) cU2 0 1 0 1 zero_le_one,
    p567_swap (fun x y => A x y ^ 2 + B x y ^ 2) cE 0 1 0 1 zero_le_one]
  linarith

theorem p567_caseII (U A B : ℝ → ℝ → ℝ) (hU : Continuous (Function.uncurry U))
    (hA : Continuous (Function.uncurry A)) (hB : Continuous (Function.uncurry B))
    (hdx : ∀ x y, HasDerivAt (fun x => U x y) (A x y) x)
    (hdy : ∀ x y, HasDerivAt (fun y => U x y) (B x y) y)
    (hz : ∀ x ∈ Set.Icc (0 : ℝ) 1, U x 0 = 0 ∧ U x 1 = 0)
    (hmean : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, U x y = 0) :
    2 * Real.pi ^ 2 * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, U x y ^ 2) ≤
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (A x y ^ 2 + B x y ^ 2) := by
  have hP := p567_ub U B hU hB hdy hz hmean
  have hub := p567_ubar U B hU hB hdy
  have z0 : ∫ x in (0 : ℝ)..1, U x 0 = 0 := p567_zero U 0 (fun x hx => (hz x hx).1)
  have z1 : ∫ x in (0 : ℝ)..1, U x 1 = 0 := p567_zero U 1 (fun x hx => (hz x hx).2)
  have cub : Continuous (fun y => ∫ x in (0 : ℝ)..1, U x y) := p567_cpar2 U hU
  have cbb : Continuous (fun y => ∫ x in (0 : ℝ)..1, B x y) := p567_cpar2 B hB
  have cU2 : Continuous (Function.uncurry (fun x y => U x y ^ 2)) := hU.pow 2
  have cA2 : Continuous (Function.uncurry (fun x y => A x y ^ 2)) := hA.pow 2
  have cB2 : Continuous (Function.uncurry (fun x y => B x y ^ 2)) := hB.pow 2
  have cE : Continuous (Function.uncurry (fun x y => A x y ^ 2 + B x y ^ 2)) := (hA.pow 2).add (hB.pow 2)
  have ca : Continuous (fun y => ∫ x in (0 : ℝ)..1, U x y ^ 2) := p567_cpar2 _ cU2
  have cb : Continuous (fun y => (∫ x in (0 : ℝ)..1, U x y) ^ 2) := cub.pow 2
  have cc : Continuous (fun y => (∫ x in (0 : ℝ)..1, B x y) ^ 2) := cbb.pow 2
  have cd : Continuous (fun y => ∫ x in (0 : ℝ)..1, B x y ^ 2) := p567_cpar2 _ cB2
  have cea : Continuous (fun y => ∫ x in (0 : ℝ)..1, A x y ^ 2) := p567_cpar2 _ cA2
  have cL : Continuous (fun y => Real.pi ^ 2 * ((∫ x in (0 : ℝ)..1, U x y ^ 2) -
      (∫ x in (0 : ℝ)..1, U x y) ^ 2)) := continuous_const.mul (ca.sub cb)
  have hptN : ∀ y ∈ Set.Icc (0 : ℝ) 1, Real.pi ^ 2 * ((∫ x in (0 : ℝ)..1, U x y ^ 2) -
      (∫ x in (0 : ℝ)..1, U x y) ^ 2) ≤ ∫ x in (0 : ℝ)..1, A x y ^ 2 := by
    intro y _
    have hx : Real.pi ^ 2 * (∫ x in (0 : ℝ)..1, (U x y - ∫ z in (0 : ℝ)..1, U z y) ^ 2) ≤
        ∫ x in (0 : ℝ)..1, A x y ^ 2 :=
      p567_N (fun x => U x y - ∫ z in (0 : ℝ)..1, U z y) (fun x => A x y)
        (fun x => (hdx x y).sub_const _) (p567_sec2 A hA y)
        (p567_mz (fun x => U x y) (p567_sec2 U hU y))
    rw [p567_var (fun x => U x y) (p567_sec2 U hU y)] at hx
    exact hx
  have hN := intervalIntegral.integral_mono_on zero_le_one (cL.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    (cea.intervalIntegrable (μ := MeasureTheory.volume) 0 1) hptN
  rw [p567_int_lin2 _ _ _ ca cb] at hN
  have cW : Continuous (Function.uncurry (fun x y => (U x y - ∫ z in (0 : ℝ)..1, U z y) ^ 2)) :=
    (hU.sub (cub.comp continuous_snd)).pow 2
  have cV : Continuous (Function.uncurry (fun x y => (B x y - ∫ z in (0 : ℝ)..1, B z y) ^ 2)) :=
    (hB.sub (cbb.comp continuous_snd)).pow 2
  have c1 : Continuous (fun x => Real.pi ^ 2 * ∫ y in (0 : ℝ)..1, (U x y - ∫ z in (0 : ℝ)..1, U z y) ^ 2) :=
    continuous_const.mul (p567_cpar _ cW 0 1)
  have c2 : Continuous (fun x => ∫ y in (0 : ℝ)..1, (B x y - ∫ z in (0 : ℝ)..1, B z y) ^ 2) := p567_cpar _ cV 0 1
  have hptD : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Real.pi ^ 2 * (∫ y in (0 : ℝ)..1, (U x y - ∫ z in (0 : ℝ)..1, U z y) ^ 2) ≤
      ∫ y in (0 : ℝ)..1, (B x y - ∫ z in (0 : ℝ)..1, B z y) ^ 2 := by
    intro x hx
    have e0 : U x 0 - ∫ z in (0 : ℝ)..1, U z 0 = 0 := by rw [z0, (hz x hx).1, sub_zero]
    have e1 : U x 1 - ∫ z in (0 : ℝ)..1, U z 1 = 0 := by rw [z1, (hz x hx).2, sub_zero]
    have h := p567_dg (fun y => U x y - ∫ z in (0 : ℝ)..1, U z y) (fun y => B x y - ∫ z in (0 : ℝ)..1, B z y)
      0 1 zero_lt_one (fun y => (hdy x y).fun_sub (hub y)) ((p567_sec1 B hB x).sub cbb) e0 e1
    rw [sub_zero, div_one] at h
    exact h
  have hD := intervalIntegral.integral_mono_on zero_le_one (c1.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    (c2.intervalIntegrable (μ := MeasureTheory.volume) 0 1) hptD
  rw [intervalIntegral.integral_const_mul, p567_swap _ cW 0 1 0 1 zero_le_one,
    p567_swap _ cV 0 1 0 1 zero_le_one] at hD
  have hv1 : ∀ y, ∫ x in (0 : ℝ)..1, (U x y - ∫ z in (0 : ℝ)..1, U z y) ^ 2 =
      (∫ x in (0 : ℝ)..1, U x y ^ 2) - (∫ z in (0 : ℝ)..1, U z y) ^ 2 :=
    fun y => p567_var (fun x => U x y) (p567_sec2 U hU y)
  have hv2 : ∀ y, ∫ x in (0 : ℝ)..1, (B x y - ∫ z in (0 : ℝ)..1, B z y) ^ 2 =
      (∫ x in (0 : ℝ)..1, B x y ^ 2) - (∫ z in (0 : ℝ)..1, B z y) ^ 2 :=
    fun y => p567_var (fun x => B x y) (p567_sec2 B hB y)
  simp only [hv1, hv2] at hD
  rw [intervalIntegral.integral_sub (ca.intervalIntegrable (μ := MeasureTheory.volume) _ _) (cb.intervalIntegrable (μ := MeasureTheory.volume) _ _),
    intervalIntegral.integral_sub (cd.intervalIntegrable (μ := MeasureTheory.volume) _ _) (cc.intervalIntegrable (μ := MeasureTheory.volume) _ _)] at hD
  have hnn : 0 ≤ ∫ y in (0 : ℝ)..1, (∫ x in (0 : ℝ)..1, U x y) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun y _ => sq_nonneg _)
  rw [p567_swap (fun x y => U x y ^ 2) cU2 0 1 0 1 zero_le_one,
    p567_swap (fun x y => A x y ^ 2 + B x y ^ 2) cE 0 1 0 1 zero_le_one, p567_Esplit A B hA hB]
  linarith [mul_nonneg (sq_nonneg Real.pi) hnn]

theorem p567_sin_sq (c : ℝ) (hc : c ≠ 0) (hs : Real.sin c = 0) :
    ∫ y in (0 : ℝ)..1, Real.sin (c * y) ^ 2 = 1 / 2 := by
  have h : ∫ y in (0 : ℝ)..1, Real.sin (c * y) ^ 2 = c⁻¹ • ∫ x in c * 0..c * 1, Real.sin x ^ 2 :=
    intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hc
  rw [h, integral_sin_sq, mul_zero, mul_one, Real.sin_zero, hs, smul_eq_mul,
    show (0 * Real.cos 0 - 0 * Real.cos c + c - 0) / 2 = c * (1 / 2) by ring, ← mul_assoc,
    inv_mul_cancel₀ hc, one_mul]

theorem p567_cos_sq (c : ℝ) (hc : c ≠ 0) (hs : Real.sin c = 0) :
    ∫ y in (0 : ℝ)..1, Real.cos (c * y) ^ 2 = 1 / 2 := by
  have h : ∫ y in (0 : ℝ)..1, Real.cos (c * y) ^ 2 = c⁻¹ • ∫ x in c * 0..c * 1, Real.cos x ^ 2 :=
    intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hc
  rw [h, integral_cos_sq, mul_zero, mul_one, Real.sin_zero, hs, smul_eq_mul,
    show (Real.cos c * 0 - Real.cos 0 * 0 + c - 0) / 2 = c * (1 / 2) by ring, ← mul_assoc,
    inv_mul_cancel₀ hc, one_mul]

theorem p567_sin_int (c : ℝ) (hc : c ≠ 0) (hcos : Real.cos c = 1) :
    ∫ y in (0 : ℝ)..1, Real.sin (c * y) = 0 := by
  have h : ∫ y in (0 : ℝ)..1, Real.sin (c * y) = c⁻¹ • ∫ x in c * 0..c * 1, Real.sin x :=
    intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hc
  rw [h, integral_sin, mul_zero, mul_one, Real.cos_zero, hcos, sub_self, smul_zero]

theorem p567_cos_int (c : ℝ) (hc : c ≠ 0) (hs : Real.sin c = 0) :
    ∫ y in (0 : ℝ)..1, Real.cos (c * y) = 0 := by
  have h : ∫ y in (0 : ℝ)..1, Real.cos (c * y) = c⁻¹ • ∫ x in c * 0..c * 1, Real.cos x :=
    intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc
  rw [h, integral_cos, mul_zero, mul_one, Real.sin_zero, hs, sub_self, smul_zero]

theorem p567_ext_sin (c : ℝ) (hc : c ≠ 0) (hs : Real.sin c = 0) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => Real.sin (c * p.2)) ∧
    OMA.S_mo_357028.sqNorm (fun p : ℝ × ℝ => Real.sin (c * p.2)) = 1 / 2 ∧
    OMA.S_mo_357028.energy (fun p : ℝ × ℝ => Real.sin (c * p.2)) = c ^ 2 * (1 / 2) := by
  have hcd : ContDiff ℝ 1 (fun p : ℝ × ℝ => Real.sin (c * p.2)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
  have h1 : ∀ x y : ℝ, fderiv ℝ (fun p : ℝ × ℝ => Real.sin (c * p.2)) (x, y) (1, 0) = 0 := fun x y =>
    (p567_dx _ hcd x y).unique (hasDerivAt_const x (Real.sin (c * y)))
  have h2 : ∀ x y : ℝ, fderiv ℝ (fun p : ℝ × ℝ => Real.sin (c * p.2)) (x, y) (0, 1) =
      Real.cos (c * y) * (c * 1) := fun x y =>
    (p567_dy _ hcd x y).unique (((hasDerivAt_id' y).const_mul c).sin)
  refine ⟨hcd, ?_, ?_⟩
  · show ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Real.sin (c * y) ^ 2 = 1 / 2
    rw [p567_sin_sq c hc hs, intervalIntegral.integral_const, sub_zero, one_smul]
  · show ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      ((fderiv ℝ (fun p : ℝ × ℝ => Real.sin (c * p.2)) (x, y) (1, 0)) ^ 2 +
        (fderiv ℝ (fun p : ℝ × ℝ => Real.sin (c * p.2)) (x, y) (0, 1)) ^ 2) = c ^ 2 * (1 / 2)
    simp only [h1, h2]
    have e : ∀ y : ℝ, (0 : ℝ) ^ 2 + (Real.cos (c * y) * (c * 1)) ^ 2 = c ^ 2 * Real.cos (c * y) ^ 2 :=
      fun y => by ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, p567_cos_sq c hc hs, intervalIntegral.integral_const, sub_zero,
      one_smul]

theorem p567_inner (x : ℝ) :
    ∫ y in (0 : ℝ)..1, ((-Real.sin (Real.pi * x) * (Real.pi * 1) * Real.sin (Real.pi * y)) ^ 2 +
      (Real.cos (Real.pi * x) * (Real.cos (Real.pi * y) * (Real.pi * 1))) ^ 2) = Real.pi ^ 2 * (1 / 2) := by
  have e : ∀ y : ℝ, (-Real.sin (Real.pi * x) * (Real.pi * 1) * Real.sin (Real.pi * y)) ^ 2 +
      (Real.cos (Real.pi * x) * (Real.cos (Real.pi * y) * (Real.pi * 1))) ^ 2 =
      Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2 * Real.sin (Real.pi * y) ^ 2 +
      Real.pi ^ 2 * Real.cos (Real.pi * x) ^ 2 * Real.cos (Real.pi * y) ^ 2 := fun y => by ring
  have i1 : Continuous (fun y : ℝ => Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2 * Real.sin (Real.pi * y) ^ 2) := by
    fun_prop
  have i2 : Continuous (fun y : ℝ => Real.pi ^ 2 * Real.cos (Real.pi * x) ^ 2 * Real.cos (Real.pi * y) ^ 2) := by
    fun_prop
  simp only [e]
  rw [intervalIntegral.integral_add (i1.intervalIntegrable (μ := MeasureTheory.volume) _ _) (i2.intervalIntegrable (μ := MeasureTheory.volume) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    p567_sin_sq Real.pi Real.pi_ne_zero Real.sin_pi, p567_cos_sq Real.pi Real.pi_ne_zero Real.sin_pi]
  linear_combination (Real.pi ^ 2 / 2) * Real.sin_sq_add_cos_sq (Real.pi * x)

theorem p567_extII : OMA.S_mo_357028.Admissible OMA.S_mo_357028.extremal ∧ OMA.S_mo_357028.sqNorm OMA.S_mo_357028.extremal = 1 / 4 ∧
    OMA.S_mo_357028.energy OMA.S_mo_357028.extremal = 2 * Real.pi ^ 2 * (1 / 4) := by
  have hcd : ContDiff ℝ 1 OMA.S_mo_357028.extremal :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))
  have h1 : ∀ x y : ℝ, fderiv ℝ OMA.S_mo_357028.extremal (x, y) (1, 0) =
      -Real.sin (Real.pi * x) * (Real.pi * 1) * Real.sin (Real.pi * y) := fun x y =>
    (p567_dx _ hcd x y).unique
      ((((hasDerivAt_id' x).const_mul Real.pi).cos).mul_const (Real.sin (Real.pi * y)))
  have h2 : ∀ x y : ℝ, fderiv ℝ OMA.S_mo_357028.extremal (x, y) (0, 1) =
      Real.cos (Real.pi * x) * (Real.cos (Real.pi * y) * (Real.pi * 1)) := fun x y =>
    (p567_dy _ hcd x y).unique
      ((((hasDerivAt_id' y).const_mul Real.pi).sin).const_mul (Real.cos (Real.pi * x)))
  refine ⟨⟨hcd, ?_, ?_⟩, ?_, ?_⟩
  · intro x _
    constructor
    · show Real.cos (Real.pi * x) * Real.sin (Real.pi * 0) = 0
      rw [mul_zero, Real.sin_zero, mul_zero]
    · show Real.cos (Real.pi * x) * Real.sin (Real.pi * 1) = 0
      rw [mul_one, Real.sin_pi, mul_zero]
  · show ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Real.cos (Real.pi * x) * Real.sin (Real.pi * y) = 0
    simp only [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_mul_const, p567_cos_int Real.pi Real.pi_ne_zero Real.sin_pi, zero_mul]
  · show ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (Real.cos (Real.pi * x) * Real.sin (Real.pi * y)) ^ 2 = 1 / 4
    simp only [mul_pow, intervalIntegral.integral_const_mul]
    rw [p567_sin_sq Real.pi Real.pi_ne_zero Real.sin_pi, intervalIntegral.integral_mul_const,
      p567_cos_sq Real.pi Real.pi_ne_zero Real.sin_pi]
    norm_num1
  · show ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      ((fderiv ℝ OMA.S_mo_357028.extremal (x, y) (1, 0)) ^ 2 + (fderiv ℝ OMA.S_mo_357028.extremal (x, y) (0, 1)) ^ 2) =
      2 * Real.pi ^ 2 * (1 / 4)
    simp only [h1, h2, p567_inner]
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
    ring

theorem p567_least (P : (ℝ × ℝ → ℝ) → Prop) (K : ℝ) (hK : 0 < K) (e : ℝ × ℝ → ℝ) (he : P e) (s : ℝ)
    (hs : 0 < s) (hS : OMA.S_mo_357028.sqNorm e = s) (hE : OMA.S_mo_357028.energy e = K * s)
    (hall : ∀ u : ℝ × ℝ → ℝ, P u → K * OMA.S_mo_357028.sqNorm u ≤ OMA.S_mo_357028.energy u) :
    IsLeast {C : ℝ | ∀ u : ℝ × ℝ → ℝ, P u → OMA.S_mo_357028.sqNorm u ≤ C * OMA.S_mo_357028.energy u} (1 / K) ∧ P e ∧
      OMA.S_mo_357028.sqNorm e = 1 / K * OMA.S_mo_357028.energy e := by
  refine ⟨⟨?_, ?_⟩, he, ?_⟩
  · intro u hu
    have h := hall u hu
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hK]
    linarith
  · intro C hC
    have h := hC e he
    rw [hS, hE] at h
    rw [div_le_iff₀ hK]
    by_contra hlt
    rw [not_le] at hlt
    have h3 := mul_lt_mul_of_pos_right hlt hs
    linarith
  · rw [hS, hE, one_div, inv_mul_cancel_left₀ hK.ne']

theorem p567_allI (u : ℝ × ℝ → ℝ) (hu : OMA.S_mo_357028.AdmissibleI u) : Real.pi ^ 2 * OMA.S_mo_357028.sqNorm u ≤ OMA.S_mo_357028.energy u :=
  p567_caseI (fun x y => u (x, y)) (fun x y => fderiv ℝ u (x, y) (1, 0)) (fun x y => fderiv ℝ u (x, y) (0, 1))
    (p567_cU u hu.1) (p567_cD u hu.1 (1, 0)) (p567_cD u hu.1 (0, 1)) (p567_dy u hu.1) hu.2

theorem p567_allII (u : ℝ × ℝ → ℝ) (hu : OMA.S_mo_357028.Admissible u) : 2 * Real.pi ^ 2 * OMA.S_mo_357028.sqNorm u ≤ OMA.S_mo_357028.energy u :=
  p567_caseII (fun x y => u (x, y)) (fun x y => fderiv ℝ u (x, y) (1, 0)) (fun x y => fderiv ℝ u (x, y) (0, 1))
    (p567_cU u hu.1) (p567_cD u hu.1 (1, 0)) (p567_cD u hu.1 (0, 1)) (p567_dx u hu.1) (p567_dy u hu.1)
    hu.2.1 hu.2.2

theorem p567_allIII (u : ℝ × ℝ → ℝ) (hu : OMA.S_mo_357028.AdmissibleIII u) :
    4 * Real.pi ^ 2 * OMA.S_mo_357028.sqNorm u ≤ OMA.S_mo_357028.energy u := by
  have h := p567_caseIII (fun x y => u (x, y)) (fun x y => fderiv ℝ u (x, y) (1, 0))
    (fun x y => fderiv ℝ u (x, y) (0, 1))
    (p567_cU u hu.1.1) (p567_cD u hu.1.1 (1, 0)) (p567_cD u hu.1.1 (0, 1)) (p567_dx u hu.1.1) (p567_dy u hu.1.1)
    hu.1.2.1 hu.1.2.2 hu.2
  have e : (2 * Real.pi) ^ 2 = 4 * Real.pi ^ 2 := by ring
  rw [e] at h
  exact h

theorem p567_mainI :
    IsLeast {C : ℝ | ∀ u : ℝ × ℝ → ℝ, OMA.S_mo_357028.AdmissibleI u → OMA.S_mo_357028.sqNorm u ≤ C * OMA.S_mo_357028.energy u}
        (1 / Real.pi ^ 2) ∧
      OMA.S_mo_357028.AdmissibleI OMA.S_mo_357028.extremalI ∧
      OMA.S_mo_357028.sqNorm OMA.S_mo_357028.extremalI = 1 / Real.pi ^ 2 * OMA.S_mo_357028.energy OMA.S_mo_357028.extremalI := by
  obtain ⟨hcd, hS, hE⟩ := p567_ext_sin Real.pi Real.pi_ne_zero Real.sin_pi
  have hadm : OMA.S_mo_357028.AdmissibleI OMA.S_mo_357028.extremalI := by
    refine ⟨hcd, ?_⟩
    intro x _
    constructor
    · show Real.sin (Real.pi * 0) = 0
      rw [mul_zero, Real.sin_zero]
    · show Real.sin (Real.pi * 1) = 0
      rw [mul_one, Real.sin_pi]
  exact p567_least OMA.S_mo_357028.AdmissibleI (Real.pi ^ 2) (pow_pos Real.pi_pos 2) OMA.S_mo_357028.extremalI hadm (1 / 2)
    one_half_pos hS hE p567_allI

theorem p567_mainII :
    IsLeast {C : ℝ | ∀ u : ℝ × ℝ → ℝ, OMA.S_mo_357028.Admissible u → OMA.S_mo_357028.sqNorm u ≤ C * OMA.S_mo_357028.energy u}
        (1 / (2 * Real.pi ^ 2)) ∧
      OMA.S_mo_357028.Admissible OMA.S_mo_357028.extremal ∧
      OMA.S_mo_357028.sqNorm OMA.S_mo_357028.extremal = 1 / (2 * Real.pi ^ 2) * OMA.S_mo_357028.energy OMA.S_mo_357028.extremal := by
  obtain ⟨hadm, hS, hE⟩ := p567_extII
  exact p567_least OMA.S_mo_357028.Admissible (2 * Real.pi ^ 2) (mul_pos two_pos (pow_pos Real.pi_pos 2)) OMA.S_mo_357028.extremal hadm
    (1 / 4) (by norm_num1) hS hE p567_allII

theorem p567_mainIII :
    IsLeast {C : ℝ | ∀ u : ℝ × ℝ → ℝ, OMA.S_mo_357028.AdmissibleIII u → OMA.S_mo_357028.sqNorm u ≤ C * OMA.S_mo_357028.energy u}
        (1 / (4 * Real.pi ^ 2)) ∧
      OMA.S_mo_357028.AdmissibleIII OMA.S_mo_357028.extremalIII ∧
      OMA.S_mo_357028.sqNorm OMA.S_mo_357028.extremalIII = 1 / (4 * Real.pi ^ 2) * OMA.S_mo_357028.energy OMA.S_mo_357028.extremalIII := by
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  obtain ⟨hcd, hS, hE⟩ := p567_ext_sin (2 * Real.pi) h2pi Real.sin_two_pi
  have hE' : OMA.S_mo_357028.energy OMA.S_mo_357028.extremalIII = 4 * Real.pi ^ 2 * (1 / 2) := by
    have e : (2 * Real.pi) ^ 2 = 4 * Real.pi ^ 2 := by ring
    rw [← e]
    exact hE
  have hadm : OMA.S_mo_357028.AdmissibleIII OMA.S_mo_357028.extremalIII := by
    refine ⟨⟨hcd, ?_, ?_⟩, ?_⟩
    · intro x _
      constructor
      · show Real.sin (2 * Real.pi * 0) = 0
        rw [mul_zero, Real.sin_zero]
      · show Real.sin (2 * Real.pi * 1) = 0
        rw [mul_one, Real.sin_two_pi]
    · show ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Real.sin (2 * Real.pi * y) = 0
      rw [p567_sin_int (2 * Real.pi) h2pi Real.cos_two_pi, intervalIntegral.integral_const, smul_zero]
    · intro y _
      rfl
  exact p567_least OMA.S_mo_357028.AdmissibleIII (4 * Real.pi ^ 2) (mul_pos four_pos (pow_pos Real.pi_pos 2))
    OMA.S_mo_357028.extremalIII hadm (1 / 2) one_half_pos hS hE' p567_allIII

end Mo357028Corrected

open OMA.S_mo_357028 Mo357028Corrected MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_357028.main := by
  exact ⟨p567_mainII, p567_mainI, p567_mainIII⟩
