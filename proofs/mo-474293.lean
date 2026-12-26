import OMAStatements.S_mo_474293

import Mathlib

/-!
# The kernel constant for Delta + (-Delta)^(1/2): unbounded in r, bounded on every interval [0, U]

N(h) denotes the L¹ norm of x ↦ ∫ e^{2πi⟨x,y⟩} h(y) dy, so c(r) = N(exp(−|y|² + √r·|y|)).
(i) Lower bound: if the inner Fourier integral is not integrable, c(r) = ∞; otherwise Fourier inversion gives
    g(v) ≤ c(r) for every v, and |v| = √r/2 gives e^{r/4}.
(ii) Hence no uniform bound.
(iii) Bound on [0, U]: N of an integral or a series of functions is at most the integral or the sum of N
    (`p357_mink`, `p357_ser`). For a complex Gaussian, N(e^{−b|y|²}) = (|b|/Re b)^{d/2}. A circle-average identity
    writes |y|^{2k} e^{−c|y|²} as an average of Gaussians with |b| ≤ 3·Re b, so
    N(|y|^{2k} e^{−c|y|²}) ≤ 3^{d/2}·k!·(2/c)^k; the odd powers follow from
    |y|^{2k+1} e^{−|y|²} = π^{−1/2} ∫ |y|^{2k+2} e^{−(1+t²)|y|²} dt. Expanding e^{a|y|} (a = √r) in its series gives
    c(r) ≤ 3^{d/2} Σ_k [a^{2k} k! 2^k/(2k)! + √π a^{2k+1} (k+1)! 2^{k+1}/(2k+1)!], which is finite and
    increasing in a.
-/

namespace Mo474293Supplemented
open OMA.S_mo_474293

/-- The Fourier-type integral of the statement, for a general integrand. -/
noncomputable def p357_FT (d : ℕ) (h : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ y : EuclideanSpace ℝ (Fin d),
    Complex.exp (2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x y : ℝ) : ℂ)) * h y

/-- Its `L¹` norm as a lower Lebesgue integral. -/
noncomputable def p357_N (d : ℕ) (h : EuclideanSpace ℝ (Fin d) → ℂ) : ENNReal :=
  ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖p357_FT d h x‖ₑ

theorem p357_cConst_eq (d : ℕ) (r : ℝ) :
    OMA.S_mo_474293.cConst d r =
      p357_N d (fun y => ((Real.exp (-‖y‖ ^ 2 + Real.sqrt r * ‖y‖) : ℝ) : ℂ)) := rfl

theorem p357_norm_kernel (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x y : ℝ) : ℂ))‖ = 1 := by
  have h : 2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x y : ℝ) : ℂ)
      = ((2 * Real.pi * inner ℝ x y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem p357_kernel_cont (d : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      Complex.exp (2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ p.1 p.2 : ℝ) : ℂ))) := by
  fun_prop

theorem p357_kernel_cont_right (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun y : EuclideanSpace ℝ (Fin d) =>
      Complex.exp (2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x y : ℝ) : ℂ))) := by
  fun_prop

theorem p357_int_kernel_mul (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℂ) (hi : MeasureTheory.Integrable h) :
    MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      Complex.exp (2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x y : ℝ) : ℂ)) * h y) := by
  refine hi.norm.mono' ?_ (Filter.Eventually.of_forall (fun y => ?_))
  · exact (p357_kernel_cont_right d x).aestronglyMeasurable.mul hi.aestronglyMeasurable
  · simp only [norm_mul, p357_norm_kernel, one_mul, le_refl]

theorem p357_FT_meas (d : ℕ) (h : EuclideanSpace ℝ (Fin d) → ℂ) (hm : Measurable h) :
    Measurable (p357_FT d h) := by
  have hf : MeasureTheory.StronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        Complex.exp (2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ q.1 q.2 : ℝ) : ℂ)) * h q.2) :=
    (((p357_kernel_cont d).measurable).mul (hm.comp measurable_snd)).stronglyMeasurable
  exact (hf.integral_prod_right').measurable

theorem p357_N_const_mul (d : ℕ) (lam : ℂ) (h : EuclideanSpace ℝ (Fin d) → ℂ) :
    p357_N d (fun y => lam * h y) = ‖lam‖ₑ * p357_N d h := by
  have key : ∀ x, p357_FT d (fun y => lam * h y) x = lam * p357_FT d h x := by
    intro x
    unfold p357_FT
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    simp only
    ring
  unfold p357_N
  simp_rw [key, enorm_mul]
  rw [MeasureTheory.lintegral_const_mul' _ _ enorm_ne_top]

theorem p357_N_add (d : ℕ) (h1 h2 : EuclideanSpace ℝ (Fin d) → ℂ) (hm1 : Measurable h1)
    (hi1 : MeasureTheory.Integrable h1) (hi2 : MeasureTheory.Integrable h2) :
    p357_N d (fun y => h1 y + h2 y) ≤ p357_N d h1 + p357_N d h2 := by
  have key : ∀ x, p357_FT d (fun y => h1 y + h2 y) x = p357_FT d h1 x + p357_FT d h2 x := by
    intro x
    unfold p357_FT
    rw [← MeasureTheory.integral_add (p357_int_kernel_mul d x h1 hi1)
      (p357_int_kernel_mul d x h2 hi2)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    simp only
    ring
  unfold p357_N
  calc ∫⁻ x, ‖p357_FT d (fun y => h1 y + h2 y) x‖ₑ
      = ∫⁻ x, ‖p357_FT d h1 x + p357_FT d h2 x‖ₑ := by simp_rw [key]
    _ ≤ ∫⁻ x, (‖p357_FT d h1 x‖ₑ + ‖p357_FT d h2 x‖ₑ) :=
        MeasureTheory.lintegral_mono (fun x => enorm_add_le _ _)
    _ = (∫⁻ x, ‖p357_FT d h1 x‖ₑ) + ∫⁻ x, ‖p357_FT d h2 x‖ₑ :=
        MeasureTheory.lintegral_add_left' ((p357_FT_meas d h1 hm1).enorm.aemeasurable) _

theorem p357_FT_meas2 (d : ℕ) {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.SFinite μ] (H : Ω → EuclideanSpace ℝ (Fin d) → ℂ)
    (hm : Measurable (Function.uncurry H)) :
    AEMeasurable (Function.uncurry
      (fun (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) => ‖p357_FT d (H ω) x‖ₑ))
      ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).prod μ) := by
  have hp2 : Measurable
      (fun q : (EuclideanSpace ℝ (Fin d) × Ω) × EuclideanSpace ℝ (Fin d) => q.1.2) :=
    measurable_snd.comp measurable_fst
  have hp3 : Measurable
      (fun q : (EuclideanSpace ℝ (Fin d) × Ω) × EuclideanSpace ℝ (Fin d) => q.2) :=
    measurable_snd
  have hk : Measurable
      (fun q : (EuclideanSpace ℝ (Fin d) × Ω) × EuclideanSpace ℝ (Fin d) =>
        Complex.exp (2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ q.1.1 q.2 : ℝ) : ℂ))) := by
    fun_prop
  have hH : Measurable
      (fun q : (EuclideanSpace ℝ (Fin d) × Ω) × EuclideanSpace ℝ (Fin d) => H q.1.2 q.2) :=
    hm.comp (hp2.prodMk hp3)
  have hf : MeasureTheory.StronglyMeasurable
      (fun q : (EuclideanSpace ℝ (Fin d) × Ω) × EuclideanSpace ℝ (Fin d) =>
        Complex.exp (2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ q.1.1 q.2 : ℝ) : ℂ))
          * H q.1.2 q.2) := (hk.mul hH).stronglyMeasurable
  have hF : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω => p357_FT d (H p.2) p.1) :=
    (hf.integral_prod_right').measurable
  exact hF.enorm.aemeasurable

/-- Minkowski-type inequality: the `L¹` norm of the Fourier integral of a superposition is at
most the superposition of the `L¹` norms. -/
theorem p357_mink (d : ℕ) {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.SFinite μ] (H : Ω → EuclideanSpace ℝ (Fin d) → ℂ)
    (hm : Measurable (Function.uncurry H))
    (hi : MeasureTheory.Integrable (Function.uncurry H) (μ.prod MeasureTheory.volume)) :
    p357_N d (fun y => ∫ ω, H ω y ∂μ) ≤ ∫⁻ ω, p357_N d (H ω) ∂μ := by
  have key : ∀ x, p357_FT d (fun y => ∫ ω, H ω y ∂μ) x = ∫ ω, p357_FT d (H ω) x ∂μ := by
    intro x
    have hix : MeasureTheory.Integrable (Function.uncurry (fun ω y =>
        Complex.exp (2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x y : ℝ) : ℂ)) * H ω y))
        (μ.prod MeasureTheory.volume) := by
      refine hi.mono ?_ (Filter.Eventually.of_forall (fun p => ?_))
      · have hk : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) =>
            Complex.exp (2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x p.2 : ℝ) : ℂ))) :=
          (p357_kernel_cont_right d x).measurable.comp measurable_snd
        exact (hk.mul hm).aestronglyMeasurable
      · simp only [Function.uncurry, norm_mul, p357_norm_kernel, one_mul, le_refl]
    unfold p357_FT
    rw [MeasureTheory.integral_integral_swap hix]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    simp only
    rw [MeasureTheory.integral_const_mul]
  have hmeas := p357_FT_meas2 d μ H hm
  unfold p357_N
  calc ∫⁻ x, ‖p357_FT d (fun y => ∫ ω, H ω y ∂μ) x‖ₑ
      = ∫⁻ x, ‖∫ ω, p357_FT d (H ω) x ∂μ‖ₑ := by simp_rw [key]
    _ ≤ ∫⁻ x, ∫⁻ ω, ‖p357_FT d (H ω) x‖ₑ ∂μ :=
        MeasureTheory.lintegral_mono (fun x => MeasureTheory.enorm_integral_le_lintegral_enorm _)
    _ = ∫⁻ ω, (∫⁻ x, ‖p357_FT d (H ω) x‖ₑ) ∂μ :=
        MeasureTheory.lintegral_lintegral_swap hmeas

/-- Subadditivity over a series. -/
theorem p357_ser (d : ℕ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (hm : ∀ k, Measurable (h k))
    (hs : ∑' k, ∫⁻ y, ‖h k y‖ₑ ≠ ⊤) :
    p357_N d (fun y => ∑' k, h k y) ≤ ∑' k, p357_N d (h k) := by
  have key : ∀ x, p357_FT d (fun y => ∑' k, h k y) x = ∑' k, p357_FT d (h k) x := by
    intro x
    unfold p357_FT
    rw [← MeasureTheory.integral_tsum]
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
      simp only
      rw [tsum_mul_left]
    · intro k
      exact ((p357_kernel_cont_right d x).measurable.mul (hm k)).aestronglyMeasurable
    · have e : ∀ k y, ‖Complex.exp (2 * ((Real.pi : ℝ) : ℂ) * Complex.I *
          ((inner ℝ x y : ℝ) : ℂ)) * h k y‖ₑ = ‖h k y‖ₑ := by
        intro k y
        rw [enorm_mul, ← ofReal_norm, p357_norm_kernel, ENNReal.ofReal_one, one_mul]
      simp_rw [e]
      exact hs
  unfold p357_N
  calc ∫⁻ x, ‖p357_FT d (fun y => ∑' k, h k y) x‖ₑ
      = ∫⁻ x, ‖∑' k, p357_FT d (h k) x‖ₑ := by simp_rw [key]
    _ ≤ ∫⁻ x, ∑' k, ‖p357_FT d (h k) x‖ₑ :=
        MeasureTheory.lintegral_mono (fun x => enorm_tsum_le_tsum_enorm)
    _ = ∑' k, ∫⁻ x, ‖p357_FT d (h k) x‖ₑ :=
        MeasureTheory.lintegral_tsum (fun k => (p357_FT_meas d (h k) (hm k)).enorm.aemeasurable)

theorem p357_int_gauss (d : ℕ) (c : ℝ) (hc : 0 < c) :
    MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-c * ‖y‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin d))
    (b := (c : ℂ)) (by rw [Complex.ofReal_re]; exact hc) 0 0).norm
  refine h.congr (Filter.Eventually.of_forall (fun y => ?_))
  have e : -(c : ℂ) * (‖y‖ : ℂ) ^ 2 + 0 * ((inner ℝ (0 : EuclideanSpace ℝ (Fin d)) y : ℝ) : ℂ)
      = ((-c * ‖y‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  simp only [e, Complex.norm_exp_ofReal]

theorem p357_int_pow_gauss (d m : ℕ) (c : ℝ) (hc : 0 < c) :
    MeasureTheory.Integrable
      (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ m * Real.exp (-c * ‖y‖ ^ 2)) := by
  have hg := (p357_int_gauss d (c / 2) (by positivity)).const_mul
    (1 + (m.factorial : ℝ) * (2 / c) ^ m)
  refine hg.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall (fun y => ?_))
  have hu : 0 ≤ ‖y‖ := norm_nonneg y
  generalize ‖y‖ = u at hu
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : u ^ m ≤ 1 + u ^ (2 * m) := by
    rcases le_total u 1 with h | h
    · have h' := pow_le_one₀ (n := m) hu h
      have h'' := pow_nonneg hu (2 * m)
      linarith
    · have h' : u ^ m ≤ u ^ (2 * m) := pow_le_pow_right₀ h (by omega)
      linarith
  have h2 : u ^ (2 * m) ≤ (m.factorial : ℝ) * (2 / c) ^ m * Real.exp (c / 2 * u ^ 2) := by
    have h := Real.pow_div_factorial_le_exp (x := c / 2 * u ^ 2) (by positivity) m
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    rw [div_le_iff₀ hf] at h
    have e : u ^ (2 * m) = (2 / c) ^ m * (c / 2 * u ^ 2) ^ m := by
      rw [← mul_pow, pow_mul]
      congr 1
      field_simp
    rw [e]
    have hp : (0 : ℝ) ≤ (2 / c) ^ m := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h hp]
  have h3 : (1 : ℝ) ≤ Real.exp (c / 2 * u ^ 2) := Real.one_le_exp (by positivity)
  have h4 : u ^ m ≤ (1 + (m.factorial : ℝ) * (2 / c) ^ m) * Real.exp (c / 2 * u ^ 2) := by
    have hp : (0 : ℝ) ≤ (m.factorial : ℝ) * (2 / c) ^ m := by positivity
    nlinarith
  have hE : Real.exp (-c * u ^ 2) = Real.exp (-(c / 2) * u ^ 2) * Real.exp (-(c / 2 * u ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h5 : u ^ m * Real.exp (-(c / 2 * u ^ 2)) ≤ 1 + (m.factorial : ℝ) * (2 / c) ^ m := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact h4
  rw [hE]
  have hp : (0 : ℝ) ≤ Real.exp (-(c / 2) * u ^ 2) := (Real.exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left h5 hp]

theorem p357_FT_gauss (d : ℕ) (b : ℂ) (hb : 0 < b.re) (x : EuclideanSpace ℝ (Fin d)) :
    p357_FT d (fun y => Complex.exp (-b * (‖y‖ : ℂ) ^ 2)) x =
      ((Real.pi : ℂ) / b) ^ (((d : ℝ) / 2 : ℝ) : ℂ) *
        Complex.exp (-((Real.pi : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2) / b) := by
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hb
    exact lt_irrefl _ hb
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin d)) hb
    (2 * (Real.pi : ℂ) * Complex.I) x
  rw [finrank_euclideanSpace_fin] at h
  have e1 : ∀ y : EuclideanSpace ℝ (Fin d),
      Complex.exp (2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x y : ℝ) : ℂ)) *
        Complex.exp (-b * (‖y‖ : ℂ) ^ 2) =
      Complex.exp (-b * (‖y‖ : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ x y : ℝ) : ℂ)) := by
    intro y; rw [Complex.exp_add]; ring
  unfold p357_FT
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall e1), h]
  congr 1
  · congr 1; push_cast; ring
  · congr 1
    have e2 : (2 * (Real.pi : ℂ) * Complex.I) ^ 2 = -(4 * (Real.pi : ℂ) ^ 2) := by
      rw [mul_pow, mul_pow, Complex.I_sq]; ring
    rw [e2]; field_simp

theorem p357_norm_FT_gauss (d : ℕ) (b : ℂ) (hb : 0 < b.re) (x : EuclideanSpace ℝ (Fin d)) :
    ‖p357_FT d (fun y => Complex.exp (-b * (‖y‖ : ℂ) ^ 2)) x‖ =
      (Real.pi / ‖b‖) ^ ((d : ℝ) / 2) *
        Real.exp (-(Real.pi ^ 2 * b.re / ‖b‖ ^ 2) * ‖x‖ ^ 2) := by
  rw [p357_FT_gauss d b hb x, norm_mul, Complex.norm_cpow_real, Complex.norm_exp, norm_div,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  congr 2
  have e : -((Real.pi : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2) / b
      = ((-(Real.pi ^ 2 * ‖x‖ ^ 2) : ℝ) : ℂ) * b⁻¹ := by
    push_cast; ring
  rw [e, Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_eq_norm_sq]
  ring

theorem p357_N_gauss (d : ℕ) (b : ℂ) (hb : 0 < b.re) :
    p357_N d (fun y => Complex.exp (-b * (‖y‖ : ℂ) ^ 2)) =
      ENNReal.ofReal ((‖b‖ / b.re) ^ ((d : ℝ) / 2)) := by
  have hb0 : 0 < ‖b‖ := by
    rw [norm_pos_iff]
    intro h0
    rw [h0, Complex.zero_re] at hb
    exact lt_irrefl _ hb
  have hβ : 0 < Real.pi ^ 2 * b.re / ‖b‖ ^ 2 :=
    div_pos (mul_pos (pow_pos Real.pi_pos 2) hb) (pow_pos hb0 2)
  have e : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖p357_FT d (fun y => Complex.exp (-b * (‖y‖ : ℂ) ^ 2)) x‖ₑ = ENNReal.ofReal
        ((Real.pi / ‖b‖) ^ ((d : ℝ) / 2) *
          Real.exp (-(Real.pi ^ 2 * b.re / ‖b‖ ^ 2) * ‖x‖ ^ 2)) := by
    intro x; rw [← ofReal_norm, p357_norm_FT_gauss d b hb x]
  unfold p357_N
  simp_rw [e]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    ((p357_int_gauss d _ hβ).const_mul _) (Filter.Eventually.of_forall (fun x => by positivity)),
    MeasureTheory.integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hβ,
    finrank_euclideanSpace_fin, ← Real.mul_rpow (by positivity) (by positivity)]
  congr 2
  have h1 := hb0.ne'
  have h2 := hb.ne'
  field_simp

theorem p357_circle_term (k j : ℕ) :
    ∫ θ in (0:ℝ)..2 * Real.pi, Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * θ) =
      if j = k then 2 * (Real.pi : ℂ) else 0 := by
  split_ifs with h
  · subst h
    have e0 : ∀ θ : ℝ,
        Complex.exp ((((j : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I * θ) = 1 := by
      intro θ
      rw [sub_self, Int.cast_zero, zero_mul, zero_mul, Complex.exp_zero]
    simp_rw [e0]
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast
    ring
  · have hc : (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      have hjk : (j : ℤ) - (k : ℤ) ≠ 0 := sub_ne_zero.mpr (fun h' => h (by exact_mod_cast h'))
      exact Int.cast_ne_zero.mpr hjk
    rw [integral_exp_mul_complex hc]
    have e1 : Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ))
        = 1 := by
      have h1 := Complex.exp_int_mul_two_pi_mul_I ((j : ℤ) - (k : ℤ))
      rw [← h1]; congr 1; push_cast; ring
    rw [e1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

theorem p357_circle (k : ℕ) (w : ℂ) :
    ∫ θ in (0:ℝ)..2 * Real.pi,
      Complex.exp (-(k : ℂ) * Complex.I * θ) * Complex.exp (w * Complex.exp (Complex.I * θ))
      = 2 * (Real.pi : ℂ) * w ^ k / (k.factorial : ℂ) := by
  have hn1 : ∀ θ : ℝ, ‖Complex.exp (-(k : ℂ) * Complex.I * θ)‖ = 1 := by
    intro θ
    have e : -(k : ℂ) * Complex.I * θ = ((-(k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e, Complex.norm_exp_ofReal_mul_I]
  have hn2 : ∀ θ : ℝ, ‖Complex.exp (Complex.I * θ)‖ = 1 := by
    intro θ
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hb : ∀ (j : ℕ) (θ : ℝ), ‖Complex.exp (-(k : ℂ) * Complex.I * θ) *
      ((w * Complex.exp (Complex.I * θ)) ^ j / (j.factorial : ℂ))‖ ≤
      ‖w‖ ^ j / (j.factorial : ℝ) := by
    intro j θ
    rw [norm_mul, hn1, one_mul, norm_div, norm_pow, norm_mul, hn2, mul_one, Complex.norm_natCast]
  have hl : ∀ θ : ℝ, HasSum (fun j : ℕ => Complex.exp (-(k : ℂ) * Complex.I * θ) *
      ((w * Complex.exp (Complex.I * θ)) ^ j / (j.factorial : ℂ)))
      (Complex.exp (-(k : ℂ) * Complex.I * θ) * Complex.exp (w * Complex.exp (Complex.I * θ))) := by
    intro θ
    have h := NormedSpace.expSeries_div_hasSum_exp (w * Complex.exp (Complex.I * θ))
    rw [← Complex.exp_eq_exp_ℂ] at h
    exact h.mul_left _
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi)
    (F := fun (j : ℕ) (θ : ℝ) => Complex.exp (-(k : ℂ) * Complex.I * θ) *
      ((w * Complex.exp (Complex.I * θ)) ^ j / (j.factorial : ℂ)))
    (f := fun θ : ℝ => Complex.exp (-(k : ℂ) * Complex.I * θ) *
      Complex.exp (w * Complex.exp (Complex.I * θ)))
    (fun j _ => ‖w‖ ^ j / (j.factorial : ℝ))
    (fun j => Continuous.aestronglyMeasurable (by fun_prop))
    (fun j => Filter.Eventually.of_forall (fun θ _ => hb j θ))
    (Filter.Eventually.of_forall (fun θ _ => Real.summable_pow_div_factorial ‖w‖))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun θ _ => hl θ))
  have hterm : ∀ j : ℕ, ∫ θ in (0:ℝ)..2 * Real.pi, Complex.exp (-(k : ℂ) * Complex.I * θ) *
      ((w * Complex.exp (Complex.I * θ)) ^ j / (j.factorial : ℂ)) =
      if j = k then 2 * (Real.pi : ℂ) * w ^ k / (k.factorial : ℂ) else 0 := by
    intro j
    have e : ∀ θ : ℝ, Complex.exp (-(k : ℂ) * Complex.I * θ) *
        ((w * Complex.exp (Complex.I * θ)) ^ j / (j.factorial : ℂ)) =
        (w ^ j / (j.factorial : ℂ)) *
          Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * θ) := by
      intro θ
      rw [mul_pow, ← Complex.exp_nat_mul]
      have e2 : Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * θ) =
          Complex.exp (-(k : ℂ) * Complex.I * θ) * Complex.exp ((j : ℂ) * (Complex.I * θ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [e2]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, p357_circle_term k j]
    split_ifs with h
    · subst h; ring
    · ring
  simp_rw [hterm] at hsum
  exact hsum.unique (hasSum_ite_eq k _)

noncomputable def p357_b (c θ : ℝ) : ℂ := (c : ℂ) * (1 - Complex.exp (Complex.I * θ) / 2)

theorem p357_b_re (c θ : ℝ) : (p357_b c θ).re = c * (1 - Real.cos θ / 2) := by
  unfold p357_b
  have h2 : (1 - Complex.exp (Complex.I * θ) / 2 : ℂ)
      = ((1 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [mul_comm Complex.I]; push_cast; ring
  rw [Complex.re_ofReal_mul, h2, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]
  ring

theorem p357_b_bounds (c θ : ℝ) (hc : 0 < c) :
    c / 2 ≤ (p357_b c θ).re ∧ ‖p357_b c θ‖ ≤ 3 * (p357_b c θ).re := by
  have h1 : c / 2 ≤ (p357_b c θ).re := by
    rw [p357_b_re]
    nlinarith [Real.cos_le_one θ]
  refine ⟨h1, ?_⟩
  have h3 : ‖p357_b c θ‖ ≤ c * (1 + 1 / 2) := by
    unfold p357_b
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_div, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    norm_num
  linarith

theorem p357_norm_exp_kI (k : ℕ) (θ : ℝ) : ‖Complex.exp (-(k : ℂ) * Complex.I * θ)‖ = 1 := by
  have e : -(k : ℂ) * Complex.I * θ = ((-(k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

theorem p357_even_repr (k : ℕ) (c : ℝ) (hc : 0 < c) (u : ℝ) :
    ∫ θ in (0:ℝ)..2 * Real.pi,
      ((((k.factorial : ℝ) / (2 * Real.pi) * (2 / c) ^ k : ℝ) : ℂ) *
        Complex.exp (-(k : ℂ) * Complex.I * θ)) * Complex.exp (-(p357_b c θ) * (u : ℂ) ^ 2)
    = ((u ^ (2 * k) * Real.exp (-c * u ^ 2) : ℝ) : ℂ) := by
  have e : ∀ θ : ℝ, ((((k.factorial : ℝ) / (2 * Real.pi) * (2 / c) ^ k : ℝ) : ℂ) *
        Complex.exp (-(k : ℂ) * Complex.I * θ)) * Complex.exp (-(p357_b c θ) * (u : ℂ) ^ 2) =
      ((((k.factorial : ℝ) / (2 * Real.pi) * (2 / c) ^ k : ℝ) : ℂ) *
        Complex.exp (-(c : ℂ) * (u : ℂ) ^ 2)) * (Complex.exp (-(k : ℂ) * Complex.I * θ) *
          Complex.exp (((c : ℂ) * (u : ℂ) ^ 2 / 2) * Complex.exp (Complex.I * θ))) := by
    intro θ
    have e2 : -(p357_b c θ) * (u : ℂ) ^ 2 = -(c : ℂ) * (u : ℂ) ^ 2 +
        ((c : ℂ) * (u : ℂ) ^ 2 / 2) * Complex.exp (Complex.I * θ) := by
      unfold p357_b; ring
    rw [e2, Complex.exp_add]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, p357_circle]
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hpow : ((2 : ℂ) / (c : ℂ)) ^ k * ((c : ℂ) * (u : ℂ) ^ 2 / 2) ^ k = (u : ℂ) ^ (2 * k) := by
    rw [← mul_pow, pow_mul]
    congr 1
    field_simp
  push_cast
  rw [← hpow]
  generalize ((2 : ℂ) / (c : ℂ)) ^ k = A
  generalize ((c : ℂ) * (u : ℂ) ^ 2 / 2) ^ k = B
  field_simp

noncomputable def p357_Hev (d k : ℕ) (c : ℝ) (θ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((((k.factorial : ℝ) / (2 * Real.pi) * (2 / c) ^ k : ℝ) : ℂ) *
    Complex.exp (-(k : ℂ) * Complex.I * θ)) * Complex.exp (-(p357_b c θ) * (‖y‖ : ℂ) ^ 2)

theorem p357_Hev_meas (d k : ℕ) (c : ℝ) : Measurable (Function.uncurry (p357_Hev d k c)) := by
  have h : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => p357_Hev d k c p.1 p.2) := by
    unfold p357_Hev p357_b
    fun_prop
  exact h.measurable

theorem p357_Hev_norm (d k : ℕ) (c : ℝ) (hc : 0 < c) (θ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖p357_Hev d k c θ y‖ ≤
      ((k.factorial : ℝ) / (2 * Real.pi) * (2 / c) ^ k) * Real.exp (-(c / 2) * ‖y‖ ^ 2) := by
  have hK0 : (0 : ℝ) ≤ (k.factorial : ℝ) / (2 * Real.pi) * (2 / c) ^ k := by positivity
  unfold p357_Hev
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hK0, p357_norm_exp_kI, mul_one,
    Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK0
  have e : -(p357_b c θ) * (‖y‖ : ℂ) ^ 2 = ((‖y‖ ^ 2 : ℝ) : ℂ) * (-(p357_b c θ)) := by
    push_cast; ring
  rw [e, Complex.re_ofReal_mul, Complex.neg_re]
  nlinarith [(p357_b_bounds c θ hc).1, sq_nonneg ‖y‖]

theorem p357_Hev_int (d k : ℕ) (c : ℝ) (hc : 0 < c) :
    MeasureTheory.Integrable (Function.uncurry (p357_Hev d k c))
      ((MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) (2 * Real.pi))).prod MeasureTheory.volume) := by
  have hg := ((p357_int_gauss d (c / 2) (by positivity)).const_mul
    ((k.factorial : ℝ) / (2 * Real.pi) * (2 / c) ^ k)).comp_snd
    (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) (2 * Real.pi)))
  refine hg.mono' (p357_Hev_meas d k c).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => ?_))
  exact p357_Hev_norm d k c hc p.1 p.2

theorem p357_Hev_N (d k : ℕ) (c : ℝ) (hc : 0 < c) (θ : ℝ) :
    p357_N d (p357_Hev d k c θ) ≤
      ENNReal.ofReal (((k.factorial : ℝ) / (2 * Real.pi) * (2 / c) ^ k) * 3 ^ ((d : ℝ) / 2)) := by
  have hK0 : (0 : ℝ) ≤ (k.factorial : ℝ) / (2 * Real.pi) * (2 / c) ^ k := by positivity
  obtain ⟨h1, h2⟩ := p357_b_bounds c θ hc
  have hre : 0 < (p357_b c θ).re := by linarith
  have h := p357_N_const_mul d ((((k.factorial : ℝ) / (2 * Real.pi) * (2 / c) ^ k : ℝ) : ℂ) *
    Complex.exp (-(k : ℂ) * Complex.I * θ))
    (fun y : EuclideanSpace ℝ (Fin d) => Complex.exp (-(p357_b c θ) * (‖y‖ : ℂ) ^ 2))
  have hfun : p357_Hev d k c θ = fun y : EuclideanSpace ℝ (Fin d) =>
      ((((k.factorial : ℝ) / (2 * Real.pi) * (2 / c) ^ k : ℝ) : ℂ) *
        Complex.exp (-(k : ℂ) * Complex.I * θ)) *
      (fun y : EuclideanSpace ℝ (Fin d) => Complex.exp (-(p357_b c θ) * (‖y‖ : ℂ) ^ 2)) y := rfl
  rw [hfun, h, p357_N_gauss d _ hre, ← ofReal_norm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hK0, p357_norm_exp_kI, mul_one, ← ENNReal.ofReal_mul hK0]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hK0)
  refine Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hre.le) ?_ (by positivity)
  rw [div_le_iff₀ hre]
  exact h2

theorem p357_Hev_repr (d k : ℕ) (c : ℝ) (hc : 0 < c) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ θ, p357_Hev d k c θ y ∂(MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) (2 * Real.pi)))
      = ((‖y‖ ^ (2 * k) * Real.exp (-c * ‖y‖ ^ 2) : ℝ) : ℂ) := by
  rw [← p357_even_repr k c hc ‖y‖, intervalIntegral.integral_of_le (by positivity)]
  rfl

theorem p357_N_even (d k : ℕ) (c : ℝ) (hc : 0 < c) :
    p357_N d (fun y => ((‖y‖ ^ (2 * k) * Real.exp (-c * ‖y‖ ^ 2) : ℝ) : ℂ))
      ≤ ENNReal.ofReal (3 ^ ((d : ℝ) / 2) * k.factorial * (2 / c) ^ k) := by
  have hrepr : (fun y : EuclideanSpace ℝ (Fin d) =>
      ((‖y‖ ^ (2 * k) * Real.exp (-c * ‖y‖ ^ 2) : ℝ) : ℂ)) = fun y =>
      ∫ θ, p357_Hev d k c θ y ∂(MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) (2 * Real.pi))) := by
    funext y
    rw [p357_Hev_repr d k c hc y]
  rw [hrepr]
  refine (p357_mink d _ (p357_Hev d k c) (p357_Hev_meas d k c) (p357_Hev_int d k c hc)).trans ?_
  refine (MeasureTheory.lintegral_mono (p357_Hev_N d k c hc)).trans ?_
  rw [MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hpi := Real.pi_ne_zero
  rw [sub_zero]
  field_simp

theorem p357_odd_ineq (k : ℕ) (u t : ℝ) (hu : 0 ≤ u) :
    u ^ (2 * (k + 1)) * Real.exp (-(1 + t ^ 2) * u ^ 2) ≤
      (1 + t ^ 2)⁻¹ * (u ^ (2 * k) * Real.exp (-1 * u ^ 2) +
        u ^ (2 * (k + 1)) * Real.exp (-1 * u ^ 2)) := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  have hE : Real.exp (-(1 + t ^ 2) * u ^ 2) =
      Real.exp (-1 * u ^ 2) * Real.exp (-(t ^ 2 * u ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hs : 0 ≤ t ^ 2 * u ^ 2 := by positivity
  have h1 : Real.exp (-(t ^ 2 * u ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : t ^ 2 * u ^ 2 * Real.exp (-(t ^ 2 * u ^ 2)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (t ^ 2 * u ^ 2)]
  have hpw : u ^ (2 * (k + 1)) = u ^ (2 * k) * u ^ 2 := by ring
  rw [hE, hpw]
  have hA : 0 ≤ u ^ (2 * k) * Real.exp (-1 * u ^ 2) := by positivity
  have hu2 : 0 ≤ u ^ 2 := by positivity
  have h3 : u ^ 2 * Real.exp (-(t ^ 2 * u ^ 2)) * (1 + t ^ 2) ≤ 1 + u ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hu2, h2]
  calc u ^ (2 * k) * u ^ 2 * (Real.exp (-1 * u ^ 2) * Real.exp (-(t ^ 2 * u ^ 2))) * (1 + t ^ 2)
      = (u ^ (2 * k) * Real.exp (-1 * u ^ 2)) *
          (u ^ 2 * Real.exp (-(t ^ 2 * u ^ 2)) * (1 + t ^ 2)) := by ring
    _ ≤ (u ^ (2 * k) * Real.exp (-1 * u ^ 2)) * (1 + u ^ 2) := mul_le_mul_of_nonneg_left h3 hA
    _ = _ := by ring

theorem p357_odd_repr (k : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    ∫ t : ℝ, (Real.sqrt Real.pi)⁻¹ * (u ^ (2 * (k + 1)) * Real.exp (-(1 + t ^ 2) * u ^ 2)) =
      u ^ (2 * k + 1) * Real.exp (-u ^ 2) := by
  have e : ∀ t : ℝ,
      (Real.sqrt Real.pi)⁻¹ * (u ^ (2 * (k + 1)) * Real.exp (-(1 + t ^ 2) * u ^ 2)) =
      ((Real.sqrt Real.pi)⁻¹ * u ^ (2 * (k + 1)) * Real.exp (-u ^ 2)) *
        Real.exp (-(u ^ 2) * t ^ 2) := by
    intro t
    have e2 : Real.exp (-(1 + t ^ 2) * u ^ 2) =
        Real.exp (-u ^ 2) * Real.exp (-(u ^ 2) * t ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e2]; ring
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul, integral_gaussian]
  rcases hu.eq_or_lt with h0 | h0
  · subst h0
    rw [zero_pow (by omega : 2 * (k + 1) ≠ 0), zero_pow (by omega : 2 * k + 1 ≠ 0)]
    simp only [mul_zero, zero_mul]
  · have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hu0 : u ≠ 0 := h0.ne'
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq h0.le]
    field_simp
    ring

noncomputable def p357_Hod (d k : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
    ((‖y‖ ^ (2 * (k + 1)) * Real.exp (-(1 + t ^ 2) * ‖y‖ ^ 2) : ℝ) : ℂ)

theorem p357_Hod_meas (d k : ℕ) : Measurable (Function.uncurry (p357_Hod d k)) := by
  have h : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => p357_Hod d k p.1 p.2) := by
    unfold p357_Hod
    fun_prop
  exact h.measurable

theorem p357_Hod_int (d k : ℕ) :
    MeasureTheory.Integrable (Function.uncurry (p357_Hod d k))
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod MeasureTheory.volume) := by
  have hg := integrable_inv_one_add_sq.mul_prod
    (((p357_int_pow_gauss d (2 * k) 1 one_pos).add
      (p357_int_pow_gauss d (2 * (k + 1)) 1 one_pos)).const_mul (Real.sqrt Real.pi)⁻¹)
  refine hg.mono' (p357_Hod_meas d k).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => ?_))
  have hsp : 0 ≤ (Real.sqrt Real.pi)⁻¹ := by positivity
  have h := p357_odd_ineq k ‖p.2‖ p.1 (norm_nonneg _)
  show ‖p357_Hod d k p.1 p.2‖ ≤ (1 + p.1 ^ 2)⁻¹ * ((Real.sqrt Real.pi)⁻¹ *
    (‖p.2‖ ^ (2 * k) * Real.exp (-1 * ‖p.2‖ ^ 2) +
      ‖p.2‖ ^ (2 * (k + 1)) * Real.exp (-1 * ‖p.2‖ ^ 2)))
  unfold p357_Hod
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hsp,
    Real.norm_of_nonneg (by positivity)]
  calc (Real.sqrt Real.pi)⁻¹ * (‖p.2‖ ^ (2 * (k + 1)) * Real.exp (-(1 + p.1 ^ 2) * ‖p.2‖ ^ 2))
      ≤ (Real.sqrt Real.pi)⁻¹ * ((1 + p.1 ^ 2)⁻¹ * (‖p.2‖ ^ (2 * k) * Real.exp (-1 * ‖p.2‖ ^ 2) +
          ‖p.2‖ ^ (2 * (k + 1)) * Real.exp (-1 * ‖p.2‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left h hsp
    _ = _ := by ring

theorem p357_Hod_N (d k : ℕ) (t : ℝ) :
    p357_N d (p357_Hod d k t) ≤ ENNReal.ofReal
      ((Real.sqrt Real.pi)⁻¹ * (3 ^ ((d : ℝ) / 2) * (k + 1).factorial * 2 ^ (k + 1)) *
        (1 + t ^ 2)⁻¹) := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsp : 0 ≤ (Real.sqrt Real.pi)⁻¹ := by positivity
  have h := p357_N_const_mul d (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ)
    (fun y : EuclideanSpace ℝ (Fin d) =>
      ((‖y‖ ^ (2 * (k + 1)) * Real.exp (-(1 + t ^ 2) * ‖y‖ ^ 2) : ℝ) : ℂ))
  have hfun : p357_Hod d k t = fun y : EuclideanSpace ℝ (Fin d) =>
      (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * (fun y : EuclideanSpace ℝ (Fin d) =>
        ((‖y‖ ^ (2 * (k + 1)) * Real.exp (-(1 + t ^ 2) * ‖y‖ ^ 2) : ℝ) : ℂ)) y := rfl
  rw [hfun, h, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hsp]
  refine (mul_le_mul' le_rfl (p357_N_even d (k + 1) (1 + t ^ 2) hpos)).trans ?_
  rw [← ENNReal.ofReal_mul hsp]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (2 / (1 + t ^ 2)) ^ (k + 1) ≤ 2 ^ (k + 1) * (1 + t ^ 2)⁻¹ := by
    rw [div_pow, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← inv_pow]
    have hle : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
    have h0 : 0 ≤ (1 + t ^ 2)⁻¹ := by positivity
    calc ((1 + t ^ 2)⁻¹) ^ (k + 1) = ((1 + t ^ 2)⁻¹) ^ k * (1 + t ^ 2)⁻¹ := pow_succ _ _
      _ ≤ 1 * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (pow_le_one₀ h0 hle) h0
      _ = _ := one_mul _
  have hc : 0 ≤ 3 ^ ((d : ℝ) / 2) * ((k + 1).factorial : ℝ) := by positivity
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hc) hsp)
    (le_of_eq (by ring))

theorem p357_Hod_repr (d k : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ t : ℝ, p357_Hod d k t y = ((‖y‖ ^ (2 * k + 1) * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ) := by
  rw [← p357_odd_repr k ‖y‖ (norm_nonneg y), ← integral_complex_ofReal]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  show p357_Hod d k t y = _
  unfold p357_Hod
  rw [← Complex.ofReal_mul]

theorem p357_N_odd (d k : ℕ) :
    p357_N d (fun y => ((‖y‖ ^ (2 * k + 1) * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ))
      ≤ ENNReal.ofReal
        (Real.sqrt Real.pi * (3 ^ ((d : ℝ) / 2) * (k + 1).factorial * 2 ^ (k + 1))) := by
  have hrepr : (fun y : EuclideanSpace ℝ (Fin d) =>
      ((‖y‖ ^ (2 * k + 1) * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ)) =
      fun y => ∫ t : ℝ, p357_Hod d k t y := by
    funext y
    rw [p357_Hod_repr d k y]
  rw [hrepr]
  refine (p357_mink d MeasureTheory.volume (p357_Hod d k) (p357_Hod_meas d k)
    (p357_Hod_int d k)).trans ?_
  refine (MeasureTheory.lintegral_mono (p357_Hod_N d k)).trans ?_
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    (integrable_inv_one_add_sq.const_mul _) (Filter.Eventually.of_forall (fun t => by positivity)),
    MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi : (Real.sqrt Real.pi)⁻¹ * Real.pi = Real.sqrt Real.pi := by
    rw [inv_mul_eq_div, div_eq_iff hsp]
    exact (Real.mul_self_sqrt Real.pi_pos.le).symm
  have key : ∀ X : ℝ, (Real.sqrt Real.pi)⁻¹ * X * Real.pi = Real.sqrt Real.pi * X := by
    intro X
    calc (Real.sqrt Real.pi)⁻¹ * X * Real.pi = ((Real.sqrt Real.pi)⁻¹ * Real.pi) * X := by ring
      _ = Real.sqrt Real.pi * X := by rw [hpi]
  exact key _

theorem p357_int_exp (d : ℕ) (a : ℝ) :
    MeasureTheory.Integrable
      (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-‖y‖ ^ 2 + a * ‖y‖)) := by
  have hg := (p357_int_gauss d (1 / 2) (by norm_num)).const_mul (Real.exp (a ^ 2 / 2))
  refine hg.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall (fun y => ?_))
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [sq_nonneg (a - ‖y‖)]

theorem p357_int_cosh (d : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    MeasureTheory.Integrable
      (fun y : EuclideanSpace ℝ (Fin d) => Real.cosh (a * ‖y‖) * Real.exp (-‖y‖ ^ 2)) := by
  refine (p357_int_exp d a).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall (fun y => ?_))
  have hx : 0 ≤ a * ‖y‖ := by positivity
  rw [Real.norm_of_nonneg (by positivity), add_comm, Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [Real.cosh_eq]
  have h1 : Real.exp (-(a * ‖y‖)) ≤ Real.exp (a * ‖y‖) := Real.exp_le_exp.mpr (by linarith)
  linarith

theorem p357_int_sinh (d : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    MeasureTheory.Integrable
      (fun y : EuclideanSpace ℝ (Fin d) => Real.sinh (a * ‖y‖) * Real.exp (-‖y‖ ^ 2)) := by
  refine (p357_int_exp d a).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall (fun y => ?_))
  have hx : 0 ≤ a * ‖y‖ := by positivity
  have hs : 0 ≤ Real.sinh (a * ‖y‖) := by
    rw [Real.sinh_eq]
    have h0 : Real.exp (-(a * ‖y‖)) ≤ Real.exp (a * ‖y‖) := Real.exp_le_exp.mpr (by linarith)
    linarith
  rw [Real.norm_of_nonneg (mul_nonneg hs (Real.exp_pos _).le), add_comm, Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [Real.sinh_eq]
  have h1 := Real.exp_pos (-(a * ‖y‖))
  have h2 := Real.exp_pos (a * ‖y‖)
  linarith

/-- Series of monomials times the Gaussian. -/
theorem p357_series (d : ℕ) (m : ℕ → ℕ) (coef M : ℕ → ℝ) (hcoef : ∀ k, 0 ≤ coef k)
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (hG : MeasureTheory.Integrable G)
    (hsum : ∀ y, HasSum (fun k => coef k * (‖y‖ ^ (m k) * Real.exp (-‖y‖ ^ 2))) (G y))
    (hN : ∀ k, p357_N d (fun y => ((‖y‖ ^ (m k) * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ))
      ≤ ENNReal.ofReal (M k)) :
    p357_N d (fun y => ((G y : ℝ) : ℂ)) ≤ ∑' k, ENNReal.ofReal (coef k * M k) := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) => ((G y : ℝ) : ℂ)) = fun y =>
      ∑' k, ((coef k : ℝ) : ℂ) * ((‖y‖ ^ (m k) * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ) := by
    funext y
    have h := Complex.ofRealCLM.hasSum (hsum y)
    have h2 : HasSum (fun k => ((coef k : ℝ) : ℂ) *
        ((‖y‖ ^ (m k) * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ)) ((G y : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using h
    exact h2.tsum_eq.symm
  have e : ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin d)),
      ‖((coef k : ℝ) : ℂ) * ((‖y‖ ^ (m k) * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ)‖ₑ =
        ENNReal.ofReal (coef k * (‖y‖ ^ (m k) * Real.exp (-‖y‖ ^ 2))) := by
    intro k y
    rw [← Complex.ofReal_mul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (hcoef k) (by positivity))]
  have hs : ∑' k, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      ‖((coef k : ℝ) : ℂ) * ((‖y‖ ^ (m k) * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ)‖ₑ ≠ ⊤ := by
    simp_rw [e]
    have hlt := MeasureTheory.lintegral_tsum
      (μ := (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))))
      (f := fun (k : ℕ) (y : EuclideanSpace ℝ (Fin d)) =>
        ENNReal.ofReal (coef k * (‖y‖ ^ (m k) * Real.exp (-‖y‖ ^ 2))))
      (fun k => (Continuous.measurable (by fun_prop : Continuous
        (fun y : EuclideanSpace ℝ (Fin d) =>
          coef k * (‖y‖ ^ (m k) * Real.exp (-‖y‖ ^ 2))))).ennreal_ofReal.aemeasurable)
    rw [← hlt]
    have e2 : ∀ y : EuclideanSpace ℝ (Fin d),
        ∑' k, ENNReal.ofReal (coef k * (‖y‖ ^ (m k) * Real.exp (-‖y‖ ^ 2))) =
          ENNReal.ofReal (G y) := by
      intro y
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k => mul_nonneg (hcoef k) (by positivity)) (hsum y).summable, (hsum y).tsum_eq]
    simp_rw [e2]
    exact hG.lintegral_lt_top.ne
  rw [hfun]
  refine (p357_ser d _ (fun k => Continuous.measurable (by fun_prop)) hs).trans ?_
  refine ENNReal.tsum_le_tsum (fun k => ?_)
  rw [p357_N_const_mul d ((coef k : ℝ) : ℂ)
    (fun y => ((‖y‖ ^ (m k) * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ)),
    ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hcoef k), ENNReal.ofReal_mul (hcoef k)]
  exact mul_le_mul' le_rfl (hN k)

noncomputable def p357_S1 (d : ℕ) (a : ℝ) : ENNReal :=
  ∑' k : ℕ, ENNReal.ofReal (a ^ (2 * k) / ((2 * k).factorial : ℝ) *
    (3 ^ ((d : ℝ) / 2) * (k.factorial : ℝ) * 2 ^ k))

noncomputable def p357_S2 (d : ℕ) (a : ℝ) : ENNReal :=
  ∑' k : ℕ, ENNReal.ofReal (a ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
    (Real.sqrt Real.pi * (3 ^ ((d : ℝ) / 2) * ((k + 1).factorial : ℝ) * 2 ^ (k + 1))))

theorem p357_N_cosh (d : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    p357_N d (fun y => ((Real.cosh (a * ‖y‖) * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ)) ≤ p357_S1 d a := by
  refine p357_series d (fun k => 2 * k) (fun k => a ^ (2 * k) / ((2 * k).factorial : ℝ))
    (fun k => 3 ^ ((d : ℝ) / 2) * (k.factorial : ℝ) * 2 ^ k) (fun k => by positivity)
    (fun y => Real.cosh (a * ‖y‖) * Real.exp (-‖y‖ ^ 2)) (p357_int_cosh d a ha) ?_ ?_
  · intro y
    have h := (Real.hasSum_cosh (a * ‖y‖)).mul_right (Real.exp (-‖y‖ ^ 2))
    have e : (fun k : ℕ => a ^ (2 * k) / ((2 * k).factorial : ℝ) *
        (‖y‖ ^ (2 * k) * Real.exp (-‖y‖ ^ 2))) =
        fun k : ℕ => (a * ‖y‖) ^ (2 * k) / ((2 * k).factorial : ℝ) * Real.exp (-‖y‖ ^ 2) := by
      funext k
      rw [mul_pow]; ring
    show HasSum (fun k : ℕ => a ^ (2 * k) / ((2 * k).factorial : ℝ) *
        (‖y‖ ^ (2 * k) * Real.exp (-‖y‖ ^ 2))) _
    rw [e]
    exact h
  · intro k
    have h := p357_N_even d k 1 one_pos
    have e1 : ∀ y : EuclideanSpace ℝ (Fin d), -1 * ‖y‖ ^ 2 = -‖y‖ ^ 2 := fun y => by ring
    simp only [e1, div_one] at h
    exact h

theorem p357_N_sinh (d : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    p357_N d (fun y => ((Real.sinh (a * ‖y‖) * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ)) ≤ p357_S2 d a := by
  refine p357_series d (fun k => 2 * k + 1)
    (fun k => a ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
    (fun k => Real.sqrt Real.pi * (3 ^ ((d : ℝ) / 2) * ((k + 1).factorial : ℝ) * 2 ^ (k + 1)))
    (fun k => by positivity)
    (fun y => Real.sinh (a * ‖y‖) * Real.exp (-‖y‖ ^ 2)) (p357_int_sinh d a ha) ?_ ?_
  · intro y
    have h := (Real.hasSum_sinh (a * ‖y‖)).mul_right (Real.exp (-‖y‖ ^ 2))
    have e : (fun k : ℕ => a ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (‖y‖ ^ (2 * k + 1) * Real.exp (-‖y‖ ^ 2))) =
        fun k : ℕ => (a * ‖y‖) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
          Real.exp (-‖y‖ ^ 2) := by
      funext k
      rw [mul_pow]; ring
    show HasSum (fun k : ℕ => a ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (‖y‖ ^ (2 * k + 1) * Real.exp (-‖y‖ ^ 2))) _
    rw [e]
    exact h
  · intro k
    exact p357_N_odd d k

theorem p357_S1_mono (d : ℕ) (a A : ℝ) (ha : 0 ≤ a) (haA : a ≤ A) :
    p357_S1 d a ≤ p357_S1 d A := by
  unfold p357_S1
  refine ENNReal.tsum_le_tsum (fun k => ENNReal.ofReal_le_ofReal ?_)
  gcongr

theorem p357_S2_mono (d : ℕ) (a A : ℝ) (ha : 0 ≤ a) (haA : a ≤ A) :
    p357_S2 d a ≤ p357_S2 d A := by
  unfold p357_S2
  refine ENNReal.tsum_le_tsum (fun k => ENNReal.ofReal_le_ofReal ?_)
  gcongr

theorem p357_fact_le (k : ℕ) :
    (k.factorial : ℝ) * (k.factorial : ℝ) ≤ ((2 * k).factorial : ℝ) := by
  have h := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add k k)
  rw [← two_mul] at h
  exact_mod_cast h

theorem p357_fact_le' (k : ℕ) :
    ((k + 1).factorial : ℝ) * (k.factorial : ℝ) ≤ ((2 * k + 1).factorial : ℝ) := by
  have h := Nat.le_of_dvd (Nat.factorial_pos _)
    (Nat.factorial_mul_factorial_dvd_factorial_add (k + 1) k)
  have e : k + 1 + k = 2 * k + 1 := by ring
  rw [e] at h
  exact_mod_cast h

theorem p357_S1_fin (d : ℕ) (A : ℝ) (hA : 0 ≤ A) : p357_S1 d A ≠ ⊤ := by
  unfold p357_S1
  have hs : Summable (fun k : ℕ => A ^ (2 * k) / ((2 * k).factorial : ℝ) *
      (3 ^ ((d : ℝ) / 2) * (k.factorial : ℝ) * 2 ^ k)) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((Real.summable_pow_div_factorial (2 * A ^ 2)).mul_left (3 ^ ((d : ℝ) / 2)))
    have hf := p357_fact_le k
    have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    have h2k : (0 : ℝ) < (2 * k).factorial := by exact_mod_cast (2 * k).factorial_pos
    have h1 : (k.factorial : ℝ) / ((2 * k).factorial : ℝ) ≤ 1 / (k.factorial : ℝ) := by
      rw [div_le_div_iff₀ h2k hk]; linarith
    have hD : 0 ≤ 3 ^ ((d : ℝ) / 2) * (2 * A ^ 2) ^ k := by positivity
    calc A ^ (2 * k) / ((2 * k).factorial : ℝ) * (3 ^ ((d : ℝ) / 2) * (k.factorial : ℝ) * 2 ^ k)
        = 3 ^ ((d : ℝ) / 2) * (2 * A ^ 2) ^ k *
            ((k.factorial : ℝ) / ((2 * k).factorial : ℝ)) := by ring
      _ ≤ 3 ^ ((d : ℝ) / 2) * (2 * A ^ 2) ^ k * (1 / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hD
      _ = 3 ^ ((d : ℝ) / 2) * ((2 * A ^ 2) ^ k / (k.factorial : ℝ)) := by ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
  exact ENNReal.ofReal_ne_top

theorem p357_S2_fin (d : ℕ) (A : ℝ) (hA : 0 ≤ A) : p357_S2 d A ≠ ⊤ := by
  unfold p357_S2
  have hs : Summable (fun k : ℕ => A ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
      (Real.sqrt Real.pi * (3 ^ ((d : ℝ) / 2) * ((k + 1).factorial : ℝ) * 2 ^ (k + 1)))) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((Real.summable_pow_div_factorial (2 * A ^ 2)).mul_left
        (Real.sqrt Real.pi * 3 ^ ((d : ℝ) / 2) * (2 * A)))
    have hf := p357_fact_le' k
    have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    have h2k : (0 : ℝ) < (2 * k + 1).factorial := by exact_mod_cast (2 * k + 1).factorial_pos
    have h1 : ((k + 1).factorial : ℝ) / ((2 * k + 1).factorial : ℝ) ≤ 1 / (k.factorial : ℝ) := by
      rw [div_le_div_iff₀ h2k hk]; linarith
    have hD : 0 ≤ Real.sqrt Real.pi * 3 ^ ((d : ℝ) / 2) * (2 * A) * (2 * A ^ 2) ^ k := by
      positivity
    calc A ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
          (Real.sqrt Real.pi * (3 ^ ((d : ℝ) / 2) * ((k + 1).factorial : ℝ) * 2 ^ (k + 1)))
        = Real.sqrt Real.pi * 3 ^ ((d : ℝ) / 2) * (2 * A) * (2 * A ^ 2) ^ k *
            (((k + 1).factorial : ℝ) / ((2 * k + 1).factorial : ℝ)) := by ring
      _ ≤ Real.sqrt Real.pi * 3 ^ ((d : ℝ) / 2) * (2 * A) * (2 * A ^ 2) ^ k *
            (1 / (k.factorial : ℝ)) := mul_le_mul_of_nonneg_left h1 hD
      _ = Real.sqrt Real.pi * 3 ^ ((d : ℝ) / 2) * (2 * A) *
            ((2 * A ^ 2) ^ k / (k.factorial : ℝ)) := by ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
  exact ENNReal.ofReal_ne_top

theorem p357_N_exp (d : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    p357_N d (fun y => ((Real.exp (-‖y‖ ^ 2 + a * ‖y‖) : ℝ) : ℂ)) ≤
      p357_S1 d a + p357_S2 d a := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) =>
      ((Real.exp (-‖y‖ ^ 2 + a * ‖y‖) : ℝ) : ℂ)) = fun y =>
      ((Real.cosh (a * ‖y‖) * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ) +
        ((Real.sinh (a * ‖y‖) * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ) := by
    funext y
    rw [← Complex.ofReal_add, ← add_mul, Real.cosh_add_sinh, ← Real.exp_add, add_comm]
  rw [hfun]
  exact (p357_N_add d _ _ (Continuous.measurable (by fun_prop)) (p357_int_cosh d a ha).ofReal
    (p357_int_sinh d a ha).ofReal).trans (add_le_add (p357_N_cosh d a ha) (p357_N_sinh d a ha))

theorem p357_bound (d : ℕ) (A : ℝ) (hA : 0 ≤ A) : ∃ C : NNReal, ∀ a : ℝ, 0 ≤ a → a ≤ A →
    p357_N d (fun y => ((Real.exp (-‖y‖ ^ 2 + a * ‖y‖) : ℝ) : ℂ)) ≤ C := by
  refine ⟨(p357_S1 d A + p357_S2 d A).toNNReal, fun a ha haA => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.mpr ⟨p357_S1_fin d A hA, p357_S2_fin d A hA⟩)]
  exact (p357_N_exp d a ha).trans
    (add_le_add (p357_S1_mono d a A ha haA) (p357_S2_mono d a A ha haA))

theorem p357_FT_eq_fourier (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (hev : ∀ y, g (-y) = g y) : p357_FT d g = FourierTransform.fourier g := by
  funext x
  have h1 : p357_FT d g x = FourierTransformInv.fourierInv g x := by
    rw [Real.fourierInv_eq']
    unfold p357_FT
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    have hc : inner ℝ x y = inner ℝ y x := real_inner_comm y x
    have e : Complex.exp (2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x y : ℝ) : ℂ)) =
        Complex.exp (((2 * Real.pi * inner ℝ y x : ℝ) : ℂ) * Complex.I) := by
      congr 1
      rw [hc]; push_cast; ring
    simp only [smul_eq_mul]
    rw [e]
  rw [h1, Real.fourierInv_eq_fourier_comp_neg]
  have h2 : (fun y => g (-y)) = g := funext hev
  rw [h2]

theorem p357_inv (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℂ) (hgi : MeasureTheory.Integrable g)
    (hgc : Continuous g) (hF : MeasureTheory.Integrable (FourierTransform.fourier g))
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖g v‖ ≤ ∫ w, ‖FourierTransform.fourier g w‖ := by
  have h := hgi.fourierInv_fourier_eq hF (v := v) hgc.continuousAt
  rw [← h, Real.fourierInv_eq']
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun w => ?_))
  simp only [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

noncomputable def p357_g (d : ℕ) (a : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((Real.exp (-‖y‖ ^ 2 + a * ‖y‖) : ℝ) : ℂ)

theorem p357_g_val (d : ℕ) (hd : 0 < d) (r : ℝ) (hr : 0 ≤ r) :
    ‖p357_g d (Real.sqrt r) (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (Real.sqrt r / 2))‖ =
      Real.exp (r / 4) := by
  have hn : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (Real.sqrt r / 2)‖ = Real.sqrt r / 2 := by
    rw [PiLp.norm_single 2 (fun _ : Fin d => ℝ) (⟨0, hd⟩ : Fin d) (Real.sqrt r / 2),
      Real.norm_of_nonneg (by positivity)]
  have hs := Real.sq_sqrt hr
  unfold p357_g
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hn]
  congr 1
  linear_combination (1 / 4 : ℝ) * hs

theorem p357_lower (d : ℕ) (hd : 0 < d) (r : ℝ) (hr : 0 ≤ r) :
    ENNReal.ofReal (Real.exp (r / 4)) ≤ OMA.S_mo_474293.cConst d r := by
  have hgi : MeasureTheory.Integrable (p357_g d (Real.sqrt r)) :=
    (p357_int_exp d (Real.sqrt r)).ofReal
  have hgc : Continuous (p357_g d (Real.sqrt r)) := by
    unfold p357_g
    fun_prop
  have hev : ∀ y, p357_g d (Real.sqrt r) (-y) = p357_g d (Real.sqrt r) y := by
    intro y
    unfold p357_g
    rw [norm_neg]
  have hFeq := p357_FT_eq_fourier d (p357_g d (Real.sqrt r)) hev
  have hc : OMA.S_mo_474293.cConst d r =
      ∫⁻ x, ‖FourierTransform.fourier (p357_g d (Real.sqrt r)) x‖ₑ := by
    rw [← hFeq]
    rfl
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (FourierTransform.fourier (p357_g d (Real.sqrt r))) MeasureTheory.volume := by
    rw [← hFeq]
    exact (p357_FT_meas d _ hgc.measurable).aestronglyMeasurable
  rw [hc]
  by_cases hF : MeasureTheory.Integrable (FourierTransform.fourier (p357_g d (Real.sqrt r)))
  · have h1 := p357_inv d _ hgi hgc hF (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (Real.sqrt r / 2))
    rw [MeasureTheory.integral_norm_eq_lintegral_enorm hmeas, p357_g_val d hd r hr] at h1
    exact (ENNReal.ofReal_le_ofReal h1).trans ENNReal.ofReal_toReal_le
  · have htop : ∫⁻ x, ‖FourierTransform.fourier (p357_g d (Real.sqrt r)) x‖ₑ = ⊤ := by
      by_contra hne
      exact hF ⟨hmeas, MeasureTheory.hasFiniteIntegral_iff_enorm.mpr (lt_top_iff_ne_top.mpr hne)⟩
    rw [htop]
    exact le_top

end Mo474293Supplemented

open OMA.S_mo_474293 Mo474293Supplemented in
theorem OMA.solution : type_of% @OMA.S_mo_474293.main := by
  intro d hd
  refine ⟨fun r hr => p357_lower d hd r hr, ?_, ?_⟩
  · rintro ⟨C, hC⟩
    have h0 : (0 : ℝ) ≤ 4 * ((C : ℝ) + 1) := by positivity
    have h1 := (p357_lower d hd (4 * ((C : ℝ) + 1)) h0).trans (hC _ h0)
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff C.coe_nonneg] at h1
    have h2 : (C : ℝ) + 1 + 1 ≤ Real.exp (4 * ((C : ℝ) + 1) / 4) := by
      have h3 := Real.add_one_le_exp ((C : ℝ) + 1)
      have e : 4 * ((C : ℝ) + 1) / 4 = (C : ℝ) + 1 := by ring
      rw [e]
      exact h3
    linarith
  · intro U
    by_cases hU : 0 ≤ U
    · obtain ⟨C, hC⟩ := p357_bound d (Real.sqrt U) (Real.sqrt_nonneg U)
      refine ⟨C, fun r hr hrU => ?_⟩
      rw [p357_cConst_eq]
      exact hC (Real.sqrt r) (Real.sqrt_nonneg r) (Real.sqrt_le_sqrt hrU)
    · exact ⟨0, fun r hr hrU => absurd (hr.trans hrU) hU⟩
