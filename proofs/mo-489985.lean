import OMAStatements.S_mo_489985

import Mathlib

/-!
# MathOverflow 489985 without the nonnegativity of Z_n: still no such f, Z_n, M

Fix n ≥ 2 and let κ be the measure on (0, 1/n) × (0, ∞) with density k(s, x) = exp(−x²/(2s))/(π√(s(1−s)))
(`p326_K`, `p326_kappa`).
1. By the Gaussian integral the inner integral of k lies in [0, 1] for s ≤ 1/2, so κ is finite with mass γ ≤ 1/n
   (`p326_gauss`, `p326_inner_bd`, `p326_kappa_finite`, `p326_kappa_mass`).
2. Tonelli turns the hypothesis into E exp(λ Z_n) = exp(∫ (exp(λ f(x)) − 1) dκ) for all λ ≤ 0 (`p326_tonelli`,
   `p326_mgf`).
3. Both sides are analytic on the open left half-plane and agree on the negative reals, hence on the half-plane
   (`p326_halfplane`).
4. Letting the real part tend to 0 from the left (dominated convergence) gives the characteristic function
   φ_n(t) = exp(∫ (exp(i t f) − 1) dκ) (`p326_boundary`, `p326_charFun`), hence |1 − φ_n(t)| ≤ 4γ for every t
   (`p326_norm`).
5. The tail bound by the characteristic function (`measureReal_abs_gt_le_integral_charFun`) gives
   P(Z_n > M) ≤ P(|Z_n| > M) ≤ 8γ ≤ 8/n (`p326_tail`).
So n·P(Z_n > M) ≤ 8 for every n ≥ 2, which contradicts divergence to +∞. Continuity of f is used only for
measurability; f 0 = 0 and Z_n → 0 almost surely are not used.
-/

namespace Mo489985Corrected
open OMA.S_mo_489985 MeasureTheory Filter
open scoped Topology

/-- Half-plane identity: if the real moment generating functions satisfy
`mgf Z P lam = exp (mgf Y κ lam - γ)` for all `lam ≤ 0`, the same identity holds for the complex
moment generating functions on the open left half-plane (identity theorem). -/
theorem p326_halfplane {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : MeasureTheory.Measure Ω} {κ : MeasureTheory.Measure Ω'} {Z : Ω → ℝ} {Y : Ω' → ℝ} {γ : ℝ}
    (hZ : ∀ lam ≤ (0 : ℝ), MeasureTheory.Integrable (fun ω => Real.exp (lam * Z ω)) P)
    (hY : ∀ lam ≤ (0 : ℝ), MeasureTheory.Integrable (fun ω => Real.exp (lam * Y ω)) κ)
    (heq : ∀ lam ≤ (0 : ℝ),
      ProbabilityTheory.mgf Z P lam = Real.exp (ProbabilityTheory.mgf Y κ lam - γ))
    {z : ℂ} (hz : z.re < 0) :
    ProbabilityTheory.complexMGF Z P z =
      Complex.exp (ProbabilityTheory.complexMGF Y κ z - (γ : ℂ)) := by
  have hsubZ : Set.Iio (0 : ℝ) ⊆ interior (ProbabilityTheory.integrableExpSet Z P) :=
    interior_maximal (fun t ht => hZ t (le_of_lt ht)) isOpen_Iio
  have hsubY : Set.Iio (0 : ℝ) ⊆ interior (ProbabilityTheory.integrableExpSet Y κ) :=
    interior_maximal (fun t ht => hY t (le_of_lt ht)) isOpen_Iio
  have hF : AnalyticOnNhd ℂ (ProbabilityTheory.complexMGF Z P) {w : ℂ | w.re < 0} :=
    ProbabilityTheory.analyticOnNhd_complexMGF.mono (fun w hw => hsubZ hw)
  have hG : AnalyticOnNhd ℂ
      (fun w => Complex.exp (ProbabilityTheory.complexMGF Y κ w - (γ : ℂ))) {w : ℂ | w.re < 0} := by
    intro w hw
    have h1 : AnalyticAt ℂ (ProbabilityTheory.complexMGF Y κ) w :=
      ProbabilityTheory.analyticOnNhd_complexMGF w (hsubY hw)
    exact (h1.sub analyticAt_const).cexp
  have hpre : IsPreconnected {w : ℂ | w.re < 0} := (convex_halfSpace_re_lt 0).isPreconnected
  have hmem : (((-1 : ℝ) : ℂ)) ∈ {w : ℂ | w.re < 0} := by
    show (((-1 : ℝ) : ℂ)).re < 0
    rw [Complex.ofReal_re]
    norm_num
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hF hG hpre hmem ?_ hz
  have h_real : ∃ᶠ (x : ℝ) in 𝓝[≠] (-1 : ℝ), ProbabilityTheory.complexMGF Z P (x : ℂ) =
      Complex.exp (ProbabilityTheory.complexMGF Y κ (x : ℂ) - (γ : ℂ)) := by
    have hev : ∀ᶠ (x : ℝ) in 𝓝[≠] (-1 : ℝ), x < 0 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
    refine (hev.mono fun x hx => ?_).frequently
    rw [ProbabilityTheory.complexMGF_ofReal, ProbabilityTheory.complexMGF_ofReal, heq x hx.le,
      Complex.ofReal_exp, Complex.ofReal_sub]
  rw [Filter.frequently_iff_seq_forall] at h_real ⊢
  obtain ⟨xs, hx_tendsto, hx_eq⟩ := h_real
  refine ⟨fun n => ((xs n : ℝ) : ℂ), ?_, fun n => hx_eq n⟩
  rw [tendsto_nhdsWithin_iff] at hx_tendsto ⊢
  constructor
  · rw [Filter.tendsto_ofReal_iff]
    exact hx_tendsto.1
  · filter_upwards [hx_tendsto.2] with n hn
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hn ⊢
    intro h
    exact hn (Complex.ofReal_injective h)

/-- Boundary limit: the complex moment generating function is continuous from the left half-plane
at a point of the imaginary axis (dominated convergence). -/
theorem p326_boundary {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hint : MeasureTheory.Integrable (fun ω => Real.exp (-X ω)) μ) (t : ℝ) :
    Filter.Tendsto (fun ε : ℝ => ProbabilityTheory.complexMGF X μ (-(ε : ℂ) + (t : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (ProbabilityTheory.complexMGF X μ ((t : ℂ) * Complex.I))) := by
  unfold ProbabilityTheory.complexMGF
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun ω => 1 + Real.exp (-X ω)) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun ε => ?_
    have hm : Measurable (fun ω => Complex.exp ((-(ε : ℂ) + (t : ℂ) * Complex.I) * (X ω : ℂ))) := by
      fun_prop
    exact hm.aestronglyMeasurable
  · have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [hev, self_mem_nhdsWithin] with ε hε1 hε0
    refine Filter.Eventually.of_forall fun ω => ?_
    have hε0' : (0 : ℝ) < ε := hε0
    rw [Complex.norm_exp]
    have hre : ((-(ε : ℂ) + (t : ℂ) * Complex.I) * (X ω : ℂ)).re = -ε * X ω := by
      simp only [Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.I_re,
        Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_zero,
        mul_one, sub_zero, zero_add, add_zero, neg_zero, sub_self]
    rw [hre]
    by_cases h : 0 ≤ X ω
    · have h1 : Real.exp (-ε * X ω) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith [Real.exp_pos (-X ω)]
    · have h1 : Real.exp (-ε * X ω) ≤ Real.exp (-X ω) := Real.exp_le_exp.mpr (by nlinarith)
      linarith
  · exact (MeasureTheory.integrable_const (1 : ℝ)).add hint
  · refine Filter.Eventually.of_forall fun ω => ?_
    have hc : Continuous
        (fun ε : ℝ => Complex.exp ((-(ε : ℂ) + (t : ℂ) * Complex.I) * (X ω : ℂ))) := by
      fun_prop
    have h0 := hc.tendsto 0
    simp only [Complex.ofReal_zero, neg_zero, zero_add] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0

/-- The characteristic function of the law of `Z` is the exponential of the shifted complex
moment generating function of `Y` on the imaginary axis. -/
theorem p326_charFun {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : MeasureTheory.Measure Ω} {κ : MeasureTheory.Measure Ω'}
    [MeasureTheory.IsFiniteMeasure P] [MeasureTheory.IsFiniteMeasure κ]
    {Z : Ω → ℝ} {Y : Ω' → ℝ} {γ : ℝ} (hZm : Measurable Z) (hYm : Measurable Y)
    (hZ : ∀ lam ≤ (0 : ℝ), MeasureTheory.Integrable (fun ω => Real.exp (lam * Z ω)) P)
    (hY : ∀ lam ≤ (0 : ℝ), MeasureTheory.Integrable (fun ω => Real.exp (lam * Y ω)) κ)
    (heq : ∀ lam ≤ (0 : ℝ),
      ProbabilityTheory.mgf Z P lam = Real.exp (ProbabilityTheory.mgf Y κ lam - γ))
    (t : ℝ) :
    MeasureTheory.charFun (P.map Z) t =
      Complex.exp (ProbabilityTheory.complexMGF Y κ ((t : ℂ) * Complex.I) - (γ : ℂ)) := by
  rw [← ProbabilityTheory.complexMGF_mul_I hZm.aemeasurable]
  have hZ1 : MeasureTheory.Integrable (fun ω => Real.exp (-Z ω)) P := by
    have h := hZ (-1) (by norm_num)
    simpa only [neg_one_mul] using h
  have hY1 : MeasureTheory.Integrable (fun ω => Real.exp (-Y ω)) κ := by
    have h := hY (-1) (by norm_num)
    simpa only [neg_one_mul] using h
  have h1 := p326_boundary hZm hZ1 t
  have h2 := p326_boundary hYm hY1 t
  have h3 : Filter.Tendsto (fun ε : ℝ => Complex.exp
      (ProbabilityTheory.complexMGF Y κ (-(ε : ℂ) + (t : ℂ) * Complex.I) - (γ : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.exp (ProbabilityTheory.complexMGF Y κ ((t : ℂ) * Complex.I) - (γ : ℂ)))) :=
    (Complex.continuous_exp.tendsto _).comp (h2.sub_const _)
  refine tendsto_nhds_unique (h1.congr' ?_) h3
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : (0 : ℝ) < ε := hε
  refine p326_halfplane hZ hY heq ?_
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  linarith

/-- Uniform bound for `1 - charFun`. -/
theorem p326_norm {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : MeasureTheory.Measure Ω} {κ : MeasureTheory.Measure Ω'}
    [MeasureTheory.IsFiniteMeasure P] [MeasureTheory.IsFiniteMeasure κ]
    {Z : Ω → ℝ} {Y : Ω' → ℝ} (hZm : Measurable Z) (hYm : Measurable Y)
    (hZ : ∀ lam ≤ (0 : ℝ), MeasureTheory.Integrable (fun ω => Real.exp (lam * Z ω)) P)
    (hY : ∀ lam ≤ (0 : ℝ), MeasureTheory.Integrable (fun ω => Real.exp (lam * Y ω)) κ)
    (heq : ∀ lam ≤ (0 : ℝ), ProbabilityTheory.mgf Z P lam =
      Real.exp (ProbabilityTheory.mgf Y κ lam - κ.real Set.univ))
    (hγ : κ.real Set.univ ≤ 1 / 2) (t : ℝ) :
    ‖1 - MeasureTheory.charFun (P.map Z) t‖ ≤ 4 * κ.real Set.univ := by
  rw [p326_charFun hZm hYm hZ hY heq t, norm_sub_rev]
  have hγ0 : 0 ≤ κ.real Set.univ := MeasureTheory.measureReal_nonneg
  have h1 : ‖ProbabilityTheory.complexMGF Y κ ((t : ℂ) * Complex.I)‖ ≤ κ.real Set.univ := by
    have h := ProbabilityTheory.norm_complexMGF_le_mgf (X := Y) (μ := κ)
      (z := (t : ℂ) * Complex.I)
    have hre : ((t : ℂ) * Complex.I).re = 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self]
    rw [hre, ProbabilityTheory.mgf_zero'] at h
    exact h
  have h2 : ‖ProbabilityTheory.complexMGF Y κ ((t : ℂ) * Complex.I) -
      ((κ.real Set.univ : ℝ) : ℂ)‖ ≤ 2 * κ.real Set.univ := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hγ0]
    linarith
  have h3 := Complex.norm_exp_sub_one_le (x := ProbabilityTheory.complexMGF Y κ
    ((t : ℂ) * Complex.I) - ((κ.real Set.univ : ℝ) : ℂ)) (by linarith)
  linarith

/-- Tail bound from the characteristic function. -/
theorem p326_tail {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : MeasureTheory.Measure Ω} {κ : MeasureTheory.Measure Ω'}
    [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsFiniteMeasure κ]
    {Z : Ω → ℝ} {Y : Ω' → ℝ} (hZm : Measurable Z) (hYm : Measurable Y)
    (hZ : ∀ lam ≤ (0 : ℝ), MeasureTheory.Integrable (fun ω => Real.exp (lam * Z ω)) P)
    (hY : ∀ lam ≤ (0 : ℝ), MeasureTheory.Integrable (fun ω => Real.exp (lam * Y ω)) κ)
    (heq : ∀ lam ≤ (0 : ℝ), ProbabilityTheory.mgf Z P lam =
      Real.exp (ProbabilityTheory.mgf Y κ lam - κ.real Set.univ))
    (hγ : κ.real Set.univ ≤ 1 / 2) {M : ℝ} (hM : 0 < M) :
    P.real {ω | M < Z ω} ≤ 8 * κ.real Set.univ := by
  have hmap : MeasureTheory.IsProbabilityMeasure (P.map Z) :=
    MeasureTheory.Measure.isProbabilityMeasure_map hZm.aemeasurable
  have h1 := MeasureTheory.measureReal_abs_gt_le_integral_charFun (μ := P.map Z) hM
  have h2 : ‖∫ t in (-2 * M⁻¹)..(2 * M⁻¹), 1 - MeasureTheory.charFun (P.map Z) t‖ ≤
      4 * κ.real Set.univ * |2 * M⁻¹ - (-2 * M⁻¹)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t _ => p326_norm hZm hYm hZ hY heq hγ t)
  have h3 : P.real {ω | M < Z ω} ≤ (P.map Z).real {x | M < |x|} := by
    have h4 : P.real {ω | M < Z ω} = (P.map Z).real (Set.Ioi M) := by
      rw [MeasureTheory.map_measureReal_apply hZm measurableSet_Ioi]
      rfl
    rw [h4]
    exact MeasureTheory.measureReal_mono (fun x hx => lt_of_lt_of_le hx (le_abs_self x))
  have hMi : 0 < M⁻¹ := inv_pos.mpr hM
  have h5 : |2 * M⁻¹ - (-2 * M⁻¹)| = 4 * M⁻¹ := by
    rw [abs_of_nonneg (by linarith)]
    ring
  rw [h5] at h2
  have h6 : 2⁻¹ * M * (4 * κ.real Set.univ * (4 * M⁻¹)) = 8 * κ.real Set.univ := by
    rw [show 2⁻¹ * M * (4 * κ.real Set.univ * (4 * M⁻¹)) = 8 * κ.real Set.univ * (M * M⁻¹) by ring,
      mul_inv_cancel₀ hM.ne', mul_one]
  have h7 : 2⁻¹ * M * ‖∫ t in (-2 * M⁻¹)..(2 * M⁻¹), 1 - MeasureTheory.charFun (P.map Z) t‖ ≤
      2⁻¹ * M * (4 * κ.real Set.univ * (4 * M⁻¹)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- The kernel of the statement. -/
noncomputable def p326_K (p : ℝ × ℝ) : ℝ :=
  Real.exp (-p.2 ^ 2 / (2 * p.1)) / (Real.pi * Real.sqrt (p.1 * (1 - p.1)))

/-- The base measure: Lebesgue measure on `(0, a) × (0, ∞)`. -/
noncomputable def p326_rho (a : ℝ) : MeasureTheory.Measure (ℝ × ℝ) :=
  (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) a)).prod
    (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))

/-- The finite measure with density `p326_K` with respect to `p326_rho a`. -/
noncomputable def p326_kappa (a : ℝ) : MeasureTheory.Measure (ℝ × ℝ) :=
  (p326_rho a).withDensity (fun p => ((Real.toNNReal (p326_K p) : NNReal) : ENNReal))

theorem p326_K_nonneg (p : ℝ × ℝ) : 0 ≤ p326_K p :=
  div_nonneg (Real.exp_pos _).le (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))

theorem p326_K_meas : Measurable p326_K := by
  unfold p326_K
  fun_prop

/-- The inner Gaussian integral. -/
theorem p326_gauss {s : ℝ} (hs : 0 < s) :
    MeasureTheory.IntegrableOn (fun x : ℝ => p326_K (s, x)) (Set.Ioi 0) ∧
    ∫ x in Set.Ioi (0 : ℝ), p326_K (s, x) =
      Real.sqrt (Real.pi / (1 / (2 * s))) / 2 / (Real.pi * Real.sqrt (s * (1 - s))) := by
  have hfun : (fun x : ℝ => p326_K (s, x)) =
      fun x : ℝ => Real.exp (-(1 / (2 * s)) * x ^ 2) / (Real.pi * Real.sqrt (s * (1 - s))) := by
    funext x
    have h : -x ^ 2 / (2 * s) = -(1 / (2 * s)) * x ^ 2 := by ring
    show Real.exp (-x ^ 2 / (2 * s)) / (Real.pi * Real.sqrt (s * (1 - s))) = _
    rw [h]
  rw [hfun]
  constructor
  · exact ((integrable_exp_neg_mul_sq (b := 1 / (2 * s)) (by positivity)).integrableOn).div_const _
  · rw [MeasureTheory.integral_div, integral_gaussian_Ioi]

theorem p326_gauss_le {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) :
    Real.sqrt (Real.pi / (1 / (2 * s))) / 2 / (Real.pi * Real.sqrt (s * (1 - s))) ≤ 1 := by
  have hpi := Real.two_le_pi
  have hpos : 0 < s * (1 - s) := mul_pos hs (by linarith)
  have hden : 0 < Real.pi * Real.sqrt (s * (1 - s)) :=
    mul_pos Real.pi_pos (Real.sqrt_pos.mpr hpos)
  rw [div_le_one hden, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : Real.pi / (1 / (2 * s)) = 2 * Real.pi * s := by
    rw [one_div, div_inv_eq_mul]
    ring
  have h2 : (Real.pi * Real.sqrt (s * (1 - s)) * 2) ^ 2 = 4 * Real.pi ^ 2 * (s * (1 - s)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hpos.le]
    ring
  rw [h1, h2]
  have h3 : 0 ≤ 2 * Real.pi * s * (2 * Real.pi * (1 - s) - 1) :=
    mul_nonneg (by positivity) (by nlinarith)
  nlinarith [h3]

theorem p326_inner_bd {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) :
    0 ≤ ∫ x in Set.Ioi (0 : ℝ), p326_K (s, x) ∧ ∫ x in Set.Ioi (0 : ℝ), p326_K (s, x) ≤ 1 := by
  refine ⟨MeasureTheory.integral_nonneg (fun x => p326_K_nonneg _), ?_⟩
  rw [(p326_gauss hs).2]
  exact p326_gauss_le hs hs2

/-- The kernel is integrable and its total mass is at most `a`. -/
theorem p326_K_int {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2) :
    MeasureTheory.Integrable p326_K (p326_rho a) ∧ ∫ p, p326_K p ∂(p326_rho a) ≤ a := by
  have hbd : ∀ s ∈ Set.Ioo (0 : ℝ) a, 0 ≤ ∫ x in Set.Ioi (0 : ℝ), p326_K (s, x) ∧
      ∫ x in Set.Ioi (0 : ℝ), p326_K (s, x) ≤ 1 :=
    fun s hs => p326_inner_bd hs.1 (by linarith [hs.2])
  have hint : MeasureTheory.Integrable p326_K (p326_rho a) := by
    unfold p326_rho
    rw [MeasureTheory.integrable_prod_iff p326_K_meas.aestronglyMeasurable]
    refine ⟨MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo
      (fun s hs => (p326_gauss hs.1).1), ?_⟩
    refine MeasureTheory.Integrable.of_bound ?_ 1 ?_
    · exact p326_K_meas.aestronglyMeasurable.norm.integral_prod_right'
    · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo (fun s hs => ?_)
      have h : (fun x => ‖p326_K (s, x)‖) = fun x => p326_K (s, x) :=
        funext fun x => Real.norm_of_nonneg (p326_K_nonneg _)
      rw [h, Real.norm_of_nonneg (hbd s hs).1]
      exact (hbd s hs).2
  refine ⟨hint, ?_⟩
  unfold p326_rho at hint ⊢
  rw [MeasureTheory.integral_prod _ hint]
  have h1 : ∫ s in Set.Ioo (0 : ℝ) a, ∫ x in Set.Ioi (0 : ℝ), p326_K (s, x) ≤
      ∫ s in Set.Ioo (0 : ℝ) a, (1 : ℝ) :=
    MeasureTheory.setIntegral_mono_on hint.integral_prod_left
      (MeasureTheory.integrable_const (1 : ℝ)) measurableSet_Ioo (fun s hs => (hbd s hs).2)
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le ha.le,
    sub_zero] at h1
  exact h1

theorem p326_kappa_integrable {a : ℝ} {g : ℝ × ℝ → ℝ} :
    MeasureTheory.Integrable g (p326_kappa a) ↔
      MeasureTheory.Integrable (fun p => p326_K p * g p) (p326_rho a) := by
  unfold p326_kappa
  rw [MeasureTheory.integrable_withDensity_iff_integrable_smul
    (f := fun p => Real.toNNReal (p326_K p)) p326_K_meas.real_toNNReal]
  have h : (fun p => Real.toNNReal (p326_K p) • g p) = fun p => p326_K p * g p := by
    funext p
    rw [NNReal.smul_def, Real.coe_toNNReal _ (p326_K_nonneg p), smul_eq_mul]
  rw [h]

theorem p326_kappa_integral {a : ℝ} (g : ℝ × ℝ → ℝ) :
    ∫ p, g p ∂(p326_kappa a) = ∫ p, p326_K p * g p ∂(p326_rho a) := by
  unfold p326_kappa
  rw [integral_withDensity_eq_integral_smul
    (f := fun p => Real.toNNReal (p326_K p)) p326_K_meas.real_toNNReal]
  have h : (fun p => Real.toNNReal (p326_K p) • g p) = fun p => p326_K p * g p := by
    funext p
    rw [NNReal.smul_def, Real.coe_toNNReal _ (p326_K_nonneg p), smul_eq_mul]
  rw [h]

theorem p326_kappa_finite {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2) :
    MeasureTheory.IsFiniteMeasure (p326_kappa a) :=
  MeasureTheory.isFiniteMeasure_withDensity_ofReal (p326_K_int ha ha2).1.2

theorem p326_kappa_mass (a : ℝ) :
    (p326_kappa a).real Set.univ = ∫ p, p326_K p ∂(p326_rho a) := by
  have h := p326_kappa_integral (a := a) (fun _ => (1 : ℝ))
  rw [MeasureTheory.integral_const, smul_eq_mul, mul_one] at h
  rw [h]
  simp only [mul_one]

/-- Tonelli: joint integrability of `K * exp (lam * f)` and the identification of the product
integral of `K * (exp (lam * f) - 1)` with the iterated integral of the statement. -/
theorem p326_tonelli {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2) {f : ℝ → ℝ} (hf : Measurable f)
    (lam : ℝ)
    (hb : ∀ s ∈ Set.Ioo (0 : ℝ) a,
      MeasureTheory.IntegrableOn (fun x =>
          Real.exp (-x ^ 2 / (2 * s)) * (Real.exp (lam * f x) - 1) /
            (Real.pi * Real.sqrt (s * (1 - s)))) (Set.Ioi 0))
    (hc : IntervalIntegrable (fun s => ∫ x in Set.Ioi 0,
          Real.exp (-x ^ 2 / (2 * s)) * (Real.exp (lam * f x) - 1) /
            (Real.pi * Real.sqrt (s * (1 - s)))) MeasureTheory.volume 0 a) :
    MeasureTheory.Integrable (fun p : ℝ × ℝ => p326_K p * Real.exp (lam * f p.2))
      (p326_rho a) ∧
    ∫ p, p326_K p * (Real.exp (lam * f p.2) - 1) ∂(p326_rho a) =
      ∫ s in (0 : ℝ)..a, ∫ x in Set.Ioi 0,
          Real.exp (-x ^ 2 / (2 * s)) * (Real.exp (lam * f x) - 1) /
            (Real.pi * Real.sqrt (s * (1 - s))) := by
  have hKint := (p326_K_int ha ha2).1
  have hc' : MeasureTheory.IntegrableOn (fun s => ∫ x in Set.Ioi 0,
          Real.exp (-x ^ 2 / (2 * s)) * (Real.exp (lam * f x) - 1) /
            (Real.pi * Real.sqrt (s * (1 - s)))) (Set.Ioo 0 a) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mp hc
  have hpt : ∀ s x : ℝ, Real.exp (-x ^ 2 / (2 * s)) * (Real.exp (lam * f x) - 1) /
            (Real.pi * Real.sqrt (s * (1 - s))) + p326_K (s, x) =
      p326_K (s, x) * Real.exp (lam * f x) := by
    intro s x
    simp only [p326_K]
    ring
  have hFmeas : Measurable (fun p : ℝ × ℝ => p326_K p * Real.exp (lam * f p.2)) :=
    p326_K_meas.mul (Real.measurable_exp.comp ((hf.comp measurable_snd).const_mul lam))
  have hFnn : ∀ p : ℝ × ℝ, 0 ≤ p326_K p * Real.exp (lam * f p.2) :=
    fun p => mul_nonneg (p326_K_nonneg p) (Real.exp_pos _).le
  have hsec : ∀ s ∈ Set.Ioo (0 : ℝ) a, MeasureTheory.Integrable
      (fun x => p326_K (s, x) * Real.exp (lam * f x))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro s hs
    have h := (hb s hs).add (p326_gauss hs.1).1
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    exact hpt s x
  have hsecint : ∀ s ∈ Set.Ioo (0 : ℝ) a,
      ∫ x in Set.Ioi (0 : ℝ), p326_K (s, x) * Real.exp (lam * f x) =
      (∫ x in Set.Ioi 0, Real.exp (-x ^ 2 / (2 * s)) * (Real.exp (lam * f x) - 1) /
            (Real.pi * Real.sqrt (s * (1 - s)))) + ∫ x in Set.Ioi (0 : ℝ), p326_K (s, x) := by
    intro s hs
    rw [← MeasureTheory.integral_add (hb s hs) (p326_gauss hs.1).1]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => (hpt s x).symm)
  have hF : MeasureTheory.Integrable (fun p : ℝ × ℝ => p326_K p * Real.exp (lam * f p.2))
      (p326_rho a) := by
    unfold p326_rho at hKint ⊢
    rw [MeasureTheory.integrable_prod_iff hFmeas.aestronglyMeasurable]
    refine ⟨MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo hsec, ?_⟩
    have hsum := hc'.add hKint.integral_prod_left
    refine hsum.congr (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
    have hn : (fun x => ‖p326_K (s, x) * Real.exp (lam * f x)‖) =
        fun x => p326_K (s, x) * Real.exp (lam * f x) :=
      funext fun x => Real.norm_of_nonneg (hFnn (s, x))
    show _ = ∫ x, ‖p326_K (s, x) * Real.exp (lam * f x)‖
      ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
    rw [hn]
    exact (hsecint s hs).symm
  refine ⟨hF, ?_⟩
  have hD : MeasureTheory.Integrable
      (fun p : ℝ × ℝ => p326_K p * (Real.exp (lam * f p.2) - 1)) (p326_rho a) := by
    refine (hF.sub hKint).congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply]
    ring
  unfold p326_rho at hD ⊢
  rw [MeasureTheory.integral_prod _ hD, intervalIntegral.integral_of_le ha.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show p326_K (s, x) * (Real.exp (lam * f x) - 1) = _
  simp only [p326_K]
  ring

/-- Integrability of `exp (lam * Y)` with respect to `κ` and the hypothesis of the statement in
terms of the moment generating function of `Y = f ∘ snd` under `κ`. -/
theorem p326_mgf {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2) {f : ℝ → ℝ} (hf : Measurable f)
    (lam : ℝ)
    (hb : ∀ s ∈ Set.Ioo (0 : ℝ) a,
      MeasureTheory.IntegrableOn (fun x =>
          Real.exp (-x ^ 2 / (2 * s)) * (Real.exp (lam * f x) - 1) /
            (Real.pi * Real.sqrt (s * (1 - s)))) (Set.Ioi 0))
    (hc : IntervalIntegrable (fun s => ∫ x in Set.Ioi 0,
          Real.exp (-x ^ 2 / (2 * s)) * (Real.exp (lam * f x) - 1) /
            (Real.pi * Real.sqrt (s * (1 - s)))) MeasureTheory.volume 0 a) :
    MeasureTheory.Integrable (fun p : ℝ × ℝ => Real.exp (lam * f p.2)) (p326_kappa a) ∧
    ProbabilityTheory.mgf (fun p : ℝ × ℝ => f p.2) (p326_kappa a) lam -
        (p326_kappa a).real Set.univ =
      ∫ s in (0 : ℝ)..a, ∫ x in Set.Ioi 0,
          Real.exp (-x ^ 2 / (2 * s)) * (Real.exp (lam * f x) - 1) /
            (Real.pi * Real.sqrt (s * (1 - s))) := by
  obtain ⟨hF, hI⟩ := p326_tonelli ha ha2 hf lam hb hc
  refine ⟨p326_kappa_integrable.mpr hF, ?_⟩
  rw [← hI, p326_kappa_mass a]
  unfold ProbabilityTheory.mgf
  rw [p326_kappa_integral, ← MeasureTheory.integral_sub hF (p326_K_int ha ha2).1]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  ring

end Mo489985Corrected

open scoped Topology in
open OMA.S_mo_489985 Mo489985Corrected MeasureTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_489985.main := by
  rintro ⟨Ω, mΩ, P, hP, Z, f, M, hfc, -, hM, hZm, -, hyp, htend⟩
  obtain ⟨n, hn9, hn2⟩ :=
    ((Filter.tendsto_atTop.mp htend 9).and (Filter.eventually_ge_atTop 2)).exists
  have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have ha : 0 < 1 / (n : ℝ) := by positivity
  have ha2 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2'
  have hfin : MeasureTheory.IsFiniteMeasure (p326_kappa (1 / (n : ℝ))) := p326_kappa_finite ha ha2
  have hmass : (p326_kappa (1 / (n : ℝ))).real Set.univ ≤ 1 / (n : ℝ) := by
    rw [p326_kappa_mass]
    exact (p326_K_int ha ha2).2
  have hfm : Measurable f := hfc.measurable
  have hZint : ∀ lam ≤ (0 : ℝ),
      MeasureTheory.Integrable (fun ω => Real.exp (lam * Z n ω)) P :=
    fun lam hl => (hyp n hn2 lam hl).1
  have hY : ∀ lam ≤ (0 : ℝ), MeasureTheory.Integrable
      (fun p : ℝ × ℝ => Real.exp (lam * f p.2)) (p326_kappa (1 / (n : ℝ))) :=
    fun lam hl => (p326_mgf ha ha2 hfm lam (hyp n hn2 lam hl).2.1 (hyp n hn2 lam hl).2.2.1).1
  have heq : ∀ lam ≤ (0 : ℝ), ProbabilityTheory.mgf (Z n) P lam =
      Real.exp (ProbabilityTheory.mgf (fun p : ℝ × ℝ => f p.2) (p326_kappa (1 / (n : ℝ))) lam -
        (p326_kappa (1 / (n : ℝ))).real Set.univ) := by
    intro lam hl
    obtain ⟨h1, h2, h3, h4⟩ := hyp n hn2 lam hl
    have hpos : 0 < ∫ ω, Real.exp (lam * Z n ω) ∂P := ProbabilityTheory.mgf_pos h1
    rw [(p326_mgf ha ha2 hfm lam h2 h3).2, ← h4, Real.exp_log hpos]
    rfl
  have htail := p326_tail (hZm n) (hfm.comp measurable_snd) hZint hY heq (hmass.trans ha2) hM
  have hle : (n : ℝ) * P.real {ω | M < Z n ω} ≤ 8 := by
    calc (n : ℝ) * P.real {ω | M < Z n ω} ≤ (n : ℝ) * (8 * (1 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (htail.trans (by linarith)) hn0.le
      _ = 8 := by
          rw [show (n : ℝ) * (8 * (1 / (n : ℝ))) = 8 * ((n : ℝ) * (1 / (n : ℝ))) by ring,
            mul_one_div_cancel hn0.ne', mul_one]
  linarith
