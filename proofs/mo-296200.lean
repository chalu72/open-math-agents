import OMAStatements.S_mo_296200

import Mathlib

/-!
# MathOverflow 296200 with a profile that is smooth at the pole

Part 1: take a smooth bump ψ ≥ 0 supported in (ε/4, 3ε/4), let K(r), S(r) be the integrals over [0, r] of cosh·ψ and
sinh·ψ, and put f(r) = sinh r·(1 + t K(r)) - cosh r·t S(r). Then f is C^∞, f'' = f + tψ ≥ f, and f = sinh for r < ε/4.
For r ≥ ε the integrals are constants K > S > 0; t > 0 is the root of (1 + tK)² - (tS)² = a², which gives
f(r) = a sinh(r - c) with c = arsinh(tS/a) > 0, and c < ε because 0 < f(ε). On r > 0, f' > 0 gives f > 0.
Part 2: W = f' sinh - f cosh has W' = (f'' - f) sinh ≥ 0 on (0, ε) and W(ε) = 0, so f/sinh is nonincreasing and
f ≥ a sinh on (0, ε], which forces f'(0) ≥ a > 1.
-/

namespace Mo296200Corrected
open OMA.S_mo_296200

/-- A smooth bump supported in the middle half of `(0, ε)`. -/
theorem p153_bump (ε : ℝ) (hε : 0 < ε) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
    (∀ s, 0 ≤ ψ s) ∧ (∀ s, s ≤ ε / 4 → ψ s = 0) ∧ (∀ s, ε ≤ s → ψ s = 0) ∧ 0 < ψ (ε / 2) := by
  let b : ContDiffBump (ε / 2) := ⟨ε / 8, ε / 4, by linarith, by linarith⟩
  refine ⟨fun s => b s, b.contDiff, fun s => b.nonneg, fun s hs => ?_, fun s hs => ?_, ?_⟩
  · apply b.zero_of_le_dist
    change ε / 4 ≤ dist s (ε / 2)
    rw [Real.dist_eq, abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · apply b.zero_of_le_dist
    change ε / 4 ≤ dist s (ε / 2)
    rw [Real.dist_eq]
    exact le_trans (by linarith) (le_abs_self _)
  · apply b.pos_of_mem_ball
    exact Metric.mem_ball_self b.rOut_pos

/-- The primitive of a smooth function vanishing up to `ε / 4` and from `ε` on. -/
theorem p153_prim (ε : ℝ) (hε : 0 < ε) (g : ℝ → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (h0 : ∀ s, s ≤ ε / 4 → g s = 0) (h1 : ∀ s, ε ≤ s → g s = 0) (hn : ∀ s, 0 ≤ s → 0 ≤ g s)
    (hp : 0 < g (ε / 2)) :
    ∃ k : ℝ → ℝ, (∀ r, HasDerivAt k (g r) r) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) k ∧
      (∀ r, r ≤ ε / 4 → k r = 0) ∧ (∀ r, ε ≤ r → k r = k ε) ∧ (∀ r, 0 ≤ r → 0 ≤ k r) ∧
      0 < k ε := by
  have hc : Continuous g := hg.continuous
  have hd : ∀ r, HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, g s) (g r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine ⟨fun r => ∫ s in (0 : ℝ)..r, g s, hd, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_infty_iff_deriv]
    refine ⟨fun r => (hd r).differentiableAt, ?_⟩
    have : deriv (fun r => ∫ s in (0 : ℝ)..r, g s) = g := funext fun r => (hd r).deriv
    rw [this]
    exact hg
  · intro r hr
    apply intervalIntegral.integral_zero_ae
    refine Filter.Eventually.of_forall fun s hs => h0 s ?_
    have := hs.2
    exact this.trans (max_le (by linarith) hr)
  · intro r hr
    have e := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 ε)
      (hc.intervalIntegrable (μ := MeasureTheory.volume) ε r)
    have z : ∫ s in ε..r, g s = 0 := by
      apply intervalIntegral.integral_zero_ae
      refine Filter.Eventually.of_forall fun s hs => h1 s ?_
      have := hs.1
      rw [min_eq_left hr] at this
      exact this.le
    change ∫ s in (0 : ℝ)..r, g s = ∫ s in (0 : ℝ)..ε, g s
    rw [← e, z, add_zero]
  · intro r hr
    exact intervalIntegral.integral_nonneg hr fun s hs => hn s hs.1
  · exact intervalIntegral.integral_pos hε hc.continuousOn (fun s hs => hn s hs.1.le)
      ⟨ε / 2, ⟨by linarith, by linarith⟩, hp⟩

/-- The positive root of the quadratic equation for the amplitude `t`. -/
theorem p153_quad (a C S : ℝ) (ha : 1 < a) (hS : 0 < S) (hCS : S < C) :
    ∃ t : ℝ, 0 < t ∧ (1 + t * C) ^ 2 - (t * S) ^ 2 = a ^ 2 := by
  have hD : 0 < C ^ 2 - S ^ 2 := by nlinarith
  have ha2 : 0 < a ^ 2 - 1 := by nlinarith
  have hq : 0 < (C ^ 2 - S ^ 2) * (a ^ 2 - 1) := mul_pos hD ha2
  have hs := Real.sq_sqrt (show 0 ≤ C ^ 2 + (C ^ 2 - S ^ 2) * (a ^ 2 - 1) by positivity)
  have hl : C < √(C ^ 2 + (C ^ 2 - S ^ 2) * (a ^ 2 - 1)) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  generalize √(C ^ 2 + (C ^ 2 - S ^ 2) * (a ^ 2 - 1)) = q at hs hl
  refine ⟨(q - C) / (C ^ 2 - S ^ 2), div_pos (by linarith) hD, ?_⟩
  have ht : (q - C) / (C ^ 2 - S ^ 2) * (C ^ 2 - S ^ 2) = q - C := div_mul_cancel₀ _ hD.ne'
  generalize (q - C) / (C ^ 2 - S ^ 2) = t at ht
  have h2 : (t * (C ^ 2 - S ^ 2) + C) ^ 2 = C ^ 2 + (C ^ 2 - S ^ 2) * (a ^ 2 - 1) := by
    rw [ht, ← hs]; ring
  have h3 : (C ^ 2 - S ^ 2) * ((1 + t * C) ^ 2 - (t * S) ^ 2 - a ^ 2) = 0 := by
    linear_combination h2
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd h hD.ne'
  · linarith

theorem p153_part1 : ∀ (a ε : ℝ), 1 < a → 0 < ε → ε ≤ 1 →
      ∃ (c : ℝ) (f f' f'' : ℝ → ℝ),
        0 < c ∧ c < ε ∧
        (∀ r : ℝ, HasDerivAt f (f' r) r) ∧
        (∀ r : ℝ, HasDerivAt f' (f'' r) r) ∧
        Continuous f'' ∧
        f 0 = 0 ∧ f' 0 = 1 ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, |r| < δ → f r = Real.sinh r) ∧
        (∀ r : ℝ, ε ≤ r → f r = a * Real.sinh (r - c)) ∧
        (∀ r : ℝ, 0 < r → 0 < f r ∧ -f'' r / f r ≤ -1) := by
  intro a ε ha hε _
  obtain ⟨ψ, hψ, hψ0, hψl, hψr, hψp⟩ := p153_bump ε hε
  -- `j` is the primitive of `exp (-s) ψ`, `k` of `sinh s ψ`; then `j + k` is that of `cosh s ψ`
  obtain ⟨k, hk, hks, hkl, hkr, hk0, hkp⟩ := p153_prim ε hε (fun s => Real.sinh s * ψ s)
    (Real.contDiff_sinh.mul hψ) (fun s hs => by simp only [hψl s hs, mul_zero])
    (fun s hs => by simp only [hψr s hs, mul_zero])
    (fun s hs => mul_nonneg (Real.sinh_nonneg_iff.mpr hs) (hψ0 s))
    (mul_pos (Real.sinh_pos_iff.mpr (by linarith)) hψp)
  obtain ⟨j, hj, hjs, hjl, hjr, hj0, hjp⟩ := p153_prim ε hε
    (fun s => (Real.cosh s - Real.sinh s) * ψ s)
    ((Real.contDiff_cosh.sub Real.contDiff_sinh).mul hψ)
    (fun s hs => by simp only [hψl s hs, mul_zero])
    (fun s hs => by simp only [hψr s hs, mul_zero])
    (fun s _ => mul_nonneg (sub_nonneg.mpr (Real.sinh_lt_cosh s).le) (hψ0 s))
    (mul_pos (sub_pos.mpr (Real.sinh_lt_cosh _)) hψp)
  obtain ⟨t, ht, hq⟩ := p153_quad a (j ε + k ε) (k ε) ha hkp (by linarith)
  have hf : ∀ r, HasDerivAt
      (fun r => Real.sinh r * (1 + t * (j r + k r)) - Real.cosh r * (t * k r))
      (Real.cosh r * (1 + t * (j r + k r)) - Real.sinh r * (t * k r)) r := by
    intro r
    have h := ((Real.hasDerivAt_sinh r).mul ((((hj r).add (hk r)).const_mul t).const_add 1)).sub
      ((Real.hasDerivAt_cosh r).mul ((hk r).const_mul t))
    refine HasDerivAt.congr_deriv h ?_
    simp only [Pi.add_apply]
    ring
  have hf' : ∀ r, HasDerivAt
      (fun r => Real.cosh r * (1 + t * (j r + k r)) - Real.sinh r * (t * k r))
      (Real.sinh r * (1 + t * (j r + k r)) - Real.cosh r * (t * k r) + t * ψ r) r := by
    intro r
    have h := ((Real.hasDerivAt_cosh r).mul ((((hj r).add (hk r)).const_mul t).const_add 1)).sub
      ((Real.hasDerivAt_sinh r).mul ((hk r).const_mul t))
    refine HasDerivAt.congr_deriv h ?_
    simp only [Pi.add_apply]
    linear_combination (t * ψ r) * Real.cosh_sq_sub_sinh_sq r
  have hfs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun r => Real.sinh r * (1 + t * (j r + k r)) - Real.cosh r * (t * k r)) :=
    (Real.contDiff_sinh.mul (contDiff_const.add (contDiff_const.mul (hjs.add hks)))).sub
      (Real.contDiff_cosh.mul (contDiff_const.mul hks))
  have hpos : ∀ r, 0 < r →
      0 < Real.sinh r * (1 + t * (j r + k r)) - Real.cosh r * (t * k r) := by
    have hm : StrictMonoOn
        (fun r => Real.sinh r * (1 + t * (j r + k r)) - Real.cosh r * (t * k r))
        (Set.Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0) hfs.continuous.continuousOn
      intro r hr
      rw [interior_Ici] at hr
      have hr0 : 0 ≤ r := le_of_lt hr
      rw [(hf r).deriv]
      have h1 := Real.sinh_lt_cosh r
      have h2 := Real.cosh_pos r
      have h3 := mul_nonneg ht.le (hj0 r hr0)
      have h4 := mul_nonneg ht.le (hk0 r hr0)
      have h5 := mul_nonneg h2.le h3
      have h6 := mul_nonneg (sub_nonneg.mpr h1.le) h4
      nlinarith
    intro r hr
    have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr.le) hr
    simp only [Real.sinh_zero, zero_mul, hkl 0 (by linarith), mul_zero, sub_zero] at h
    exact h
  have ha0 : 0 < a := by linarith
  have hsc : Real.sinh (Real.arsinh (t * k ε / a)) = t * k ε / a := Real.sinh_arsinh _
  have hcc : Real.cosh (Real.arsinh (t * k ε / a)) = (1 + t * (j ε + k ε)) / a := by
    have hp : 0 < (1 + t * (j ε + k ε)) / a := by positivity
    have h := Real.cosh_sq (Real.arsinh (t * k ε / a))
    rw [hsc] at h
    refine (sq_eq_sq₀ (Real.cosh_pos _).le hp.le).mp ?_
    rw [h, div_pow, div_pow]
    field_simp
    linarith
  have hout : ∀ r, ε ≤ r → Real.sinh r * (1 + t * (j r + k r)) - Real.cosh r * (t * k r)
      = a * Real.sinh (r - Real.arsinh (t * k ε / a)) := by
    intro r hr
    rw [Real.sinh_sub, hsc, hcc, hjr r hr, hkr r hr]
    field_simp
  refine ⟨Real.arsinh (t * k ε / a), _, _, _, ?_, ?_, hf, hf', ?_, ?_, ?_, hfs, ?_, hout, ?_⟩
  · exact Real.arsinh_pos_iff.mpr (by positivity)
  · have h := hpos ε hε
    rw [hout ε le_rfl] at h
    have h2 := Real.sinh_pos_iff.mp ((mul_pos_iff_of_pos_left ha0).mp h)
    linarith
  · exact hfs.continuous.add (continuous_const.mul hψ.continuous)
  · simp only [Real.sinh_zero, zero_mul, hkl 0 (by linarith), mul_zero, sub_zero]
  · simp only [Real.sinh_zero, Real.cosh_zero, hkl 0 (by linarith),
      hjl 0 (by linarith), mul_zero, sub_zero, add_zero, one_mul]
  · refine ⟨ε / 4, by linarith, fun r hr => ?_⟩
    have hr' : r ≤ ε / 4 := (le_abs_self r).trans hr.le
    simp only [hkl r hr', hjl r hr', mul_zero, sub_zero, add_zero, mul_one]
  · intro r hr
    have h := hpos r hr
    refine ⟨h, ?_⟩
    rw [div_le_iff₀ h]
    have := mul_nonneg ht.le (hψ0 r)
    linarith

theorem p153_part2 : ∀ (a ε : ℝ), 1 < a → 0 < ε →
      ∀ (f f' f'' : ℝ → ℝ),
        (∀ r : ℝ, HasDerivAt f (f' r) r) →
        (∀ r : ℝ, HasDerivAt f' (f'' r) r) →
        f 0 = 0 → f' 0 = 1 →
        (∀ r : ℝ, ε ≤ r → f r = a * Real.sinh r) →
        ¬ (∀ r ∈ Set.Ioo 0 ε, f r ≤ f'' r) := by
  intro a ε ha hε f f' f'' hf hf' f0 f'0 hout hcon
  have hfε : f ε = a * Real.sinh ε := hout ε le_rfl
  have hf'ε : f' ε = a * Real.cosh ε := by
    have h1 : HasDerivWithinAt f (f' ε) (Set.Ici ε) ε := (hf ε).hasDerivWithinAt
    have h2 : HasDerivWithinAt f (a * Real.cosh ε) (Set.Ici ε) ε :=
      ((Real.hasDerivAt_sinh ε).const_mul a).hasDerivWithinAt.congr
        (fun r hr => hout r hr) hfε
    exact (uniqueDiffWithinAt_Ici ε).eq_deriv _ h1 h2
  -- the Wronskian is monotone on `[0, ε]` and vanishes at `ε`
  have hW : ∀ r, HasDerivAt (fun r => f' r * Real.sinh r - f r * Real.cosh r)
      ((f'' r - f r) * Real.sinh r) r := by
    intro r
    refine HasDerivAt.congr_deriv
      (((hf' r).mul (Real.hasDerivAt_sinh r)).sub ((hf r).mul (Real.hasDerivAt_cosh r))) ?_
    ring
  have hWm : MonotoneOn (fun r => f' r * Real.sinh r - f r * Real.cosh r) (Set.Icc 0 ε) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 ε)
      (fun r _ => (hW r).continuousAt.continuousWithinAt)
      (fun r _ => (hW r).differentiableAt.differentiableWithinAt)
    intro r hr
    rw [interior_Icc] at hr
    rw [(hW r).deriv]
    exact mul_nonneg (sub_nonneg.mpr (hcon r hr)) (Real.sinh_nonneg_iff.mpr hr.1.le)
  have hWn : ∀ r ∈ Set.Icc 0 ε, f' r * Real.sinh r - f r * Real.cosh r ≤ 0 := by
    intro r hr
    have h := hWm hr (Set.right_mem_Icc.mpr hε.le) hr.2
    simp only [hfε, hf'ε] at h
    linarith
  -- hence `f / sinh` is antitone on `(0, ε]`
  have hQ : ∀ r, 0 < r → HasDerivAt (fun r => f r / Real.sinh r)
      ((f' r * Real.sinh r - f r * Real.cosh r) / Real.sinh r ^ 2) r := fun r hr =>
    (hf r).div (Real.hasDerivAt_sinh r) (Real.sinh_pos_iff.mpr hr).ne'
  have hQm : AntitoneOn (fun r => f r / Real.sinh r) (Set.Ioc 0 ε) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 ε)
      (fun r hr => (hQ r hr.1).continuousAt.continuousWithinAt)
      (fun r hr => (hQ r (interior_subset hr).1).differentiableAt.differentiableWithinAt)
    intro r hr
    have hr' := interior_subset hr
    rw [(hQ r hr'.1).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (hWn r ⟨hr'.1.le, hr'.2⟩) (sq_nonneg _)
  have hge : ∀ r ∈ Set.Ioc 0 ε, a * Real.sinh r ≤ f r := by
    intro r hr
    have h := hQm hr (Set.right_mem_Ioc.mpr hε) hr.2
    simp only [hfε] at h
    rw [mul_div_cancel_right₀ _ (Real.sinh_pos_iff.mpr hε).ne',
      le_div_iff₀ (Real.sinh_pos_iff.mpr hr.1)] at h
    exact h
  -- contradiction with `f' 0 = 1 < a`
  have hd : HasDerivAt (fun r => f r - a * Real.sinh r) (f' 0 - a * Real.cosh 0) 0 :=
    (hf 0).sub ((Real.hasDerivAt_sinh 0).const_mul a)
  have hlim := hd.tendsto_slope_zero_right
  have hnn : 0 ≤ f' 0 - a * Real.cosh 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT hε] with r hr
    simp only [zero_add, f0, Real.sinh_zero, mul_zero, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hr.1.le) (sub_nonneg.mpr (hge r hr))
  rw [f'0, Real.cosh_zero] at hnn
  linarith

end Mo296200Corrected

open OMA.S_mo_296200 Mo296200Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_296200.main := by
  exact ⟨p153_part1, p153_part2⟩
