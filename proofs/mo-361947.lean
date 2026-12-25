import OMAStatements.S_mo_361947

import Mathlib

/-!
# MathOverflow 361947 on one circle: the principal eigenvalue exists, is positive and simple

The equation L u = λ u is u″ = X u′ + (c − λ) u, treated as a first-order system for (u, u′). Global existence,
uniqueness, linearity, the maximum principle and smoothness of solutions are `p334_global_exists` …
`p334_smooth`, `p334_ex`, `p334_uniq`; continuity in the parameter on [0, 1] (Gronwall) is `p334_cont`.
1. The set (`p334_A`): λ such that there is a solution u > 0 with u(x + 1) = ρ u(x) for some ρ ≥ 1.
2. 0 is in the set (`p334_cone`, `p334_zero_mem`): for c ≥ 0 the cone u ≥ 0, u′ ≥ 0 is forward invariant, and
   a 2×2 Perron step (quadratic formula) gives the solution.
3. The set is bounded above (`p334_A_bound`): z = u′/u has z(1) = z(0) and z′ = X z + c − λ − z², so by Rolle
   λ ≤ sup X²/4 + sup c.
4. The set is closed (`p334_closed`): normalise the initial values to the unit circle, take a convergent
   subsequence; the limit is nonnegative, hence positive (`p334_pos_of_nonneg`).
5. At the supremum the multiplier is 1 when P(1) ≤ P(0), P a primitive of X (`p334_exists_le`): if ρ > 1, the
   transformed equation v″ = (X − 2φ′/φ) v′ − μ v (`p334_transform`, `p334_untransform`) has second multiplier
   e^{P(1)−P(0)}/ρ² < 1 at μ = 0 (`p334_d0`), and a perturbation argument (`p334_pert`) gives a positive solution
   for some μ > 0 with multiplier still ≥ 1, against the supremum. The case P(1) > P(0) follows by the reflection
   x ↦ −x (`p334_reflect`, `p334_exists`). So there is a positive periodic eigenfunction.
6. The eigenvalue is positive (`p334_lam_pos`: integrating factor and Rolle, using c ≥ 0, c ≢ 0), minimal among
   real eigenvalues (`p334_minimal`: transform by the positive eigenfunction, then the maximum principle) and
   simple (`p334_simple`: the transformed solution is periodic with v″ = X̃ v′, hence constant).
7. Translation to the statement's definitions for `Fin 1` (`p334_of_eig`, `p334_to_eig`, `p334_main`).
-/

namespace Mo361947Corrected
open OMA.S_mo_361947
open scoped ContDiff

/-- Weighted bound for a primitive: if `‖F s‖ ≤ D cosh (lam s)` then
`‖∫₀ᵗ F‖ ≤ (D / lam) cosh (lam t)`. -/
theorem p334_int_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) (D lam : ℝ) (hlam : 0 < lam) (hD : 0 ≤ D)
    (hF : ∀ s, ‖F s‖ ≤ D * Real.cosh (lam * s)) (t : ℝ) :
    ‖∫ s in (0:ℝ)..t, F s‖ ≤ D / lam * Real.cosh (lam * t) := by
  have hint : IntervalIntegrable (fun s => D * Real.cosh (lam * s)) MeasureTheory.volume 0 t :=
    Continuous.intervalIntegrable
      (continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id))) 0 t
  have h1 : ‖∫ s in (0:ℝ)..t, F s‖ ≤ |∫ s in (0:ℝ)..t, D * Real.cosh (lam * s)| :=
    intervalIntegral.norm_integral_le_abs_of_norm_le (Filter.Eventually.of_forall hF) hint
  have h2 : ∫ s in (0:ℝ)..t, D * Real.cosh (lam * s) = D / lam * Real.sinh (lam * t) := by
    have hd : ∀ x ∈ Set.uIcc (0:ℝ) t,
        HasDerivAt (fun s => D / lam * Real.sinh (lam * s)) (D * Real.cosh (lam * x)) x := by
      intro x _
      have h := ((Real.hasDerivAt_sinh (lam * x)).comp x
        ((hasDerivAt_id x).const_mul lam)).const_mul (D / lam)
      have hl : lam ≠ 0 := hlam.ne'
      have e : D / lam * (Real.cosh (lam * x) * (lam * 1)) = D * Real.cosh (lam * x) := by
        field_simp
      rw [e] at h
      exact h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, mul_zero, Real.sinh_zero,
      mul_zero, sub_zero]
  rw [h2, abs_mul, abs_of_nonneg (div_nonneg hD hlam.le)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg hD hlam.le))
  rw [Real.abs_sinh, ← Real.cosh_abs (lam * t)]
  exact (Real.sinh_lt_cosh _).le

/-- Global existence for a continuous, uniformly Lipschitz field with bounded value at `0`:
Banach fixed point for the integral equation on bounded continuous functions with the weight
`1 / cosh (lam t)`, `lam = K + 1`. -/
theorem p334_global_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v : ℝ → E → E) (K G : ℝ) (hK0 : 0 ≤ K)
    (hc : Continuous (Function.uncurry v))
    (hK : ∀ t x y, ‖v t x - v t y‖ ≤ K * ‖x - y‖) (hG : ∀ t, ‖v t 0‖ ≤ G) (x₀ : E) :
    ∃ y : ℝ → E, y 0 = x₀ ∧ ∀ t, HasDerivAt y (v t (y t)) t := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  obtain ⟨lam, hlam_def⟩ : ∃ lam : ℝ, lam = K + 1 := ⟨_, rfl⟩
  have hlam : 0 < lam := by rw [hlam_def]; positivity
  have hcosh : Continuous (fun s : ℝ => Real.cosh (lam * s)) :=
    Real.continuous_cosh.comp (continuous_const.mul continuous_id)
  have hcont : ∀ φ : BoundedContinuousFunction ℝ E,
      Continuous (fun s => v s (Real.cosh (lam * s) • φ s)) := by
    intro φ
    exact hc.comp (continuous_id.prodMk (hcosh.smul φ.continuous))
  have hbd : ∀ (φ : BoundedContinuousFunction ℝ E) (s : ℝ),
      ‖v s (Real.cosh (lam * s) • φ s)‖ ≤ (K * ‖φ‖ + G) * Real.cosh (lam * s) := by
    intro φ s
    have h1 := hK s (Real.cosh (lam * s) • φ s) 0
    have h2 : ‖v s (Real.cosh (lam * s) • φ s)‖
        ≤ ‖v s (Real.cosh (lam * s) • φ s) - v s 0‖ + ‖v s 0‖ := by
      have h := norm_add_le (v s (Real.cosh (lam * s) • φ s) - v s 0) (v s 0)
      rwa [sub_add_cancel] at h
    have h3 : ‖Real.cosh (lam * s) • φ s - 0‖ ≤ Real.cosh (lam * s) * ‖φ‖ := by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (Real.cosh_pos _).le]
      exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm s) (Real.cosh_pos _).le
    have h4 := Real.one_le_cosh (lam * s)
    have h5 := hG s
    nlinarith [mul_le_mul_of_nonneg_left h3 hK0, mul_le_mul_of_nonneg_left h4 hG0]
  let Φ : BoundedContinuousFunction ℝ E → BoundedContinuousFunction ℝ E := fun φ =>
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t => (Real.cosh (lam * t))⁻¹ •
        (x₀ + ∫ s in (0:ℝ)..t, v s (Real.cosh (lam * s) • φ s)))
      ((hcosh.inv₀ (fun t => (Real.cosh_pos _).ne')).smul
        (continuous_const.add (intervalIntegral.continuous_primitive
          (fun a b => (hcont φ).intervalIntegrable a b) 0)))
      (‖x₀‖ + (K * ‖φ‖ + G) / lam)
      (by
        intro t
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.cosh_pos _).le,
          inv_mul_le_iff₀ (Real.cosh_pos _)]
        have h1 := p334_int_bound _ (K * ‖φ‖ + G) lam hlam (by positivity) (hbd φ) t
        have h2 := norm_add_le x₀ (∫ s in (0:ℝ)..t, v s (Real.cosh (lam * s) • φ s))
        have h3 := mul_le_mul_of_nonneg_right (Real.one_le_cosh (lam * t)) (norm_nonneg x₀)
        nlinarith)
  have hΦ : ∀ φ t, Φ φ t = (Real.cosh (lam * t))⁻¹ •
        (x₀ + ∫ s in (0:ℝ)..t, v s (Real.cosh (lam * s) • φ s)) := fun φ t => rfl
  have hlip : ∀ φ ψ, dist (Φ φ) (Φ ψ) ≤ K / lam * dist φ ψ := by
    intro φ ψ
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    rw [hΦ, hΦ, dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub ((hcont φ).intervalIntegrable 0 t)
        ((hcont ψ).intervalIntegrable 0 t),
      norm_smul, norm_inv, Real.norm_of_nonneg (Real.cosh_pos _).le]
    have hb : ∀ s, ‖v s (Real.cosh (lam * s) • φ s) - v s (Real.cosh (lam * s) • ψ s)‖
        ≤ (K * dist φ ψ) * Real.cosh (lam * s) := by
      intro s
      refine (hK s _ _).trans ?_
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.cosh_pos _).le, ← dist_eq_norm]
      have := BoundedContinuousFunction.dist_coe_le_dist (f := φ) (g := ψ) s
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hK0 (Real.cosh_pos (lam * s)).le)]
    have := p334_int_bound _ (K * dist φ ψ) lam hlam (by positivity) hb t
    rw [inv_mul_le_iff₀ (Real.cosh_pos _)]
    calc _ ≤ K * dist φ ψ / lam * Real.cosh (lam * t) := this
      _ = _ := by ring
  have hK1 : K / lam < 1 := (div_lt_one hlam).mpr (by rw [hlam_def]; linarith)
  obtain ⟨K', hK'⟩ : ∃ K' : NNReal, (K' : ℝ) = K / lam := ⟨⟨K / lam, by positivity⟩, rfl⟩
  have hK'1 : K' < 1 := by
    rw [← NNReal.coe_lt_coe, hK', NNReal.coe_one]
    exact hK1
  have hcw : ContractingWith K' Φ :=
    ⟨hK'1, LipschitzWith.of_dist_le_mul (fun φ ψ => by rw [hK']; exact hlip φ ψ)⟩
  obtain ⟨φ, hfix⟩ : ∃ φ, Φ φ = φ := ⟨_, hcw.fixedPoint_isFixedPt⟩
  have hφ : ∀ t, φ t = (Real.cosh (lam * t))⁻¹ •
        (x₀ + ∫ s in (0:ℝ)..t, v s (Real.cosh (lam * s) • φ s)) := by
    intro t
    rw [← hΦ, hfix]
  have hyeq : ∀ t, Real.cosh (lam * t) • φ t
      = x₀ + ∫ s in (0:ℝ)..t, v s (Real.cosh (lam * s) • φ s) := by
    intro t
    conv_lhs => rw [hφ t]
    rw [smul_smul, mul_inv_cancel₀ (Real.cosh_pos _).ne', one_smul]
  refine ⟨fun t => Real.cosh (lam * t) • φ t, ?_, fun t => ?_⟩
  · show Real.cosh (lam * 0) • φ 0 = x₀
    rw [hyeq 0, intervalIntegral.integral_same, add_zero]
  · have hd : HasDerivAt (fun t => x₀ + ∫ s in (0:ℝ)..t, v s (Real.cosh (lam * s) • φ s))
        (v t (Real.cosh (lam * t) • φ t)) t :=
      ((hcont φ).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x₀
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hyeq)

/-- The right-hand side of the first-order system for `u'' + B u' + C u = f` in the unknowns
`(u, u')`. -/
noncomputable def p334_field (B C f : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, f t - B t * p.2 - C t * p.1)

/-- `y = (u, u')` is a global solution of the first-order system. -/
def p334_Sol (B C f : ℝ → ℝ) (y : ℝ → ℝ × ℝ) : Prop :=
  ∀ t, HasDerivAt y (p334_field B C f t (y t)) t

theorem p334_fst {y : ℝ → ℝ × ℝ} {y' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt y y' t) :
    HasDerivAt (fun s => (y s).1) y'.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem p334_snd {y : ℝ → ℝ × ℝ} {y' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt y y' t) :
    HasDerivAt (fun s => (y s).2) y'.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

/-- A continuous periodic function is bounded. -/
theorem p334_bdd (g : ℝ → ℝ) (L : ℝ) (hL : 0 < L) (hg : Continuous g)
    (hp : Function.Periodic g L) : ∃ M, ∀ t, |g t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := L)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨M, fun t => ?_⟩
  obtain ⟨s, hs, hst⟩ := hp.exists_mem_Ico₀ hL t
  rw [hst]
  have := hM s (Set.Ico_subset_Icc_self hs)
  rwa [Real.norm_eq_abs] at this

/-- The field is Lipschitz in the state, uniformly in time. -/
theorem p334_field_lip (B C f : ℝ → ℝ) (Mb Mc : ℝ) (hB : ∀ t, |B t| ≤ Mb)
    (hC : ∀ t, |C t| ≤ Mc) (t : ℝ) (p q : ℝ × ℝ) :
    ‖p334_field B C f t p - p334_field B C f t q‖ ≤ (1 + Mb + Mc) * ‖p - q‖ := by
  have h1 : |p.1 - q.1| ≤ ‖p - q‖ := by
    have := norm_fst_le (p - q)
    rwa [Real.norm_eq_abs] at this
  have h2 : |p.2 - q.2| ≤ ‖p - q‖ := by
    have := norm_snd_le (p - q)
    rwa [Real.norm_eq_abs] at this
  have hMb : 0 ≤ Mb := (abs_nonneg _).trans (hB 0)
  have hMc : 0 ≤ Mc := (abs_nonneg _).trans (hC 0)
  have hn := norm_nonneg (p - q)
  rw [Prod.norm_def]
  apply max_le
  · show ‖p.2 - q.2‖ ≤ _
    rw [Real.norm_eq_abs]
    nlinarith
  · show ‖(f t - B t * p.2 - C t * p.1) - (f t - B t * q.2 - C t * q.1)‖ ≤ _
    rw [Real.norm_eq_abs]
    have e : (f t - B t * p.2 - C t * p.1) - (f t - B t * q.2 - C t * q.1)
        = -(B t * (p.2 - q.2)) + -(C t * (p.1 - q.1)) := by ring
    rw [e]
    calc |-(B t * (p.2 - q.2)) + -(C t * (p.1 - q.1))|
        ≤ |-(B t * (p.2 - q.2))| + |-(C t * (p.1 - q.1))| := abs_add_le _ _
      _ = |B t| * |p.2 - q.2| + |C t| * |p.1 - q.1| := by
          rw [abs_neg, abs_neg, abs_mul, abs_mul]
      _ ≤ Mb * ‖p - q‖ + Mc * ‖p - q‖ :=
          add_le_add (mul_le_mul (hB t) h2 (abs_nonneg _) hMb)
            (mul_le_mul (hC t) h1 (abs_nonneg _) hMc)
      _ ≤ (1 + Mb + Mc) * ‖p - q‖ := by nlinarith

/-- Global existence for the linear system with bounded continuous coefficients. -/
theorem p334_sol_exists (B C f : ℝ → ℝ) (Mb Mc Mf : ℝ) (hBc : Continuous B)
    (hCc : Continuous C) (hfc : Continuous f) (hB : ∀ t, |B t| ≤ Mb) (hC : ∀ t, |C t| ≤ Mc)
    (hf : ∀ t, |f t| ≤ Mf) (x₀ : ℝ × ℝ) :
    ∃ y : ℝ → ℝ × ℝ, y 0 = x₀ ∧ p334_Sol B C f y := by
  have hMb : 0 ≤ Mb := (abs_nonneg _).trans (hB 0)
  have hMc : 0 ≤ Mc := (abs_nonneg _).trans (hC 0)
  refine p334_global_exists (p334_field B C f) (1 + Mb + Mc) Mf (by positivity) ?_
    (p334_field_lip B C f Mb Mc hB hC) ?_ x₀
  · show Continuous (fun z : ℝ × (ℝ × ℝ) => (z.2.2, f z.1 - B z.1 * z.2.2 - C z.1 * z.2.1))
    exact (continuous_snd.snd).prodMk
      (((hfc.comp continuous_fst).sub ((hBc.comp continuous_fst).mul continuous_snd.snd)).sub
        ((hCc.comp continuous_fst).mul continuous_snd.fst))
  · intro t
    have e : p334_field B C f t 0 = (0, f t) := by
      simp only [p334_field, Prod.snd_zero, Prod.fst_zero, mul_zero, sub_zero]
    rw [e, Prod.norm_def]
    refine max_le ?_ ?_
    · rw [norm_zero]
      exact (abs_nonneg _).trans (hf t)
    · rw [Real.norm_eq_abs]
      exact hf t

/-- Superposition: sums of solutions. -/
theorem p334_sol_add (B C f g : ℝ → ℝ) (y₁ y₂ : ℝ → ℝ × ℝ) (h₁ : p334_Sol B C f y₁)
    (h₂ : p334_Sol B C g y₂) :
    p334_Sol B C (fun t => f t + g t) (fun t => y₁ t + y₂ t) := by
  intro t
  have h := (h₁ t).add (h₂ t)
  have e : p334_field B C f t (y₁ t) + p334_field B C g t (y₂ t)
      = p334_field B C (fun t => f t + g t) t (y₁ t + y₂ t) := by
    ext
    · simp only [p334_field, Prod.fst_add, Prod.snd_add]
    · simp only [p334_field, Prod.snd_add, Prod.fst_add]
      ring
  rw [e] at h
  exact h

/-- Superposition: multiples of homogeneous solutions. -/
theorem p334_sol_smul (B C : ℝ → ℝ) (c : ℝ) (y : ℝ → ℝ × ℝ)
    (h : p334_Sol B C (fun _ => 0) y) : p334_Sol B C (fun _ => 0) (fun t => c • y t) := by
  intro t
  have h1 := (h t).const_smul c
  have e : c • p334_field B C (fun _ => 0) t (y t)
      = p334_field B C (fun _ => 0) t (c • y t) := by
    ext
    · simp only [p334_field, Prod.smul_fst, Prod.smul_snd]
    · simp only [p334_field, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      ring
  rw [e] at h1
  exact h1

/-- The shift by a period of a solution is a solution. -/
theorem p334_sol_shift (B C f : ℝ → ℝ) (L : ℝ) (hB : Function.Periodic B L)
    (hC : Function.Periodic C L) (hf : Function.Periodic f L) (y : ℝ → ℝ × ℝ)
    (h : p334_Sol B C f y) : p334_Sol B C f (fun t => y (t + L)) := by
  intro t
  have h1 := HasDerivAt.comp_add_const t L (h (t + L))
  have e : p334_field B C f (t + L) (y (t + L)) = p334_field B C f t (y (t + L)) := by
    simp only [p334_field, hB t, hC t, hf t]
  rw [e] at h1
  exact h1
/-- Maximum principle: a periodic solution of the homogeneous equation with `C < 0` has no
positive value. -/
theorem p334_max (B C : ℝ → ℝ) (L : ℝ) (hL : 0 < L) (hC : ∀ t, C t < 0) (u w : ℝ → ℝ)
    (hu : ∀ t, HasDerivAt u (w t) t) (hw : ∀ t, HasDerivAt w (-(B t * w t) - C t * u t) t)
    (hp : Function.Periodic u L) : ∀ t, u t ≤ 0 := by
  have hcu : Continuous u := continuous_iff_continuousAt.mpr (fun t => (hu t).continuousAt)
  obtain ⟨t₀, -, ht₀⟩ := (isCompact_Icc (a := (0:ℝ)) (b := L)).exists_isMaxOn
    (Set.nonempty_Icc.mpr hL.le) hcu.continuousOn
  have hmax : ∀ t, u t ≤ u t₀ := by
    intro t
    obtain ⟨s, hs, hst⟩ := hp.exists_mem_Ico₀ hL t
    rw [hst]
    exact isMaxOn_iff.mp ht₀ s (Set.Ico_subset_Icc_self hs)
  by_contra hcon
  obtain ⟨t₁, ht₁⟩ := not_forall.mp hcon
  have hpos : 0 < u t₀ := (not_le.mp ht₁).trans_le (hmax t₁)
  have hlmax : IsLocalMax u t₀ := Filter.Eventually.of_forall hmax
  have hw0 : w t₀ = 0 := hlmax.hasDerivAt_eq_zero (hu t₀)
  have hdu : deriv u = w := funext (fun t => (hu t).deriv)
  have hdd : deriv (deriv u) t₀ = -(B t₀ * w t₀) - C t₀ * u t₀ := by
    rw [hdu]
    exact (hw t₀).deriv
  have hddpos : deriv (deriv u) t₀ > 0 := by
    rw [hdd, hw0]
    nlinarith [hC t₀]
  have hmin : IsLocalMin u t₀ :=
    isLocalMin_of_deriv_deriv_pos hddpos (by rw [hdu]; exact hw0) hcu.continuousAt
  have heq : u =ᶠ[nhds t₀] fun _ => u t₀ := by
    filter_upwards [hmin] with t ht
    exact le_antisymm (hmax t) ht
  have hd0 : deriv u =ᶠ[nhds t₀] fun _ => (0:ℝ) := by
    have h := heq.deriv
    rwa [deriv_const'] at h
  have hz : deriv (deriv u) t₀ = 0 := by
    rw [hd0.deriv_eq, deriv_const]
  linarith

/-- The periodic kernel of the homogeneous equation is zero when `C < 0`. -/
theorem p334_kernel (B C : ℝ → ℝ) (L : ℝ) (hL : 0 < L) (hC : ∀ t, C t < 0) (y : ℝ → ℝ × ℝ)
    (h : p334_Sol B C (fun _ => 0) y) (hp : ∀ t, y (t + L) = y t) : ∀ t, y t = 0 := by
  have hu : ∀ t, HasDerivAt (fun s => (y s).1) (y t).2 t := fun t => p334_fst (h t)
  have hw : ∀ t, HasDerivAt (fun s => (y s).2) (-(B t * (y t).2) - C t * (y t).1) t := by
    intro t
    have h1 := p334_snd (h t)
    have e : (p334_field B C (fun _ => 0) t (y t)).2 = -(B t * (y t).2) - C t * (y t).1 := by
      simp only [p334_field]
      ring
    rw [e] at h1
    exact h1
  have h1 := p334_max B C L hL hC (fun s => (y s).1) (fun s => (y s).2) hu hw
    (fun t => by show (y (t + L)).1 = (y t).1; rw [hp t])
  have h2 := p334_max B C L hL hC (fun s => -(y s).1) (fun s => -(y s).2)
    (fun t => (hu t).neg)
    (fun t => by
      have h3 := (hw t).neg
      have e : -(-(B t * (y t).2) - C t * (y t).1) = -(B t * -(y t).2) - C t * -(y t).1 := by
        ring
      rw [e] at h3
      exact h3)
    (fun t => by show -(y (t + L)).1 = -(y t).1; rw [hp t])
  have hz : ∀ t, (y t).1 = 0 := fun t => le_antisymm (h1 t) (neg_nonpos.mp (h2 t))
  intro t
  have hz2 : (y t).2 = 0 := by
    have hc : HasDerivAt (fun s => (y s).1) 0 t := by
      have e : (fun s => (y s).1) = fun _ => (0:ℝ) := funext hz
      rw [e]
      exact hasDerivAt_const t 0
    exact (hu t).unique hc
  exact Prod.ext (hz t) hz2

/-- Bootstrap: a solution with smooth coefficients is smooth. -/
theorem p334_smooth (B C f : ℝ → ℝ) (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C)
    (hf : ContDiff ℝ ∞ f) (u w : ℝ → ℝ) (hu : ∀ t, HasDerivAt u (w t) t)
    (hw : ∀ t, HasDerivAt w (f t - B t * w t - C t * u t) t) (n : ℕ) :
    ContDiff ℝ n u ∧ ContDiff ℝ n w := by
  have hdu : deriv u = w := funext (fun t => (hu t).deriv)
  have hdw : deriv w = fun t => f t - B t * w t - C t * u t := funext (fun t => (hw t).deriv)
  induction n with
  | zero =>
    exact ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt),
      contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (hw t).continuousAt)⟩
  | succ n ih =>
    obtain ⟨ihu, ihw⟩ := ih
    have hBn : ContDiff ℝ n B := contDiff_infty.mp hB n
    have hCn : ContDiff ℝ n C := contDiff_infty.mp hC n
    have hfn : ContDiff ℝ n f := contDiff_infty.mp hf n
    have hne : ((n : ℕ) : WithTop ℕ∞) ≠ (⊤ : WithTop ℕ∞) := WithTop.natCast_ne_top n
    simp only [Nat.cast_add, Nat.cast_one]
    constructor
    · rw [contDiff_succ_iff_deriv]
      refine ⟨fun t => (hu t).differentiableAt, fun h => absurd h hne, ?_⟩
      rw [hdu]
      exact ihw
    · rw [contDiff_succ_iff_deriv]
      refine ⟨fun t => (hw t).differentiableAt, fun h => absurd h hne, ?_⟩
      rw [hdw]
      exact (hfn.sub (hBn.mul ihw)).sub (hCn.mul ihu)


/-- Continuous and 1-periodic coefficient. -/
def p334_CP (B : ℝ → ℝ) : Prop := Continuous B ∧ Function.Periodic B 1

theorem p334_CP_const (m : ℝ) : p334_CP (fun _ => m) := ⟨continuous_const, fun _ => rfl⟩

theorem p334_CP_neg {B : ℝ → ℝ} (h : p334_CP B) : p334_CP (fun t => -B t) :=
  ⟨h.1.neg, fun t => by show -B (t + 1) = -B t; rw [h.2 t]⟩

theorem p334_CP_add_const {C : ℝ → ℝ} (h : p334_CP C) (m : ℝ) : p334_CP (fun t => C t + m) :=
  ⟨h.1.add continuous_const, fun t => by show C (t + 1) + m = C t + m; rw [h.2 t]⟩

theorem p334_CP_bdd {B : ℝ → ℝ} (h : p334_CP B) : ∃ M, ∀ t, |B t| ≤ M :=
  p334_bdd B 1 one_pos h.1 h.2

/-- Global existence for the homogeneous system. -/
theorem p334_ex (B C : ℝ → ℝ) (hB : p334_CP B) (hC : p334_CP C) (a : ℝ × ℝ) :
    ∃ y : ℝ → ℝ × ℝ, y 0 = a ∧ p334_Sol B C (fun _ => 0) y := by
  obtain ⟨Mb, hMb⟩ := p334_CP_bdd hB
  obtain ⟨Mc, hMc⟩ := p334_CP_bdd hC
  exact p334_sol_exists B C (fun _ => 0) Mb Mc 0 hB.1 hC.1 continuous_const hMb hMc
    (fun _ => (abs_zero (α := ℝ)).le) a

/-- Uniqueness of global solutions that agree at one time. -/
theorem p334_uniq (B C : ℝ → ℝ) (hB : p334_CP B) (hC : p334_CP C) (y₁ y₂ : ℝ → ℝ × ℝ)
    (h₁ : p334_Sol B C (fun _ => 0) y₁) (h₂ : p334_Sol B C (fun _ => 0) y₂) (t₀ : ℝ)
    (h0 : y₁ t₀ = y₂ t₀) : y₁ = y₂ := by
  obtain ⟨Mb, hMb⟩ := p334_CP_bdd hB
  obtain ⟨Mc, hMc⟩ := p334_CP_bdd hC
  have hMb0 : 0 ≤ Mb := (abs_nonneg _).trans (hMb 0)
  have hMc0 : 0 ≤ Mc := (abs_nonneg _).trans (hMc 0)
  obtain ⟨K, hK⟩ : ∃ K : NNReal, (K : ℝ) = 1 + Mb + Mc := ⟨⟨1 + Mb + Mc, by positivity⟩, rfl⟩
  have hv : ∀ t, LipschitzOnWith K (p334_field B C (fun _ => 0) t) Set.univ := fun t =>
    lipschitzOnWith_univ.mpr (LipschitzWith.of_dist_le_mul (fun p q => by
      rw [dist_eq_norm, dist_eq_norm, hK]
      exact p334_field_lip B C (fun _ => 0) Mb Mc hMb hMc t p q))
  exact ODE_solution_unique_univ (v := p334_field B C (fun _ => 0)) (s := fun _ => Set.univ)
    (t₀ := t₀) hv (fun t => ⟨h₁ t, Set.mem_univ _⟩) (fun t => ⟨h₂ t, Set.mem_univ _⟩) h0

/-- A constant `(k, 0)` is a solution when `C * k = 0`. -/
theorem p334_const_sol (B C : ℝ → ℝ) (k : ℝ) (hk : ∀ t, C t * k = 0) :
    p334_Sol B C (fun _ => 0) (fun _ => (k, 0)) := by
  intro t
  have e : p334_field B C (fun _ => 0) t (k, 0) = 0 := by
    ext
    · simp only [p334_field, Prod.fst_zero]
    · simp only [p334_field, Prod.snd_zero, mul_zero, sub_zero, hk t]
  rw [e]
  exact hasDerivAt_const t _

/-- A solution that vanishes at one time vanishes identically. -/
theorem p334_eq_zero (B C : ℝ → ℝ) (hB : p334_CP B) (hC : p334_CP C) (y : ℝ → ℝ × ℝ)
    (h : p334_Sol B C (fun _ => 0) y) (t₀ : ℝ) (h0 : y t₀ = 0) : ∀ t, y t = 0 := by
  have hz : p334_Sol B C (fun _ => 0) (fun _ => ((0:ℝ), (0:ℝ))) :=
    p334_const_sol B C 0 (fun t => mul_zero _)
  have h1 := p334_uniq B C hB hC y _ h hz t₀ (by rw [h0]; rfl)
  intro t
  have h2 : y t = ((0:ℝ), (0:ℝ)) := congrFun h1 t
  rw [h2]
  rfl

/-- Floquet property from the value after one period. -/
theorem p334_floq (B C : ℝ → ℝ) (hB : p334_CP B) (hC : p334_CP C) (y : ℝ → ℝ × ℝ)
    (h : p334_Sol B C (fun _ => 0) y) (ρ : ℝ) (h1 : y 1 = ρ • y 0) :
    ∀ t, y (t + 1) = ρ • y t := by
  have h2 := p334_uniq B C hB hC (fun t => y (t + 1)) (fun t => ρ • y t)
    (p334_sol_shift B C (fun _ => 0) 1 hB.2 hC.2 (fun _ => rfl) y h)
    (p334_sol_smul B C ρ y h) 0 (by show y (0 + 1) = ρ • y 0; rw [zero_add]; exact h1)
  intro t
  exact congrFun h2 t

theorem p334_floq_int (y : ℝ → ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ) (h : ∀ t, y (t + 1) = ρ • y t)
    (n : ℤ) : ∀ s, ∃ k : ℝ, 0 < k ∧ y (s + (n : ℝ)) = k • y s := by
  refine Int.induction_on n ?_ ?_ ?_
  · intro s
    exact ⟨1, one_pos, by rw [Int.cast_zero, add_zero, one_smul]⟩
  · intro i ih s
    obtain ⟨k, hk, e⟩ := ih s
    refine ⟨ρ * k, mul_pos hρ hk, ?_⟩
    have e2 : s + ((((i : ℕ) : ℤ) + 1 : ℤ) : ℝ) = (s + (((i : ℕ) : ℤ) : ℝ)) + 1 := by
      push_cast; ring
    rw [e2, h, e, smul_smul]
  · intro i ih s
    obtain ⟨k, hk, e⟩ := ih s
    refine ⟨ρ⁻¹ * k, mul_pos (inv_pos.mpr hρ) hk, ?_⟩
    have e2 : s + (((-((i : ℕ) : ℤ) - 1 : ℤ)) : ℝ) + 1 = s + ((-((i : ℕ) : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    have e3 := h (s + (((-((i : ℕ) : ℤ) - 1 : ℤ)) : ℝ))
    rw [e2, e] at e3
    rw [← smul_smul, e3, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]

/-- Under the Floquet property every value is a positive multiple of a value on `[0, 1]`. -/
theorem p334_floq_reduce (y : ℝ → ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ) (h : ∀ t, y (t + 1) = ρ • y t)
    (t : ℝ) : ∃ s ∈ Set.Icc (0:ℝ) 1, ∃ k : ℝ, 0 < k ∧ y t = k • y s := by
  obtain ⟨k, hk, e⟩ := p334_floq_int y ρ hρ h ⌊t⌋ (Int.fract t)
  refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, k, hk, ?_⟩
  rw [← e, Int.fract_add_floor]

/-- A nonzero solution with nonnegative first component has positive first component. -/
theorem p334_pos_of_nonneg (B C : ℝ → ℝ) (hB : p334_CP B) (hC : p334_CP C) (y : ℝ → ℝ × ℝ)
    (h : p334_Sol B C (fun _ => 0) y) (hn : ∀ t, 0 ≤ (y t).1) (h0 : y 0 ≠ 0) :
    ∀ t, 0 < (y t).1 := by
  intro t₀
  rcases (hn t₀).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hu : HasDerivAt (fun s => (y s).1) (y t₀).2 t₀ := p334_fst (h t₀)
    have hmin : IsLocalMin (fun s => (y s).1) t₀ :=
      Filter.Eventually.of_forall (fun s => by
        show (y t₀).1 ≤ (y s).1
        rw [← heq]
        exact hn s)
    have h2 : (y t₀).2 = 0 := hmin.hasDerivAt_eq_zero hu
    exact h0 (p334_eq_zero B C hB hC y h t₀ (Prod.ext heq.symm h2) 0)

/-- Continuity in the parameter: adding a constant `μ` to `C` moves a solution with fixed
initial value by at most `K |μ|` on `[0, 1]`. -/
theorem p334_cont (B C : ℝ → ℝ) (hB : p334_CP B) (hC : p334_CP C) (y₂ : ℝ → ℝ × ℝ)
    (h₂ : p334_Sol B C (fun _ => 0) y₂) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ μ : ℝ, |μ| ≤ R → ∀ y₁ : ℝ → ℝ × ℝ,
      p334_Sol B (fun t => C t + μ) (fun _ => 0) y₁ → y₁ 0 = y₂ 0 →
      ∀ t ∈ Set.Icc (0:ℝ) 1, ‖y₁ t - y₂ t‖ ≤ K * |μ| := by
  obtain ⟨Mb, hMb⟩ := p334_CP_bdd hB
  obtain ⟨Mc, hMc⟩ := p334_CP_bdd hC
  have hMb0 : 0 ≤ Mb := (abs_nonneg _).trans (hMb 0)
  have hMc0 : 0 ≤ Mc := (abs_nonneg _).trans (hMc 0)
  have hc2 : Continuous y₂ := continuous_iff_continuousAt.mpr (fun t => (h₂ t).continuousAt)
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc2.continuousOn
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 ⟨le_refl _, zero_le_one⟩)
  obtain ⟨K, hK⟩ : ∃ K : NNReal, (K : ℝ) = 1 + Mb + (Mc + R) :=
    ⟨⟨1 + Mb + (Mc + R), by positivity⟩, rfl⟩
  have hK1 : (1:ℝ) ≤ K := by rw [hK]; linarith
  have hK0 : (0:ℝ) < K := by linarith
  refine ⟨N * Real.exp K, by positivity, ?_⟩
  intro μ hμ y₁ h₁ h0 t ht
  have hc1 : Continuous y₁ := continuous_iff_continuousAt.mpr (fun t => (h₁ t).continuousAt)
  have hCμ : ∀ s, |C s + μ| ≤ Mc + R := fun s =>
    (abs_add_le _ _).trans (add_le_add (hMc s) hμ)
  have hv : ∀ s, LipschitzWith K (p334_field B (fun t => C t + μ) (fun _ => 0) s) := fun s =>
    LipschitzWith.of_dist_le_mul (fun p q => by
      rw [dist_eq_norm, dist_eq_norm, hK]
      exact p334_field_lip B (fun t => C t + μ) (fun _ => 0) Mb (Mc + R) hMb hCμ s p q)
  have hgb : ∀ s ∈ Set.Ico (0:ℝ) 1, dist (p334_field B C (fun _ => 0) s (y₂ s))
      (p334_field B (fun t => C t + μ) (fun _ => 0) s (y₂ s)) ≤ |μ| * N := by
    intro s hs
    have e : p334_field B C (fun _ => 0) s (y₂ s)
        - p334_field B (fun t => C t + μ) (fun _ => 0) s (y₂ s) = (0, μ * (y₂ s).1) := by
      ext
      · simp only [p334_field, Prod.fst_sub, sub_self]
      · simp only [p334_field, Prod.snd_sub]
        ring
    rw [dist_eq_norm, e, Prod.norm_def]
    have h3 : |(y₂ s).1| ≤ N := by
      have h4 := (norm_fst_le (y₂ s)).trans (hN s (Set.Ico_subset_Icc_self hs))
      rwa [Real.norm_eq_abs] at h4
    refine max_le ?_ ?_
    · rw [norm_zero]
      positivity
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left h3 (abs_nonneg μ)
  have key := dist_le_of_approx_trajectories_ODE
    (v := p334_field B (fun t => C t + μ) (fun _ => 0)) (K := K) (f := y₁) (g := y₂)
    (f' := fun s => p334_field B (fun t => C t + μ) (fun _ => 0) s (y₁ s))
    (g' := fun s => p334_field B C (fun _ => 0) s (y₂ s)) (a := 0) (b := 1) (εf := 0)
    (εg := |μ| * N) (δ := 0) hv hc1.continuousOn (fun s _ => (h₁ s).hasDerivWithinAt)
    (fun s _ => by rw [dist_self]) hc2.continuousOn (fun s _ => (h₂ s).hasDerivWithinAt)
    hgb (by rw [h0, dist_self]) t ht
  simp only [gronwallBound_of_K_ne_0 hK0.ne'] at key
  rw [dist_eq_norm] at key
  refine key.trans ?_
  have hε : 0 ≤ |μ| * N := by positivity
  have h5 : (0 + |μ| * N) / (K:ℝ) ≤ |μ| * N := by
    rw [zero_add]
    exact div_le_self hε hK1
  have he1 : Real.exp ((K:ℝ) * (t - 0)) ≤ Real.exp K :=
    Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
  have he0 : 0 < Real.exp (K:ℝ) := Real.exp_pos _
  have h7 : (0 + |μ| * N) / (K:ℝ) * (Real.exp ((K:ℝ) * (t - 0)) - 1) ≤ (|μ| * N) * Real.exp K :=
    mul_le_mul h5 (by linarith)
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hK0.le (by linarith [ht.1])))) hε
  linarith

/-- A primitive of a continuous function. -/
theorem p334_prim (X : ℝ → ℝ) (hX : Continuous X) : ∃ P : ℝ → ℝ, ∀ t, HasDerivAt P (X t) t :=
  ⟨fun t => ∫ s in (0:ℝ)..t, X s, fun t => (hX.integral_hasStrictDerivAt 0 t).hasDerivAt⟩

/-- Linear combinations of homogeneous solutions. -/
theorem p334_comb (B C : ℝ → ℝ) (u1 u2 : ℝ → ℝ × ℝ) (h1 : p334_Sol B C (fun _ => 0) u1)
    (h2 : p334_Sol B C (fun _ => 0) u2) (α β : ℝ) :
    p334_Sol B C (fun _ => 0) (fun t => α • u1 t + β • u2 t) := by
  have h := p334_sol_add B C (fun _ => 0) (fun _ => 0) _ _ (p334_sol_smul B C α u1 h1)
    (p334_sol_smul B C β u2 h2)
  have e : (fun t : ℝ => (fun _ : ℝ => (0:ℝ)) t + (fun _ : ℝ => (0:ℝ)) t) = fun _ => (0:ℝ) := by
    funext t
    exact add_zero (0:ℝ)
  rw [e] at h
  exact h

/-- The modified (absolute value) field used for the cone argument. -/
noncomputable def p334_mfield (X C : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (|p.2|, X t * p.2 - C t * |p.1|)

theorem p334_mfield_lip (X C : ℝ → ℝ) (Mx Mc : ℝ) (hMx : ∀ t, |X t| ≤ Mx)
    (hMc : ∀ t, |C t| ≤ Mc) (s : ℝ) (p q : ℝ × ℝ) :
    ‖p334_mfield X C s p - p334_mfield X C s q‖ ≤ (1 + Mx + Mc) * ‖p - q‖ := by
  have hMx0 : 0 ≤ Mx := (abs_nonneg _).trans (hMx 0)
  have hMc0 : 0 ≤ Mc := (abs_nonneg _).trans (hMc 0)
  have a1 : |p.1 - q.1| ≤ ‖p - q‖ := by
    have h := norm_fst_le (p - q)
    rwa [Real.norm_eq_abs] at h
  have a2 : |p.2 - q.2| ≤ ‖p - q‖ := by
    have h := norm_snd_le (p - q)
    rwa [Real.norm_eq_abs] at h
  have hn := norm_nonneg (p - q)
  have b1 : |(|p.1| - |q.1|)| ≤ ‖p - q‖ := (abs_abs_sub_abs_le_abs_sub _ _).trans a1
  have b2 : |(|p.2| - |q.2|)| ≤ ‖p - q‖ := (abs_abs_sub_abs_le_abs_sub _ _).trans a2
  rw [Prod.norm_def]
  apply max_le
  · show ‖|p.2| - |q.2|‖ ≤ _
    rw [Real.norm_eq_abs]
    nlinarith
  · show ‖(X s * p.2 - C s * |p.1|) - (X s * q.2 - C s * |q.1|)‖ ≤ _
    rw [Real.norm_eq_abs]
    have e : (X s * p.2 - C s * |p.1|) - (X s * q.2 - C s * |q.1|)
        = X s * (p.2 - q.2) + -(C s * (|p.1| - |q.1|)) := by ring
    rw [e]
    calc |X s * (p.2 - q.2) + -(C s * (|p.1| - |q.1|))|
        ≤ |X s * (p.2 - q.2)| + |-(C s * (|p.1| - |q.1|))| := abs_add_le _ _
      _ = |X s| * |p.2 - q.2| + |C s| * |(|p.1| - |q.1|)| := by
          rw [abs_neg, abs_mul, abs_mul]
      _ ≤ Mx * ‖p - q‖ + Mc * ‖p - q‖ :=
          add_le_add (mul_le_mul (hMx s) a2 (abs_nonneg _) hMx0)
            (mul_le_mul (hMc s) b1 (abs_nonneg _) hMc0)
      _ ≤ (1 + Mx + Mc) * ‖p - q‖ := by nlinarith

/-- Cone: for `C ≤ 0` a solution of `u'' = X u' - C u` that starts with `u, u' ≥ 0` keeps
`u ≥ u(0)` and `u' ≥ 0` for positive times (and `u' > 0` if `u'(0) > 0`). -/
theorem p334_cone (X C : ℝ → ℝ) (hX : p334_CP X) (hC : p334_CP C) (hC0 : ∀ t, C t ≤ 0)
    (y : ℝ → ℝ × ℝ) (hy : p334_Sol (fun t => -X t) C (fun _ => 0) y)
    (h1 : 0 ≤ (y 0).1) (h2 : 0 ≤ (y 0).2) (t : ℝ) (ht : 0 ≤ t) :
    (y 0).1 ≤ (y t).1 ∧ 0 ≤ (y t).2 ∧ (0 < (y 0).2 → 0 < (y t).2) := by
  obtain ⟨Mx, hMx⟩ := p334_CP_bdd hX
  obtain ⟨Mc, hMc⟩ := p334_CP_bdd hC
  have hMx0 : 0 ≤ Mx := (abs_nonneg _).trans (hMx 0)
  have hMc0 : 0 ≤ Mc := (abs_nonneg _).trans (hMc 0)
  obtain ⟨P, hP⟩ := p334_prim X hX.1
  have hvc : Continuous (Function.uncurry (p334_mfield X C)) := by
    show Continuous (fun z : ℝ × (ℝ × ℝ) => (|z.2.2|, X z.1 * z.2.2 - C z.1 * |z.2.1|))
    exact (continuous_snd.snd.abs).prodMk
      (((hX.1.comp continuous_fst).mul continuous_snd.snd).sub
        ((hC.1.comp continuous_fst).mul continuous_snd.fst.abs))
  have hv0 : ∀ s, ‖p334_mfield X C s 0‖ ≤ 0 := by
    intro s
    have e : p334_mfield X C s 0 = 0 := by
      ext
      · simp only [p334_mfield, Prod.snd_zero, abs_zero, Prod.fst_zero]
      · simp only [p334_mfield, Prod.snd_zero, Prod.fst_zero, abs_zero, mul_zero, sub_zero]
    rw [e, norm_zero]
  obtain ⟨z, hz0, hz⟩ := p334_global_exists (p334_mfield X C) (1 + Mx + Mc) 0 (by positivity)
    hvc (p334_mfield_lip X C Mx Mc hMx hMc) hv0 (y 0)
  have hU : ∀ s, HasDerivAt (fun r => (z r).1) |(z s).2| s := fun s => p334_fst (hz s)
  have hW : ∀ s, HasDerivAt (fun r => (z r).2) (X s * (z s).2 - C s * |(z s).1|) s :=
    fun s => p334_snd (hz s)
  have hq : ∀ s, HasDerivAt (fun r => Real.exp (-P r) * (z r).2)
      (Real.exp (-P s) * (-(C s) * |(z s).1|)) s := by
    intro s
    have hG : HasDerivAt (fun r => Real.exp (-P r)) (Real.exp (-P s) * (-X s)) s :=
      (hP s).fun_neg.exp
    have h3 := hG.fun_mul (hW s)
    have e : Real.exp (-P s) * (-X s) * (z s).2
        + Real.exp (-P s) * (X s * (z s).2 - C s * |(z s).1|)
        = Real.exp (-P s) * (-(C s) * |(z s).1|) := by ring
    rw [e] at h3
    exact h3
  have hqm : Monotone (fun r => Real.exp (-P r) * (z r).2) :=
    monotone_of_deriv_nonneg (fun s => (hq s).differentiableAt) (fun s => by
      rw [(hq s).deriv]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (neg_nonneg.mpr (hC0 s)) (abs_nonneg _)))
  have hUm : Monotone (fun r => (z r).1) :=
    monotone_of_deriv_nonneg (fun s => (hU s).differentiableAt) (fun s => by
      rw [(hU s).deriv]
      exact abs_nonneg _)
  have hWn : ∀ s, 0 ≤ s → 0 ≤ (z s).2 := by
    intro s hs
    have h3 : Real.exp (-P 0) * (z 0).2 ≤ Real.exp (-P s) * (z s).2 := hqm hs
    rw [hz0] at h3
    have h4 : 0 ≤ Real.exp (-P 0) * (y 0).2 := mul_nonneg (Real.exp_pos _).le h2
    by_contra hneg
    have h5 := mul_neg_of_pos_of_neg (Real.exp_pos (-P s)) (not_le.mp hneg)
    linarith
  have hWp : ∀ s, 0 ≤ s → 0 < (y 0).2 → 0 < (z s).2 := by
    intro s hs hpos
    have h3 : Real.exp (-P 0) * (z 0).2 ≤ Real.exp (-P s) * (z s).2 := hqm hs
    rw [hz0] at h3
    have h4 : 0 < Real.exp (-P 0) * (y 0).2 := mul_pos (Real.exp_pos _) hpos
    exact (mul_pos_iff_of_pos_left (Real.exp_pos (-P s))).mp (h4.trans_le h3)
  have hUn : ∀ s, 0 ≤ s → (y 0).1 ≤ (z s).1 := by
    intro s hs
    have h3 : (z 0).1 ≤ (z s).1 := hUm hs
    rwa [hz0] at h3
  have hzl : ∀ s ∈ Set.Ico (0:ℝ) t, HasDerivWithinAt z
      (p334_field (fun t => -X t) C (fun _ => 0) s (z s)) (Set.Ici s) s := by
    intro s hs
    have e : p334_mfield X C s (z s) = p334_field (fun t => -X t) C (fun _ => 0) s (z s) := by
      ext
      · simp only [p334_mfield, p334_field]
        exact abs_of_nonneg (hWn s hs.1)
      · simp only [p334_mfield, p334_field]
        rw [abs_of_nonneg (h1.trans (hUn s hs.1))]
        ring
    rw [← e]
    exact (hz s).hasDerivWithinAt
  obtain ⟨K, hK⟩ : ∃ K : NNReal, (K : ℝ) = 1 + Mx + Mc := ⟨⟨1 + Mx + Mc, by positivity⟩, rfl⟩
  have hlip : ∀ s, LipschitzWith K (p334_field (fun t => -X t) C (fun _ => 0) s) := fun s =>
    LipschitzWith.of_dist_le_mul (fun p q => by
      rw [dist_eq_norm, dist_eq_norm, hK]
      exact p334_field_lip (fun t => -X t) C (fun _ => 0) Mx Mc
        (fun r => by rw [abs_neg]; exact hMx r) hMc s p q)
  have hcy : Continuous y := continuous_iff_continuousAt.mpr (fun s => (hy s).continuousAt)
  have hcz : Continuous z := continuous_iff_continuousAt.mpr (fun s => (hz s).continuousAt)
  have heq := ODE_solution_unique (v := p334_field (fun t => -X t) C (fun _ => 0)) (K := K)
    (f := y) (g := z) (a := 0) (b := t) hlip hcy.continuousOn
    (fun s _ => (hy s).hasDerivWithinAt) hcz.continuousOn hzl hz0.symm
  have hyt : y t = z t := heq ⟨ht, le_refl t⟩
  rw [hyt]
  exact ⟨hUn t ht, hWn t ht, hWp t ht⟩

/-- `lam` admits a positive Floquet solution of `u'' = X u' + (c - lam) u` with a multiplier
`ρ ≥ 1`. -/
def p334_A (X c : ℝ → ℝ) (lam : ℝ) : Prop :=
  ∃ ρ : ℝ, 1 ≤ ρ ∧ ∃ y : ℝ → ℝ × ℝ,
    p334_Sol (fun t => -X t) (fun t => -c t + lam) (fun _ => 0) y ∧
    (∀ t, y (t + 1) = ρ • y t) ∧ ∀ t, 0 < (y t).1

/-- Perron: at `lam = 0` the cone gives a positive Floquet solution with multiplier `≥ 1`. -/
theorem p334_zero_mem (X c : ℝ → ℝ) (hX : p334_CP X) (hc : p334_CP c) (hc0 : ∀ t, 0 ≤ c t) :
    p334_A X c 0 := by
  have hB : p334_CP (fun t => -X t) := p334_CP_neg hX
  have hC : p334_CP (fun t => -c t + 0) := p334_CP_add_const (p334_CP_neg hc) 0
  have hC0 : ∀ t, -c t + 0 ≤ 0 := fun t => by linarith [hc0 t]
  obtain ⟨u1, hu10, hu1⟩ := p334_ex _ _ hB hC (1, 0)
  obtain ⟨u2, hu20, hu2⟩ := p334_ex _ _ hB hC (0, 1)
  have e11 : (u1 0).1 = 1 := by rw [hu10]
  have e12 : (u1 0).2 = 0 := by rw [hu10]
  have e21 : (u2 0).1 = 0 := by rw [hu20]
  have e22 : (u2 0).2 = 1 := by rw [hu20]
  have k1 := p334_cone X _ hX hC hC0 u1 hu1 (by rw [e11]; exact zero_le_one)
    (le_of_eq e12.symm) 1 zero_le_one
  have k2 := p334_cone X _ hX hC hC0 u2 hu2 (le_of_eq e21.symm)
    (by rw [e22]; exact zero_le_one) 1 zero_le_one
  obtain ⟨a, c', hu11⟩ : ∃ a c', u1 1 = (a, c') := ⟨(u1 1).1, (u1 1).2, rfl⟩
  obtain ⟨b, d, hu21⟩ : ∃ b d, u2 1 = (b, d) := ⟨(u2 1).1, (u2 1).2, rfl⟩
  have ha : 1 ≤ a := by
    have h := k1.1
    rwa [e11, hu11] at h
  have hc' : 0 ≤ c' := by
    have h := k1.2.1
    rwa [hu11] at h
  have hd : 0 ≤ d := by
    have h := k2.2.1
    rwa [hu21] at h
  have hb : 0 < b := by
    obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun s => (u2 s).1) (fun s => (u2 s).2)
      zero_lt_one
      (continuous_iff_continuousAt.mpr (fun s => (p334_fst (hu2 s)).continuousAt)).continuousOn
      (fun s _ => p334_fst (hu2 s))
    have k3 := (p334_cone X _ hX hC hC0 u2 hu2 (le_of_eq e21.symm)
      (by rw [e22]; exact zero_le_one) ξ hξ.1.le).2.2 (by rw [e22]; exact zero_lt_one)
    have hξe' : (u2 ξ).2 = ((u2 1).1 - (u2 0).1) / (1 - 0) := hξe
    rw [hξe', e21, hu21, sub_zero, sub_zero, div_one] at k3
    exact k3
  obtain ⟨R, hR0, hR2⟩ : ∃ R : ℝ, 0 ≤ R ∧ R ^ 2 = (a - d) ^ 2 + 4 * b * c' :=
    ⟨Real.sqrt ((a - d) ^ 2 + 4 * b * c'), Real.sqrt_nonneg _,
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hb.le) hc'))⟩
  have hbc := mul_nonneg hb.le hc'
  have hRge : a - d ≤ R := by
    by_contra hneg
    have h3 : R < a - d := not_le.mp hneg
    nlinarith [mul_pos (sub_pos.mpr h3) (by linarith : 0 < a - d + R)]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (d - a + R) / (2 * b) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact div_nonneg (by linarith) (by linarith)
  have hs2 : 2 * b * s = d - a + R := by
    rw [hs]
    field_simp
  have hF : b * s ^ 2 + (a - d) * s - c' = 0 := by
    have h4 : 4 * b * (b * s ^ 2 + (a - d) * s - c') = 0 := by
      have e : 4 * b * (b * s ^ 2 + (a - d) * s - c')
          = (2 * b * s) ^ 2 + 2 * (a - d) * (2 * b * s) - 4 * b * c' := by ring
      rw [e, hs2]
      linear_combination hR2
    exact (mul_eq_zero.mp h4).resolve_left (mul_pos (by norm_num) hb).ne'
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ → ℝ × ℝ, Y = fun t => (1:ℝ) • u1 t + s • u2 t := ⟨_, rfl⟩
  have hYt : ∀ t, Y t = (1:ℝ) • u1 t + s • u2 t := fun t => by rw [hYdef]
  have hysol : p334_Sol (fun t => -X t) (fun t => -c t + 0) (fun _ => 0) Y := by
    rw [hYdef]
    exact p334_comb _ _ u1 u2 hu1 hu2 1 s
  have hy0 : Y 0 = (1, s) := by
    rw [hYt, hu10, hu20]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, mul_zero, add_zero]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, zero_add]
  have hy1 : Y 1 = (a + s * b) • Y 0 := by
    rw [hy0, hYt, hu11, hu21]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, one_mul]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, one_mul]
      linear_combination -hF
  have hr : 1 ≤ a + s * b := by nlinarith [mul_nonneg hs0 hb.le]
  have hfl := p334_floq _ _ hB hC Y hysol (a + s * b) hy1
  refine ⟨a + s * b, hr, Y, hysol, hfl, ?_⟩
  intro t
  obtain ⟨t', ht', k, hk, e⟩ := p334_floq_reduce Y (a + s * b) (by linarith) hfl t
  have k4 := (p334_cone X _ hX hC hC0 Y hysol (by rw [hy0]; exact zero_le_one)
    (by rw [hy0]; exact hs0) t' ht'.1).1
  rw [hy0] at k4
  have k5 : (1:ℝ) ≤ (Y t').1 := k4
  rw [e]
  show 0 < k * (Y t').1
  exact mul_pos hk (by linarith)

/-- Riccati bound: the set of `lam` with a positive Floquet solution is bounded above. -/
theorem p334_A_bound (X c : ℝ → ℝ) (Mx Mc : ℝ) (hMx : ∀ t, |X t| ≤ Mx) (hMc : ∀ t, |c t| ≤ Mc)
    (lam : ℝ) (h : p334_A X c lam) : lam ≤ Mx ^ 2 / 4 + Mc := by
  obtain ⟨ρ, hρ, y, hy, hfl, hpos⟩ := h
  have hu : ∀ t, HasDerivAt (fun s => (y s).1) (y t).2 t := fun t => p334_fst (hy t)
  have hw : ∀ t, HasDerivAt (fun s => (y s).2) (X t * (y t).2 + (c t - lam) * (y t).1) t := by
    intro t
    have h1 := p334_snd (hy t)
    have e : (p334_field (fun t => -X t) (fun t => -c t + lam) (fun _ => 0) t (y t)).2
        = X t * (y t).2 + (c t - lam) * (y t).1 := by
      simp only [p334_field]
      ring
    rw [e] at h1
    exact h1
  have hz : ∀ t, HasDerivAt (fun s => (y s).2 / (y s).1)
      (((X t * (y t).2 + (c t - lam) * (y t).1) * (y t).1 - (y t).2 * (y t).2) / (y t).1 ^ 2) t :=
    fun t => (hw t).fun_div (hu t) (hpos t).ne'
  have h01 : (y 0).2 / (y 0).1 = (y 1).2 / (y 1).1 := by
    have h1 := hfl 0
    rw [zero_add] at h1
    rw [h1]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact (mul_div_mul_left _ _ (lt_of_lt_of_le one_pos hρ).ne').symm
  obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_zero (f := fun s => (y s).2 / (y s).1) zero_lt_one
    (continuous_iff_continuousAt.mpr (fun t => (hz t).continuousAt)).continuousOn h01
    (fun t _ => hz t)
  have hp := hpos ξ
  have h2 : (X ξ * (y ξ).2 + (c ξ - lam) * (y ξ).1) * (y ξ).1 - (y ξ).2 * (y ξ).2 = 0 := by
    rcases div_eq_zero_iff.mp hξ with h | h
    · exact h
    · exact absurd h (pow_ne_zero 2 hp.ne')
  have h4 : c ξ ≤ Mc := (le_abs_self _).trans (hMc ξ)
  have h5 : X ξ ^ 2 ≤ Mx ^ 2 := sq_le_sq' (abs_le.mp (hMx ξ)).1 (abs_le.mp (hMx ξ)).2
  have h6 : (lam - c ξ - X ξ ^ 2 / 4) * (y ξ).1 ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg ((y ξ).2 - X ξ * (y ξ).1 / 2)]
  have h7 : lam - c ξ - X ξ ^ 2 / 4 ≤ 0 := by
    by_contra hcon
    have h8 := mul_pos (not_le.mp hcon) (pow_pos hp 2)
    linarith
  linarith

/-- Ground-state transform: with `φ > 0` a solution at `lam` and `v` a solution of
`v'' = (X - 2 φ'/φ) v' - μ v`, the product `φ v` solves the equation at `lam + μ`. -/
theorem p334_transform (X c : ℝ → ℝ) (lam μ : ℝ) (φ v : ℝ → ℝ × ℝ)
    (hφ : p334_Sol (fun t => -X t) (fun t => -c t + lam) (fun _ => 0) φ)
    (hpos : ∀ t, 0 < (φ t).1)
    (hv : p334_Sol (fun t => -(X t - 2 * (φ t).2 / (φ t).1)) (fun _ => μ) (fun _ => 0) v) :
    p334_Sol (fun t => -X t) (fun t => -c t + (lam + μ)) (fun _ => 0)
      (fun t => ((φ t).1 * (v t).1, (φ t).2 * (v t).1 + (φ t).1 * (v t).2)) := by
  intro t
  have hp1 : HasDerivAt (fun s => (φ s).1) (φ t).2 t := p334_fst (hφ t)
  have hp2 : HasDerivAt (fun s => (φ s).2) (X t * (φ t).2 + (c t - lam) * (φ t).1) t := by
    have h1 := p334_snd (hφ t)
    have e : (p334_field (fun t => -X t) (fun t => -c t + lam) (fun _ => 0) t (φ t)).2
        = X t * (φ t).2 + (c t - lam) * (φ t).1 := by
      simp only [p334_field]
      ring
    rw [e] at h1
    exact h1
  have hv1 : HasDerivAt (fun s => (v s).1) (v t).2 t := p334_fst (hv t)
  have hv2 : HasDerivAt (fun s => (v s).2)
      ((X t - 2 * (φ t).2 / (φ t).1) * (v t).2 - μ * (v t).1) t := by
    have h1 := p334_snd (hv t)
    have e : (p334_field (fun t => -(X t - 2 * (φ t).2 / (φ t).1)) (fun _ => μ) (fun _ => 0) t
        (v t)).2 = (X t - 2 * (φ t).2 / (φ t).1) * (v t).2 - μ * (v t).1 := by
      simp only [p334_field]
      ring
    rw [e] at h1
    exact h1
  have h1 : HasDerivAt (fun s => (φ s).1 * (v s).1) ((φ t).2 * (v t).1 + (φ t).1 * (v t).2) t :=
    hp1.fun_mul hv1
  have h2 : HasDerivAt (fun s => (φ s).2 * (v s).1 + (φ s).1 * (v s).2)
      ((X t * (φ t).2 + (c t - lam) * (φ t).1) * (v t).1 + (φ t).2 * (v t).2
        + ((φ t).2 * (v t).2
          + (φ t).1 * ((X t - 2 * (φ t).2 / (φ t).1) * (v t).2 - μ * (v t).1))) t :=
    (hp2.fun_mul hv1).fun_add (hp1.fun_mul hv2)
  have h3 := h1.prodMk h2
  have hne := (hpos t).ne'
  have e : p334_field (fun t => -X t) (fun t => -c t + (lam + μ)) (fun _ => 0) t
      ((φ t).1 * (v t).1, (φ t).2 * (v t).1 + (φ t).1 * (v t).2)
      = ((φ t).2 * (v t).1 + (φ t).1 * (v t).2,
        (X t * (φ t).2 + (c t - lam) * (φ t).1) * (v t).1 + (φ t).2 * (v t).2
        + ((φ t).2 * (v t).2
          + (φ t).1 * ((X t - 2 * (φ t).2 / (φ t).1) * (v t).2 - μ * (v t).1))) := by
    ext
    · simp only [p334_field]
    · simp only [p334_field]
      field_simp
      ring
  rw [e]
  exact h3

/-- Converse of the ground-state transform, by uniqueness. -/
theorem p334_untransform (X c : ℝ → ℝ) (hX : p334_CP X) (hc : p334_CP c) (lam μ : ℝ)
    (ψ u : ℝ → ℝ × ℝ)
    (hψ : p334_Sol (fun t => -X t) (fun t => -c t + lam) (fun _ => 0) ψ)
    (hpos : ∀ t, 0 < (ψ t).1)
    (hXt : p334_CP (fun t => -(X t - 2 * (ψ t).2 / (ψ t).1)))
    (hu : p334_Sol (fun t => -X t) (fun t => -c t + (lam + μ)) (fun _ => 0) u) :
    ∃ v : ℝ → ℝ × ℝ,
      p334_Sol (fun t => -(X t - 2 * (ψ t).2 / (ψ t).1)) (fun _ => μ) (fun _ => 0) v ∧
      ∀ t, u t = ((ψ t).1 * (v t).1, (ψ t).2 * (v t).1 + (ψ t).1 * (v t).2) := by
  obtain ⟨v, hv0, hv⟩ := p334_ex _ _ hXt (p334_CP_const μ)
    ((u 0).1 / (ψ 0).1, ((u 0).2 - (ψ 0).2 * ((u 0).1 / (ψ 0).1)) / (ψ 0).1)
  refine ⟨v, hv, ?_⟩
  have hT := p334_transform X c lam μ ψ v hψ hpos hv
  have hne := (hpos 0).ne'
  have h0 : u 0 = ((ψ 0).1 * (v 0).1, (ψ 0).2 * (v 0).1 + (ψ 0).1 * (v 0).2) := by
    rw [hv0]
    ext
    · show (u 0).1 = (ψ 0).1 * ((u 0).1 / (ψ 0).1)
      field_simp
    · show (u 0).2 = (ψ 0).2 * ((u 0).1 / (ψ 0).1)
        + (ψ 0).1 * (((u 0).2 - (ψ 0).2 * ((u 0).1 / (ψ 0).1)) / (ψ 0).1)
      field_simp
      ring
  have h := p334_uniq _ _ (p334_CP_neg hX) (p334_CP_add_const (p334_CP_neg hc) (lam + μ)) u _
    hu hT 0 h0
  intro t
  exact congrFun h t

/-- In the transformed equation at `μ = 0` the solution with data `(0, 1)` has derivative
`exp (P 1 - P 0) / ρ ^ 2` after one period. -/
theorem p334_d0 (X c : ℝ → ℝ) (lam ρ : ℝ) (hρ : 0 < ρ) (φ : ℝ → ℝ × ℝ) (P : ℝ → ℝ)
    (hP : ∀ t, HasDerivAt P (X t) t)
    (hφ : p334_Sol (fun t => -X t) (fun t => -c t + lam) (fun _ => 0) φ)
    (hpos : ∀ t, 0 < (φ t).1) (hfl1 : (φ 1).1 = ρ * (φ 0).1) (z : ℝ → ℝ × ℝ)
    (hz : p334_Sol (fun t => -(X t - 2 * (φ t).2 / (φ t).1)) (fun _ => 0) (fun _ => 0) z)
    (hz0 : (z 0).2 = 1) : (z 1).2 = Real.exp (P 1 - P 0) / ρ ^ 2 := by
  have hw : ∀ t, HasDerivAt (fun s => (z s).2) ((X t - 2 * (φ t).2 / (φ t).1) * (z t).2) t := by
    intro t
    have h1 := p334_snd (hz t)
    have e : (p334_field (fun t => -(X t - 2 * (φ t).2 / (φ t).1)) (fun _ => 0) (fun _ => 0) t
        (z t)).2 = (X t - 2 * (φ t).2 / (φ t).1) * (z t).2 := by
      simp only [p334_field]
      ring
    rw [e] at h1
    exact h1
  have hp1 : ∀ t, HasDerivAt (fun s => (φ s).1) (φ t).2 t := fun t => p334_fst (hφ t)
  have hG : ∀ t, HasDerivAt
      (fun s => Real.exp (-(P s - P 0)) * ((φ s).1 * (φ s).1) * (z s).2) 0 t := by
    intro t
    have hne := (hpos t).ne'
    have hE : HasDerivAt (fun s => Real.exp (-(P s - P 0)))
        (Real.exp (-(P t - P 0)) * (-(X t))) t := by
      have h1 : HasDerivAt (fun s => -(P s - P 0)) (-(X t)) t := ((hP t).sub_const (P 0)).fun_neg
      exact h1.exp
    have h2 := (hE.fun_mul ((hp1 t).fun_mul (hp1 t))).fun_mul (hw t)
    refine h2.congr_deriv ?_
    field_simp
    ring
  have h10 : Real.exp (-(P 1 - P 0)) * ((φ 1).1 * (φ 1).1) * (z 1).2
      = Real.exp (-(P 0 - P 0)) * ((φ 0).1 * (φ 0).1) * (z 0).2 :=
    is_const_of_deriv_eq_zero (fun t => (hG t).differentiableAt) (fun t => (hG t).deriv) 1 0
  rw [hfl1, hz0, sub_self, neg_zero, Real.exp_zero] at h10
  have hE1 : Real.exp (P 1 - P 0) * Real.exp (-(P 1 - P 0)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hp0 := (hpos 0).ne'
  rw [eq_div_iff (pow_ne_zero 2 hρ.ne')]
  have h3 : (φ 0).1 * (φ 0).1 * ((z 1).2 * ρ ^ 2 - Real.exp (P 1 - P 0)) = 0 := by
    linear_combination (Real.exp (P 1 - P 0)) * h10 - (ρ ^ 2 * (φ 0).1 ^ 2 * (z 1).2) * hE1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (mul_self_ne_zero.mpr hp0))

/-- Algebraic core of the perturbation: a root of the direction equation near `0`. -/
theorem p334_root (a b c d δ : ℝ) (hδ : 0 ≤ δ) (hpos : 0 < b * δ ^ 2 + (a - d) * δ - c)
    (hneg : b * δ ^ 2 - (a - d) * δ - c < 0) :
    ∃ s : ℝ, |s| ≤ δ ∧ b * s ^ 2 + (a - d) * s - c = 0 := by
  have hcont : ContinuousOn (fun s : ℝ => b * s ^ 2 + (a - d) * s - c) (Set.Icc (-δ) δ) :=
    (((continuous_const.mul (continuous_id.pow 2)).add
      (continuous_const.mul continuous_id)).sub continuous_const).continuousOn
  have h := intermediate_value_Icc (by linarith : -δ ≤ δ) hcont
  have hmem : (0:ℝ) ∈ Set.Icc ((fun s : ℝ => b * s ^ 2 + (a - d) * s - c) (-δ))
      ((fun s : ℝ => b * s ^ 2 + (a - d) * s - c) δ) := by
    constructor
    · show b * (-δ) ^ 2 + (a - d) * (-δ) - c ≤ 0
      nlinarith
    · show 0 ≤ b * δ ^ 2 + (a - d) * δ - c
      linarith
  obtain ⟨s, hs, hs0⟩ := h hmem
  exact ⟨s, abs_le.mpr hs, hs0⟩

theorem p334_comp_le (p q : ℝ × ℝ) (η : ℝ) (h : ‖p - q‖ ≤ η) :
    |p.1 - q.1| ≤ η ∧ |p.2 - q.2| ≤ η := by
  constructor
  · have h1 := (norm_fst_le (p - q)).trans h
    rw [Real.norm_eq_abs] at h1
    exact h1
  · have h1 := (norm_snd_le (p - q)).trans h
    rw [Real.norm_eq_abs] at h1
    exact h1

/-- Constants for the perturbation argument. -/
theorem p334_pert_consts (N d0 ε K1 K2 : ℝ) (hN0 : 0 ≤ N) (hd0' : d0 < 1) (hε : 0 < ε)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) :
    ∃ θ δ η μ : ℝ, 0 < θ ∧ θ ≤ ε ∧ θ ≤ 1 - d0 ∧ θ ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 / 4 ∧ δ * N ≤ θ / 4 ∧
      0 < η ∧ 8 * η = θ * δ ∧ 0 < μ ∧ μ ≤ 1 ∧ K1 * μ ≤ η ∧ K2 * μ ≤ η := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = min ε (min (1 - d0) 1) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact lt_min hε (lt_min (by linarith) one_pos)
  have hθε : θ ≤ ε := by
    rw [hθ]
    exact min_le_left _ _
  have hθd : θ ≤ 1 - d0 := by
    rw [hθ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = θ / (4 * (N + 1)) := ⟨_, rfl⟩
  have hN1 : 0 < 4 * (N + 1) := by linarith
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact div_pos hθ0 hN1
  have hδm : δ * (N + 1) = θ / 4 := by
    rw [hδ]
    field_simp
  have hδN : δ * N ≤ θ / 4 := by linarith
  have hδ14 : δ ≤ 1 / 4 := by
    have h1 := mul_nonneg hδ0.le hN0
    linarith
  obtain ⟨η, hη⟩ : ∃ η, η = θ * δ / 8 := ⟨_, rfl⟩
  have hθδ : 0 < θ * δ := mul_pos hθ0 hδ0
  have hη0 : 0 < η := by
    rw [hη]
    linarith
  have hη1 : η ≤ 1 := by
    have h1 : θ * δ ≤ 1 * (1 / 4) := mul_le_mul hθ1 hδ14 hδ0.le zero_le_one
    rw [hη]
    linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = η / (K1 + K2 + 1) := ⟨_, rfl⟩
  have hKK : 0 < K1 + K2 + 1 := by linarith
  have hμ0 : 0 < μ := by
    rw [hμ]
    exact div_pos hη0 hKK
  have hμK : μ * (K1 + K2 + 1) = η := by
    rw [hμ]
    field_simp
  have h1 := mul_nonneg hK1 hμ0.le
  have h2 := mul_nonneg hK2 hμ0.le
  refine ⟨θ, δ, η, μ, hθ0, hθε, hθd, hθ1, hδ0, hδ14, hδN, hη0, ?_, hμ0, ?_, ?_, ?_⟩
  · rw [hη]
    ring
  · linarith
  · linarith
  · linarith

/-- Estimates for the direction equation in the perturbation argument. -/
theorem p334_pert_alg (N d0 θ δ η a b c d b0 : ℝ) (hθd : θ ≤ 1 - d0)
    (hδ0 : 0 < δ) (hδ14 : δ ≤ 1 / 4) (hδN : δ * N ≤ θ / 4) (hη0 : 0 < η) (hη8 : 8 * η = θ * δ)
    (hb0 : |b0| ≤ N) (qa : |a - 1| ≤ η) (qc : |c - 0| ≤ η) (qb : |b - b0| ≤ η)
    (qd : |d - d0| ≤ η) :
    |b| ≤ N + η ∧ 0 < b * δ ^ 2 + (a - d) * δ - c ∧ b * δ ^ 2 - (a - d) * δ - c < 0 := by
  have qa' := abs_le.mp qa
  have qc' := abs_le.mp qc
  have qb' := abs_le.mp qb
  have qd' := abs_le.mp qd
  have hb0' := abs_le.mp hb0
  have hbN : |b| ≤ N + η := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbN' := abs_le.mp hbN
  have hsq := sq_nonneg δ
  have hδ2 : δ ^ 2 ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hδ14 hδ0.le
    have h2 : δ ^ 2 = δ * δ := sq δ
    linarith
  have hbd1 := mul_le_mul_of_nonneg_right hbN'.1 hsq
  have hbd2 := mul_le_mul_of_nonneg_right hbN'.2 hsq
  have h3 := mul_le_mul_of_nonneg_right hδN hδ0.le
  have h4 := mul_le_mul_of_nonneg_left hδ2 hη0.le
  have hNd : (N + η) * δ ^ 2 ≤ θ / 4 * δ + η := by linarith
  have had : θ - 2 * η ≤ a - d := by linarith
  have had2 := mul_le_mul_of_nonneg_right had hδ0.le
  have hηδ := mul_le_mul_of_nonneg_left (by linarith : δ ≤ 1) hη0.le
  refine ⟨hbN, ?_, ?_⟩
  · linarith
  · linarith

theorem p334_pert_alg2 (N θ δ η s x : ℝ) (hδ0 : 0 < δ) (hδ14 : δ ≤ 1 / 4)
    (hδN : δ * N ≤ θ / 4) (hη0 : 0 < η) (hs : |s| ≤ δ) (hx : |x| ≤ N + η) :
    |s * x| ≤ θ / 4 + η := by
  rw [abs_mul]
  have h1 : |s| * |x| ≤ δ * (N + η) := mul_le_mul hs hx (abs_nonneg _) hδ0.le
  have h2 := mul_le_mul_of_nonneg_left (by linarith : δ ≤ 1) hη0.le
  linarith

/-- Perturbation: if for `v'' + B v' = 0` the solution with data `(0, 1)` has derivative `< 1`
after one period, then for some `μ > 0` the equation `v'' + B v' + μ v = 0` has a positive
Floquet solution with multiplier as close to `1` as we like. -/
theorem p334_pert (B : ℝ → ℝ) (hB : p334_CP B) (z : ℝ → ℝ × ℝ)
    (hz : p334_Sol B (fun _ => 0) (fun _ => 0) z) (hz0 : z 0 = (0, 1)) (hd0 : (z 1).2 < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ r : ℝ, |r - 1| < ε ∧ 0 < r ∧ ∃ y : ℝ → ℝ × ℝ,
      p334_Sol B (fun _ => μ) (fun _ => 0) y ∧ (∀ t, y (t + 1) = r • y t) ∧
      ∀ t, 0 < (y t).1 := by
  have hC0 : p334_CP (fun _ : ℝ => (0:ℝ)) := p334_CP_const 0
  have hone : p334_Sol B (fun _ => 0) (fun _ => 0) (fun _ => ((1:ℝ), (0:ℝ))) :=
    p334_const_sol B _ 1 (fun t => zero_mul _)
  obtain ⟨K1, hK1, hc1⟩ := p334_cont B (fun _ => 0) hB hC0 _ hone 1 zero_le_one
  obtain ⟨K2, hK2, hc2⟩ := p334_cont B (fun _ => 0) hB hC0 z hz 1 zero_le_one
  have hcz : Continuous z := continuous_iff_continuousAt.mpr (fun t => (hz t).continuousAt)
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcz.continuousOn
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 ⟨le_refl _, zero_le_one⟩)
  have hzN : ∀ t ∈ Set.Icc (0:ℝ) 1, |(z t).1| ≤ N := by
    intro t ht
    have h := (norm_fst_le (z t)).trans (hN t ht)
    rw [Real.norm_eq_abs] at h
    exact h
  obtain ⟨b0, d0, hz1⟩ : ∃ b0 d0, z 1 = (b0, d0) := ⟨(z 1).1, (z 1).2, rfl⟩
  have hd0' : d0 < 1 := by
    rw [hz1] at hd0
    exact hd0
  have hb0N : |b0| ≤ N := by
    have h := hzN 1 ⟨zero_le_one, le_refl _⟩
    rw [hz1] at h
    exact h
  obtain ⟨θ, δ, η, μ, hθ0, hθε, hθd, hθ1, hδ0, hδ14, hδN, hη0, hη8, hμ0, hμ1, hK1μ, hK2μ⟩ :=
    p334_pert_consts N d0 ε K1 K2 hN0 hd0' hε hK1 hK2
  have habs : |μ| ≤ 1 := by
    rw [abs_of_pos hμ0]
    exact hμ1
  refine ⟨μ, hμ0, ?_⟩
  have hCμ : p334_CP (fun _ : ℝ => μ) := p334_CP_const μ
  have eμ : (fun t : ℝ => (fun _ : ℝ => (0:ℝ)) t + μ) = fun _ => μ := by
    funext t
    exact zero_add μ
  obtain ⟨v1, hv10, hv1⟩ := p334_ex B _ hB hCμ (1, 0)
  obtain ⟨v2, hv20, hv2⟩ := p334_ex B _ hB hCμ (0, 1)
  have hv1' : p334_Sol B (fun t => (fun _ : ℝ => (0:ℝ)) t + μ) (fun _ => 0) v1 := by
    rw [eμ]
    exact hv1
  have hv2' : p334_Sol B (fun t => (fun _ : ℝ => (0:ℝ)) t + μ) (fun _ => 0) v2 := by
    rw [eμ]
    exact hv2
  have g1 : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖v1 t - (1, 0)‖ ≤ η := fun t ht =>
    (hc1 μ habs v1 hv1' hv10 t ht).trans (by rw [abs_of_pos hμ0]; exact hK1μ)
  have g2 : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖v2 t - z t‖ ≤ η := fun t ht =>
    (hc2 μ habs v2 hv2' (by rw [hv20, hz0]) t ht).trans (by rw [abs_of_pos hμ0]; exact hK2μ)
  obtain ⟨a, c', hv11⟩ : ∃ a c', v1 1 = (a, c') := ⟨(v1 1).1, (v1 1).2, rfl⟩
  obtain ⟨b, d, hv21⟩ : ∃ b d, v2 1 = (b, d) := ⟨(v2 1).1, (v2 1).2, rfl⟩
  have q1 := p334_comp_le (v1 1) (1, 0) η (g1 1 ⟨zero_le_one, le_refl _⟩)
  have q2 := p334_comp_le (v2 1) (z 1) η (g2 1 ⟨zero_le_one, le_refl _⟩)
  rw [hv11] at q1
  rw [hv21, hz1] at q2
  have qa : |a - 1| ≤ η := q1.1
  have qc : |c' - 0| ≤ η := q1.2
  have qb : |b - b0| ≤ η := q2.1
  have qd : |d - d0| ≤ η := q2.2
  obtain ⟨hbN, hFp, hFn⟩ := p334_pert_alg N d0 θ δ η a b c' d b0 hθd hδ0 hδ14 hδN hη0 hη8 hb0N
    qa qc qb qd
  have qa' := abs_le.mp qa
  obtain ⟨s, hs, hF⟩ := p334_root a b c' d δ hδ0.le hFp hFn
  have hηθ : 8 * η ≤ θ := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith : δ ≤ 1) hθ0.le
    linarith
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ → ℝ × ℝ, Y = fun t => (1:ℝ) • v1 t + s • v2 t := ⟨_, rfl⟩
  have hYt : ∀ t, Y t = (1:ℝ) • v1 t + s • v2 t := fun t => by rw [hYdef]
  have hysol : p334_Sol B (fun _ => μ) (fun _ => 0) Y := by
    rw [hYdef]
    exact p334_comb _ _ v1 v2 hv1 hv2 1 s
  have hy0 : Y 0 = (1, s) := by
    rw [hYt, hv10, hv20]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, mul_zero, add_zero]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, zero_add]
  have hy1 : Y 1 = (a + s * b) • Y 0 := by
    rw [hy0, hYt, hv11, hv21]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, one_mul]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, one_mul]
      linear_combination -hF
  have hsb : |s * b| ≤ θ / 4 + η := p334_pert_alg2 N θ δ η s b hδ0 hδ14 hδN hη0 hs hbN
  have hsb' := abs_le.mp hsb
  have hr1 : |a + s * b - 1| < ε := by
    rw [abs_lt]
    constructor
    · linarith
    · linarith
  have hr0 : 0 < a + s * b := by linarith
  have hfl := p334_floq B _ hB hCμ Y hysol (a + s * b) hy1
  refine ⟨a + s * b, hr1, hr0, Y, hysol, hfl, ?_⟩
  have hpos01 : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < (Y t).1 := by
    intro t ht
    have p1 := (p334_comp_le (v1 t) (1, 0) η (g1 t ht)).1
    have p2 := (p334_comp_le (v2 t) (z t) η (g2 t ht)).1
    have p1' : |(v1 t).1 - 1| ≤ η := p1
    have p1'' := abs_le.mp p1'
    have p2' := abs_le.mp p2
    have p3 := abs_le.mp (hzN t ht)
    have hv2N : |(v2 t).1| ≤ N + η := abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 : |s * (v2 t).1| ≤ θ / 4 + η :=
      p334_pert_alg2 N θ δ η s (v2 t).1 hδ0 hδ14 hδN hη0 hs hv2N
    have h1' := abs_le.mp h1
    rw [hYt]
    show 0 < ((1:ℝ) • v1 t).1 + (s • v2 t).1
    simp only [Prod.smul_fst, smul_eq_mul, one_mul]
    linarith
  intro t
  obtain ⟨t', ht', k, hk, e⟩ := p334_floq_reduce Y (a + s * b) hr0 hfl t
  rw [e]
  show 0 < k * (Y t').1
  exact mul_pos hk (hpos01 t' ht')

/-- Membership in `A` with the initial value normalised to the unit sphere. -/
theorem p334_A_norm (X c : ℝ → ℝ) (lam : ℝ) (h : p334_A X c lam) :
    ∃ ρ : ℝ, 1 ≤ ρ ∧ ∃ y : ℝ → ℝ × ℝ,
      p334_Sol (fun t => -X t) (fun t => -c t + lam) (fun _ => 0) y ∧
      (∀ t, y (t + 1) = ρ • y t) ∧ (∀ t, 0 < (y t).1) ∧ ‖y 0‖ = 1 := by
  obtain ⟨ρ, hρ, y, hy, hfl, hpos⟩ := h
  have hne : y 0 ≠ 0 := fun h0 => by
    have h1 := hpos 0
    rw [h0] at h1
    exact lt_irrefl _ h1
  have hn : 0 < ‖y 0‖ := norm_pos_iff.mpr hne
  refine ⟨ρ, hρ, fun t => ‖y 0‖⁻¹ • y t, p334_sol_smul _ _ _ y hy, ?_, ?_, ?_⟩
  · intro t
    show ‖y 0‖⁻¹ • y (t + 1) = ρ • (‖y 0‖⁻¹ • y t)
    rw [hfl t, smul_comm]
  · intro t
    show 0 < ‖y 0‖⁻¹ * (y t).1
    exact mul_pos (inv_pos.mpr hn) (hpos t)
  · show ‖‖y 0‖⁻¹ • y 0‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']

/-- A solution is the combination of the two basic solutions given by its initial value. -/
theorem p334_decomp (B C : ℝ → ℝ) (hB : p334_CP B) (hC : p334_CP C) (y V1 V2 : ℝ → ℝ × ℝ)
    (hy : p334_Sol B C (fun _ => 0) y) (hV1 : p334_Sol B C (fun _ => 0) V1)
    (hV2 : p334_Sol B C (fun _ => 0) V2) (h1 : V1 0 = (1, 0)) (h2 : V2 0 = (0, 1)) (t : ℝ) :
    y t = (y 0).1 • V1 t + (y 0).2 • V2 t := by
  have h0 : y 0 = (y 0).1 • V1 0 + (y 0).2 • V2 0 := by
    rw [h1, h2]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, mul_zero, add_zero]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, zero_add]
  have h := p334_uniq B C hB hC y (fun t => (y 0).1 • V1 t + (y 0).2 • V2 t) hy
    (p334_comb B C V1 V2 hV1 hV2 (y 0).1 (y 0).2) 0 h0
  exact congrFun h t

/-- The set `A` is sequentially closed. -/
theorem p334_closed (X c : ℝ → ℝ) (hX : p334_CP X) (hc : p334_CP c) (lam : ℕ → ℝ) (L Λ : ℝ)
    (hlim : Filter.Tendsto lam Filter.atTop (nhds L)) (hΛ : ∀ k, |lam k - L| ≤ Λ)
    (hmem : ∀ k, p334_A X c (lam k)) : p334_A X c L := by
  have hB : p334_CP (fun t => -X t) := p334_CP_neg hX
  have hCL : p334_CP (fun t => -c t + L) := p334_CP_add_const (p334_CP_neg hc) L
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛ 0)
  choose ρ hρ y hy hfl hpos hn using fun k => p334_A_norm X c (lam k) (hmem k)
  obtain ⟨a, ha, φ, hφ, hconv⟩ := (isCompact_sphere (0 : ℝ × ℝ) 1).tendsto_subseq
    (x := fun k => y k 0) (fun k => by rw [mem_sphere_zero_iff_norm]; exact hn k)
  have ha1 : ‖a‖ = 1 := by rwa [mem_sphere_zero_iff_norm] at ha
  obtain ⟨U1, hU10, hU1⟩ := p334_ex _ _ hB hCL (1, 0)
  obtain ⟨U2, hU20, hU2⟩ := p334_ex _ _ hB hCL (0, 1)
  obtain ⟨K1, hK1, hc1⟩ := p334_cont _ _ hB hCL U1 hU1 Λ hΛ0
  obtain ⟨K2, hK2, hc2⟩ := p334_cont _ _ hB hCL U2 hU2 Λ hΛ0
  have hCk : ∀ k, p334_CP (fun t => -c t + lam k) := fun k =>
    p334_CP_add_const (p334_CP_neg hc) (lam k)
  choose V1 hV10 hV1 using fun k => p334_ex _ _ hB (hCk k) (1, 0)
  choose V2 hV20 hV2 using fun k => p334_ex _ _ hB (hCk k) (0, 1)
  have eC : ∀ k, (fun t => (-c t + L) + (lam k - L)) = fun t => -c t + lam k := fun k => by
    funext t
    ring
  have hV1c : ∀ k, ∀ t ∈ Set.Icc (0:ℝ) 1, ‖V1 k t - U1 t‖ ≤ K1 * |lam k - L| := by
    intro k t ht
    refine hc1 (lam k - L) (hΛ k) (V1 k) ?_ (by rw [hV10, hU10]) t ht
    rw [eC k]
    exact hV1 k
  have hV2c : ∀ k, ∀ t ∈ Set.Icc (0:ℝ) 1, ‖V2 k t - U2 t‖ ≤ K2 * |lam k - L| := by
    intro k t ht
    refine hc2 (lam k - L) (hΛ k) (V2 k) ?_ (by rw [hV20, hU20]) t ht
    rw [eC k]
    exact hV2 k
  have hyk : ∀ k t, y k t = (y k 0).1 • V1 k t + (y k 0).2 • V2 k t := fun k t =>
    p334_decomp _ _ hB (hCk k) (y k) (V1 k) (V2 k) (hy k) (hV1 k) (hV2 k) (hV10 k) (hV20 k) t
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ → ℝ × ℝ, Y = fun t => a.1 • U1 t + a.2 • U2 t := ⟨_, rfl⟩
  have hYt : ∀ t, Y t = a.1 • U1 t + a.2 • U2 t := fun t => by rw [hYdef]
  have hYsol : p334_Sol (fun t => -X t) (fun t => -c t + L) (fun _ => 0) Y := by
    rw [hYdef]
    exact p334_comb _ _ U1 U2 hU1 hU2 a.1 a.2
  have hY0 : Y 0 = a := by
    rw [hYt, hU10, hU20]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, mul_zero, add_zero]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, zero_add]
  have hlim0 : Filter.Tendsto (fun j => |lam (φ j) - L|) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun j => lam (φ j)) Filter.atTop (nhds L) :=
      hlim.comp hφ.tendsto_atTop
    have h2 := (h1.sub_const L).abs
    rwa [sub_self, abs_zero] at h2
  have hVconv : ∀ (V : ℕ → ℝ → ℝ × ℝ) (U : ℝ → ℝ × ℝ) (K : ℝ),
      (∀ k, ∀ t ∈ Set.Icc (0:ℝ) 1, ‖V k t - U t‖ ≤ K * |lam k - L|) →
      ∀ t ∈ Set.Icc (0:ℝ) 1, Filter.Tendsto (fun j => V (φ j) t) Filter.atTop (nhds (U t)) := by
    intro V U K hV t ht
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 : Filter.Tendsto (fun j => K * |lam (φ j) - L|) Filter.atTop (nhds 0) := by
      have h4 := hlim0.const_mul K
      rwa [mul_zero] at h4
    exact squeeze_zero (fun j => norm_nonneg _) (fun j => hV (φ j) t ht) h3
  have hyconv : ∀ t ∈ Set.Icc (0:ℝ) 1,
      Filter.Tendsto (fun j => y (φ j) t) Filter.atTop (nhds (Y t)) := by
    intro t ht
    have ha1' : Filter.Tendsto (fun j => (y (φ j) 0).1) Filter.atTop (nhds a.1) :=
      (continuous_fst.tendsto a).comp hconv
    have ha2' : Filter.Tendsto (fun j => (y (φ j) 0).2) Filter.atTop (nhds a.2) :=
      (continuous_snd.tendsto a).comp hconv
    have h := (ha1'.smul (hVconv V1 U1 K1 hV1c t ht)).add
      (ha2'.smul (hVconv V2 U2 K2 hV2c t ht))
    rw [hYt]
    refine h.congr (fun j => ?_)
    exact (hyk (φ j) t).symm
  have hY01 : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ (Y t).1 := by
    intro t ht
    have h : Filter.Tendsto (fun j => (y (φ j) t).1) Filter.atTop (nhds (Y t).1) :=
      (continuous_fst.tendsto (Y t)).comp (hyconv t ht)
    exact ge_of_tendsto' h (fun j => (hpos (φ j) t).le)
  have hρk : ∀ k, ρ k = ‖y k 1‖ := by
    intro k
    have h := hfl k 0
    rw [zero_add] at h
    rw [h, norm_smul, hn k, mul_one, Real.norm_of_nonneg (zero_le_one.trans (hρ k))]
  have h1conv := hyconv 1 ⟨zero_le_one, le_refl _⟩
  have hρconv : Filter.Tendsto (fun j => ρ (φ j)) Filter.atTop (nhds ‖Y 1‖) := by
    have h := h1conv.norm
    refine h.congr (fun j => ?_)
    exact (hρk (φ j)).symm
  have hρL : 1 ≤ ‖Y 1‖ := ge_of_tendsto' hρconv (fun j => hρ (φ j))
  have hY1 : Y 1 = ‖Y 1‖ • Y 0 := by
    rw [hY0]
    have h : Filter.Tendsto (fun j => ρ (φ j) • y (φ j) 0) Filter.atTop (nhds (‖Y 1‖ • a)) :=
      hρconv.smul hconv
    refine tendsto_nhds_unique h1conv (h.congr (fun j => ?_))
    have h2 := hfl (φ j) 0
    rw [zero_add] at h2
    exact h2.symm
  have hflY := p334_floq _ _ hB hCL Y hYsol ‖Y 1‖ hY1
  have hYnn : ∀ t, 0 ≤ (Y t).1 := by
    intro t
    obtain ⟨t', ht', k, hk, e⟩ := p334_floq_reduce Y ‖Y 1‖ (by linarith) hflY t
    rw [e]
    show 0 ≤ k * (Y t').1
    exact mul_nonneg hk.le (hY01 t' ht')
  have hY0ne : Y 0 ≠ 0 := by
    rw [hY0]
    intro h0
    rw [h0, norm_zero] at ha1
    exact zero_ne_one ha1
  exact ⟨‖Y 1‖, hρL, Y, hYsol, hflY, p334_pos_of_nonneg _ _ hB hCL Y hYsol hYnn hY0ne⟩

/-- The transformed drift coefficient is continuous and 1-periodic. -/
theorem p334_CP_Xt (X : ℝ → ℝ) (hX : p334_CP X) (B C : ℝ → ℝ) (φ : ℝ → ℝ × ℝ)
    (hφ : p334_Sol B C (fun _ => 0) φ) (ρ : ℝ) (hρ : 0 < ρ)
    (hfl : ∀ t, φ (t + 1) = ρ • φ t) (hpos : ∀ t, 0 < (φ t).1) :
    p334_CP (fun t => -(X t - 2 * (φ t).2 / (φ t).1)) := by
  have hcφ : Continuous φ := continuous_iff_continuousAt.mpr (fun t => (hφ t).continuousAt)
  refine ⟨(hX.1.sub ((continuous_const.mul hcφ.snd).div hcφ.fst
    (fun t => (hpos t).ne'))).neg, fun t => ?_⟩
  show -(X (t + 1) - 2 * (φ (t + 1)).2 / (φ (t + 1)).1) = -(X t - 2 * (φ t).2 / (φ t).1)
  rw [hX.2 t, hfl t]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have e : 2 * (ρ * (φ t).2) / (ρ * (φ t).1) = 2 * (φ t).2 / (φ t).1 := by
    rw [← mul_assoc, mul_comm 2 ρ, mul_assoc, mul_div_mul_left _ _ hρ.ne']
  rw [e]

/-- Existence of a positive periodic solution when `P 1 ≤ P 0` (`P` a primitive of `X`). -/
theorem p334_exists_le (X c : ℝ → ℝ) (hX : p334_CP X) (hc : p334_CP c) (hc0 : ∀ t, 0 ≤ c t)
    (P : ℝ → ℝ) (hP : ∀ t, HasDerivAt P (X t) t) (hD : P 1 ≤ P 0) :
    ∃ lam : ℝ, ∃ y : ℝ → ℝ × ℝ,
      p334_Sol (fun t => -X t) (fun t => -c t + lam) (fun _ => 0) y ∧
      (∀ t, y (t + 1) = y t) ∧ ∀ t, 0 < (y t).1 := by
  obtain ⟨Mx, hMx⟩ := p334_CP_bdd hX
  obtain ⟨Mc, hMc⟩ := p334_CP_bdd hc
  have hne : ({l : ℝ | p334_A X c l}).Nonempty := ⟨0, p334_zero_mem X c hX hc hc0⟩
  have hbd : BddAbove ({l : ℝ | p334_A X c l}) :=
    ⟨Mx ^ 2 / 4 + Mc, fun lam h => p334_A_bound X c Mx Mc hMx hMc lam h⟩
  obtain ⟨lam, hmono, hlim, hmem⟩ := exists_seq_tendsto_sSup hne hbd
  obtain ⟨L, hL⟩ : ∃ L, L = sSup ({l : ℝ | p334_A X c l}) := ⟨_, rfl⟩
  rw [← hL] at hlim
  have hle : ∀ k, lam k ≤ L := fun k => by
    rw [hL]
    exact le_csSup hbd (hmem k)
  have hAL : p334_A X c L := p334_closed X c hX hc lam L (L - lam 0) hlim (fun k => by
    rw [abs_le]
    constructor
    · linarith [hmono (Nat.zero_le k)]
    · linarith [hle k, hle 0]) hmem
  obtain ⟨ρ, hρ, φ, hφ, hfl, hpos⟩ := hAL
  rcases hρ.eq_or_lt with h1 | h1
  · refine ⟨L, φ, hφ, fun t => ?_, hpos⟩
    rw [hfl t, ← h1, one_smul]
  · exfalso
    have hρ0 : 0 < ρ := by linarith
    have hXt : p334_CP (fun t => -(X t - 2 * (φ t).2 / (φ t).1)) :=
      p334_CP_Xt X hX _ _ φ hφ ρ hρ0 hfl hpos
    obtain ⟨z, hz0, hz⟩ := p334_ex _ _ hXt (p334_CP_const 0) (0, 1)
    have hfl1 : (φ 1).1 = ρ * (φ 0).1 := by
      have h := hfl 0
      rw [zero_add] at h
      rw [h]
      rfl
    have hd := p334_d0 X c L ρ hρ0 φ P hP hφ hpos hfl1 z hz (by rw [hz0])
    have hd1 : (z 1).2 < 1 := by
      rw [hd, div_lt_one (pow_pos hρ0 2)]
      have h2 : Real.exp (P 1 - P 0) ≤ 1 :=
        (Real.exp_le_exp.mpr (by linarith : P 1 - P 0 ≤ 0)).trans_eq Real.exp_zero
      have h3 : 1 < ρ ^ 2 := by nlinarith
      linarith
    obtain ⟨μ, hμ, r, hr, hr0, v, hv, hvfl, hvpos⟩ := p334_pert _ hXt z hz hz0 hd1 (1 - 1 / ρ)
      (by rw [sub_pos, div_lt_one hρ0]; exact h1)
    have hT := p334_transform X c L μ φ v hφ hpos hv
    have hmemμ : p334_A X c (L + μ) := by
      refine ⟨ρ * r, ?_, _, hT, ?_, ?_⟩
      · have hr' := (abs_lt.mp hr).1
        have h3 : 1 / ρ < r := by linarith
        have h4 := mul_lt_mul_of_pos_left h3 hρ0
        rw [mul_one_div_cancel hρ0.ne'] at h4
        exact h4.le
      · intro t
        show ((φ (t + 1)).1 * (v (t + 1)).1,
            (φ (t + 1)).2 * (v (t + 1)).1 + (φ (t + 1)).1 * (v (t + 1)).2)
          = (ρ * r) • ((φ t).1 * (v t).1, (φ t).2 * (v t).1 + (φ t).1 * (v t).2)
        rw [hfl t, hvfl t]
        ext
        · simp only [Prod.smul_fst, smul_eq_mul]
          ring
        · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
      · intro t
        exact mul_pos (hpos t) (hvpos t)
    have h5 : L + μ ≤ sSup ({l : ℝ | p334_A X c l}) := le_csSup hbd hmemμ
    rw [← hL] at h5
    linarith

/-- Reflection `t ↦ -t` of a solution. -/
theorem p334_reflect (B C : ℝ → ℝ) (y : ℝ → ℝ × ℝ)
    (hy : p334_Sol (fun t => -B (-t)) (fun t => C (-t)) (fun _ => 0) y) :
    p334_Sol B C (fun _ => 0) (fun t => ((y (-t)).1, -(y (-t)).2)) := by
  intro t
  have h1 : HasDerivAt (fun s => (y s).1) (y (-t)).2 (-t) := p334_fst (hy (-t))
  have h2 : HasDerivAt (fun s => (y s).2) (B t * (y (-t)).2 - C t * (y (-t)).1) (-t) := by
    have h := p334_snd (hy (-t))
    have e : (p334_field (fun t => -B (-t)) (fun t => C (-t)) (fun _ => 0) (-t) (y (-t))).2
        = B t * (y (-t)).2 - C t * (y (-t)).1 := by
      simp only [p334_field, neg_neg]
      ring
    rw [e] at h
    exact h
  have g1 : HasDerivAt (fun s => (y (-s)).1) ((y (-t)).2 * (-1)) t :=
    HasDerivAt.comp (h := fun s : ℝ => -s) (x := t) h1 (hasDerivAt_neg' (x := t))
  have g2' : HasDerivAt (fun s => (y (-s)).2)
      ((B t * (y (-t)).2 - C t * (y (-t)).1) * (-1)) t :=
    HasDerivAt.comp (h := fun s : ℝ => -s) (x := t) h2 (hasDerivAt_neg' (x := t))
  have g2 : HasDerivAt (fun s => -(y (-s)).2)
      (-((B t * (y (-t)).2 - C t * (y (-t)).1) * (-1))) t := g2'.fun_neg
  have h3 := g1.prodMk g2
  have e : p334_field B C (fun _ => 0) t ((y (-t)).1, -(y (-t)).2)
      = ((y (-t)).2 * (-1), -((B t * (y (-t)).2 - C t * (y (-t)).1) * (-1))) := by
    ext
    · simp only [p334_field]
      ring
    · simp only [p334_field]
      ring
  rw [e]
  exact h3

/-- Existence of a positive periodic solution (some eigenvalue `lam`). -/
theorem p334_exists (X c : ℝ → ℝ) (hX : p334_CP X) (hc : p334_CP c) (hc0 : ∀ t, 0 ≤ c t) :
    ∃ lam : ℝ, ∃ y : ℝ → ℝ × ℝ,
      p334_Sol (fun t => -X t) (fun t => -c t + lam) (fun _ => 0) y ∧
      (∀ t, y (t + 1) = y t) ∧ ∀ t, 0 < (y t).1 := by
  obtain ⟨P, hP⟩ := p334_prim X hX.1
  rcases le_or_gt (P 1) (P 0) with h | h
  · exact p334_exists_le X c hX hc hc0 P hP h
  · have hper : ∀ (f : ℝ → ℝ), Function.Periodic f 1 → ∀ t, f (-(t + 1)) = f (-t) := by
      intro f hf t
      have h1 := hf (-(t + 1))
      rw [show -(t + 1) + 1 = -t by ring] at h1
      exact h1.symm
    have hXr : p334_CP (fun t => -X (-t)) :=
      ⟨(hX.1.comp continuous_neg).neg, fun t => by
        show -X (-(t + 1)) = -X (-t)
        rw [hper X hX.2 t]⟩
    have hcr : p334_CP (fun t => c (-t)) :=
      ⟨hc.1.comp continuous_neg, fun t => by
        show c (-(t + 1)) = c (-t)
        rw [hper c hc.2 t]⟩
    have hPr : ∀ t, HasDerivAt (fun s => P (-s)) (-X (-t)) t := by
      intro t
      have h1 : HasDerivAt (fun s => P (-s)) (X (-t) * (-1)) t :=
        HasDerivAt.comp (h := fun s : ℝ => -s) (x := t) (hP (-t)) (hasDerivAt_neg' (x := t))
      refine h1.congr_deriv ?_
      ring
    have hconst : ∀ t, HasDerivAt (fun s => P (s + 1) - P s) 0 t := by
      intro t
      have h1 : HasDerivAt (fun s => P (s + 1)) (X (t + 1)) t :=
        HasDerivAt.comp_add_const t 1 (hP (t + 1))
      have h2 := h1.fun_sub (hP t)
      rw [hX.2 t, sub_self] at h2
      exact h2
    have h10 : P (-1 + 1) - P (-1) = P (0 + 1) - P 0 :=
      is_const_of_deriv_eq_zero (fun t => (hconst t).differentiableAt)
        (fun t => (hconst t).deriv) (-1) 0
    rw [neg_add_cancel, zero_add] at h10
    obtain ⟨lam, y, hy, hyper, hpos⟩ := p334_exists_le (fun t => -X (-t)) (fun t => c (-t))
      hXr hcr (fun t => hc0 (-t)) (fun s => P (-s)) hPr (by
        show P (-1) ≤ P (-0)
        rw [neg_zero]
        linarith)
    refine ⟨lam, fun t => ((y (-t)).1, -(y (-t)).2), ?_, ?_, fun t => hpos (-t)⟩
    · exact p334_reflect (fun t => -X t) (fun t => -c t + lam) y hy
    · intro t
      show ((y (-(t + 1))).1, -(y (-(t + 1))).2) = ((y (-t)).1, -(y (-t)).2)
      have h1 := hyper (-(t + 1))
      rw [show -(t + 1) + 1 = -t by ring] at h1
      rw [← h1]

/-- The eigenvalue of a positive periodic solution is positive when `c ≥ 0`, `c ≢ 0`. -/
theorem p334_lam_pos (X c : ℝ → ℝ) (hX : p334_CP X) (hc0 : ∀ t, 0 ≤ c t) (x₀ : ℝ)
    (hx₀ : c x₀ ≠ 0) (lam : ℝ) (ψ : ℝ → ℝ × ℝ)
    (hψ : p334_Sol (fun t => -X t) (fun t => -c t + lam) (fun _ => 0) ψ)
    (hper : ∀ t, ψ (t + 1) = ψ t) (hpos : ∀ t, 0 < (ψ t).1) : 0 < lam := by
  by_contra hcon
  have hlam : lam ≤ 0 := not_lt.mp hcon
  obtain ⟨P, hP⟩ := p334_prim X hX.1
  have hu : ∀ t, HasDerivAt (fun s => (ψ s).1) (ψ t).2 t := fun t => p334_fst (hψ t)
  have hw : ∀ t, HasDerivAt (fun s => (ψ s).2) (X t * (ψ t).2 + (c t - lam) * (ψ t).1) t := by
    intro t
    have h1 := p334_snd (hψ t)
    have e : (p334_field (fun t => -X t) (fun t => -c t + lam) (fun _ => 0) t (ψ t)).2
        = X t * (ψ t).2 + (c t - lam) * (ψ t).1 := by
      simp only [p334_field]
      ring
    rw [e] at h1
    exact h1
  have h01 : (ψ 0).1 = (ψ 1).1 := by
    have h := hper 0
    rw [zero_add] at h
    rw [h]
  obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_zero (f := fun s => (ψ s).1) zero_lt_one
    (continuous_iff_continuousAt.mpr (fun t => (hu t).continuousAt)).continuousOn h01
    (fun t _ => hu t)
  have hξ0 : (ψ ξ).2 = 0 := hξ
  have hq : ∀ t, HasDerivAt (fun s => Real.exp (-P s) * (ψ s).2)
      (Real.exp (-P t) * ((c t - lam) * (ψ t).1)) t := by
    intro t
    have hG : HasDerivAt (fun r => Real.exp (-P r)) (Real.exp (-P t) * (-X t)) t :=
      (hP t).fun_neg.exp
    refine (hG.fun_mul (hw t)).congr_deriv ?_
    ring
  have hqm : Monotone (fun s => Real.exp (-P s) * (ψ s).2) :=
    monotone_of_deriv_nonneg (fun s => (hq s).differentiableAt) (fun s => by
      rw [(hq s).deriv]
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (by linarith [hc0 s]) (hpos s).le))
  have hξ1 : (ψ (ξ + 1)).2 = 0 := by
    rw [hper ξ]
    exact hξ0
  have hz : ∀ s ∈ Set.Icc ξ (ξ + 1), (ψ s).2 = 0 := by
    intro s hs
    have h1 : Real.exp (-P ξ) * (ψ ξ).2 ≤ Real.exp (-P s) * (ψ s).2 := hqm hs.1
    have h2 : Real.exp (-P s) * (ψ s).2 ≤ Real.exp (-P (ξ + 1)) * (ψ (ξ + 1)).2 := hqm hs.2
    rw [hξ0, mul_zero] at h1
    rw [hξ1, mul_zero] at h2
    have h3 : Real.exp (-P s) * (ψ s).2 = 0 := le_antisymm h2 h1
    exact (mul_eq_zero.mp h3).resolve_left (Real.exp_pos _).ne'
  have hz' : ∀ t, (ψ t).2 = 0 := by
    intro t
    have hp : Function.Periodic ψ 1 := hper
    obtain ⟨s, hs, hst⟩ := hp.exists_mem_Ico zero_lt_one t ξ
    rw [hst]
    exact hz s (Set.Ico_subset_Icc_self hs)
  have hd : ∀ t, X t * (ψ t).2 + (c t - lam) * (ψ t).1 = 0 := by
    intro t
    have h1 : HasDerivAt (fun s => (ψ s).2) 0 t := by
      have e : (fun s => (ψ s).2) = fun _ => (0:ℝ) := funext hz'
      rw [e]
      exact hasDerivAt_const t 0
    exact (hw t).unique h1
  have h4 := hd x₀
  rw [hz' x₀, mul_zero, zero_add] at h4
  have h5 : c x₀ - lam = 0 := (mul_eq_zero.mp h4).resolve_right (hpos x₀).ne'
  exact hx₀ (le_antisymm (by linarith) (hc0 x₀))

/-- Converse transform for periodic solutions: the quotient is periodic. -/
theorem p334_untransform_per (X c : ℝ → ℝ) (hX : p334_CP X) (hc : p334_CP c) (lam μ : ℝ)
    (ψ u : ℝ → ℝ × ℝ)
    (hψ : p334_Sol (fun t => -X t) (fun t => -c t + lam) (fun _ => 0) ψ)
    (hψper : ∀ t, ψ (t + 1) = ψ t) (hpos : ∀ t, 0 < (ψ t).1)
    (hu : p334_Sol (fun t => -X t) (fun t => -c t + (lam + μ)) (fun _ => 0) u)
    (huper : ∀ t, u (t + 1) = u t) :
    ∃ v : ℝ → ℝ × ℝ, p334_CP (fun t => -(X t - 2 * (ψ t).2 / (ψ t).1)) ∧
      p334_Sol (fun t => -(X t - 2 * (ψ t).2 / (ψ t).1)) (fun _ => μ) (fun _ => 0) v ∧
      (∀ t, v (t + 1) = v t) ∧
      ∀ t, u t = ((ψ t).1 * (v t).1, (ψ t).2 * (v t).1 + (ψ t).1 * (v t).2) := by
  have hXt : p334_CP (fun t => -(X t - 2 * (ψ t).2 / (ψ t).1)) :=
    p334_CP_Xt X hX _ _ ψ hψ 1 one_pos (fun t => by rw [hψper t, one_smul]) hpos
  obtain ⟨v, hv, huv⟩ := p334_untransform X c hX hc lam μ ψ u hψ hpos hXt hu
  have hv1 : v 1 = v 0 := by
    have h1 := huv 1
    have h0 := huv 0
    have hu1 : u 1 = u 0 := by
      have h := huper 0
      rwa [zero_add] at h
    have hψ1 : ψ 1 = ψ 0 := by
      have h := hψper 0
      rwa [zero_add] at h
    rw [hu1, hψ1, h0] at h1
    have hp := (hpos 0).ne'
    have e1 : (ψ 0).1 * (v 0).1 = (ψ 0).1 * (v 1).1 := congrArg Prod.fst h1
    have e1' : (v 0).1 = (v 1).1 := mul_left_cancel₀ hp e1
    have e2 : (ψ 0).2 * (v 0).1 + (ψ 0).1 * (v 0).2
        = (ψ 0).2 * (v 1).1 + (ψ 0).1 * (v 1).2 := congrArg Prod.snd h1
    rw [e1'] at e2
    have e3 : (v 0).2 = (v 1).2 := mul_left_cancel₀ hp (add_left_cancel e2)
    exact Prod.ext e1'.symm e3.symm
  refine ⟨v, hXt, hv, fun t => ?_, huv⟩
  have h := p334_floq _ _ hXt (p334_CP_const μ) v hv 1 (by rw [one_smul]; exact hv1) t
  rwa [one_smul] at h

/-- Minimality: no periodic nonzero solution exists below the eigenvalue of a positive periodic
solution. -/
theorem p334_minimal (X c : ℝ → ℝ) (hX : p334_CP X) (hc : p334_CP c) (lam μ : ℝ)
    (ψ u : ℝ → ℝ × ℝ)
    (hψ : p334_Sol (fun t => -X t) (fun t => -c t + lam) (fun _ => 0) ψ)
    (hψper : ∀ t, ψ (t + 1) = ψ t) (hpos : ∀ t, 0 < (ψ t).1)
    (hu : p334_Sol (fun t => -X t) (fun t => -c t + μ) (fun _ => 0) u)
    (huper : ∀ t, u (t + 1) = u t) (hu0 : ∃ t, u t ≠ 0) : lam ≤ μ := by
  by_contra hcon
  have hlt : μ < lam := not_le.mp hcon
  have hu' : p334_Sol (fun t => -X t) (fun t => -c t + (lam + (μ - lam))) (fun _ => 0) u := by
    have e : (fun t => -c t + (lam + (μ - lam))) = fun t => -c t + μ := by
      funext t
      ring
    rw [e]
    exact hu
  obtain ⟨v, hXt, hv, hvp, huv⟩ :=
    p334_untransform_per X c hX hc lam (μ - lam) ψ u hψ hψper hpos hu' huper
  have hv0 := p334_kernel (fun t => -(X t - 2 * (ψ t).2 / (ψ t).1)) (fun _ => μ - lam) 1 one_pos
    (fun _ => by linarith) v hv hvp
  obtain ⟨t, ht⟩ := hu0
  apply ht
  rw [huv t, hv0 t]
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, Prod.mk_zero_zero]

/-- Simplicity: every periodic solution at the eigenvalue of a positive periodic solution is a
multiple of it. -/
theorem p334_simple (X c : ℝ → ℝ) (hX : p334_CP X) (hc : p334_CP c) (lam : ℝ)
    (ψ u : ℝ → ℝ × ℝ)
    (hψ : p334_Sol (fun t => -X t) (fun t => -c t + lam) (fun _ => 0) ψ)
    (hψper : ∀ t, ψ (t + 1) = ψ t) (hpos : ∀ t, 0 < (ψ t).1)
    (hu : p334_Sol (fun t => -X t) (fun t => -c t + lam) (fun _ => 0) u)
    (huper : ∀ t, u (t + 1) = u t) : ∃ a : ℝ, ∀ t, u t = a • ψ t := by
  have hu' : p334_Sol (fun t => -X t) (fun t => -c t + (lam + 0)) (fun _ => 0) u := by
    have e : (fun t => -c t + (lam + 0)) = fun t => -c t + lam := by
      funext t
      ring
    rw [e]
    exact hu
  obtain ⟨v, hXt, hv, hvp, huv⟩ :=
    p334_untransform_per X c hX hc lam 0 ψ u hψ hψper hpos hu' huper
  have hv1 : ∀ t, HasDerivAt (fun s => (v s).1) (v t).2 t := fun t => p334_fst (hv t)
  have h01 : (v 0).1 = (v 1).1 := by
    have h := hvp 0
    rw [zero_add] at h
    rw [h]
  obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_zero (f := fun s => (v s).1) zero_lt_one
    (continuous_iff_continuousAt.mpr (fun t => (hv1 t).continuousAt)).continuousOn h01
    (fun t _ => hv1 t)
  have hξ0 : (v ξ).2 = 0 := hξ
  have hconst : p334_Sol (fun t => -(X t - 2 * (ψ t).2 / (ψ t).1)) (fun _ => 0) (fun _ => 0)
      (fun _ => ((v ξ).1, 0)) := p334_const_sol _ _ (v ξ).1 (fun t => zero_mul _)
  have hveq := p334_uniq _ _ hXt (p334_CP_const 0) v _ hv hconst ξ (Prod.ext rfl hξ0)
  refine ⟨(v ξ).1, fun t => ?_⟩
  have hvt : v t = ((v ξ).1, 0) := congrFun hveq t
  rw [huv t, hvt]
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    ring
  · simp only [Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
    ring

/-- From an eigenfunction (one circle) to a periodic nonzero solution of the system. -/
theorem p334_of_eig (X c : Fin 1 → ℝ → ℝ) (μ : ℝ) (u : Fin 1 → ℝ → ℝ)
    (h : OMA.S_mo_361947.IsEigenfunction X c μ u) :
    p334_Sol (fun t => -X 0 t) (fun t => -c 0 t + μ) (fun _ => 0)
      (fun t => (u 0 t, deriv (u 0) t)) ∧
    (∀ t, (u 0 (t + 1), deriv (u 0) (t + 1)) = (u 0 t, deriv (u 0) t)) ∧
    ∃ t, u 0 t ≠ 0 := by
  obtain ⟨hs, hne, heq⟩ := h
  obtain ⟨hsm, hper⟩ := hs 0
  have hd := contDiff_infty_iff_deriv.mp hsm
  have hd2 := contDiff_infty_iff_deriv.mp hd.2
  have h1 : ∀ t, HasDerivAt (u 0) (deriv (u 0) t) t := fun t => (hd.1 t).hasDerivAt
  have h2 : ∀ t, HasDerivAt (deriv (u 0)) (deriv (deriv (u 0)) t) t :=
    fun t => (hd2.1 t).hasDerivAt
  refine ⟨fun t => ?_, fun t => ?_, ?_⟩
  · have h3 := (h1 t).prodMk (h2 t)
    have e : p334_field (fun t => -X 0 t) (fun t => -c 0 t + μ) (fun _ => 0) t
        (u 0 t, deriv (u 0) t) = (deriv (u 0) t, deriv (deriv (u 0)) t) := by
      have h4 := heq 0 t
      unfold OMA.S_mo_361947.ellipticOperator at h4
      ext
      · simp only [p334_field]
      · simp only [p334_field]
        linarith
    rw [e]
    exact h3
  · have hdp : deriv (u 0) (t + 1) = deriv (u 0) t := by
      have h5 : (fun s => u 0 (s + 1)) = u 0 := funext hper
      have h6 : deriv (fun s => u 0 (s + 1)) t = deriv (u 0) (t + 1) :=
        deriv_comp_add_const (u 0) 1 t
      rw [h5] at h6
      exact h6.symm
    rw [hper t, hdp]
  · by_contra hall
    apply hne
    funext i x
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    by_contra hx
    exact hall ⟨x, hx⟩

/-- From a periodic nonzero solution of the system to an eigenfunction (one circle). -/
theorem p334_to_eig (X c : Fin 1 → ℝ → ℝ) (hX : OMA.S_mo_361947.SmoothPeriodic X)
    (hc : OMA.S_mo_361947.SmoothPeriodic c) (lam : ℝ) (y : ℝ → ℝ × ℝ)
    (hy : p334_Sol (fun t => -X 0 t) (fun t => -c 0 t + lam) (fun _ => 0) y)
    (hper : ∀ t, y (t + 1) = y t) (hne : ∃ t, (y t).1 ≠ 0) :
    OMA.S_mo_361947.IsEigenfunction X c lam (fun _ t => (y t).1) := by
  have hu : ∀ t, HasDerivAt (fun s => (y s).1) (y t).2 t := fun t => p334_fst (hy t)
  have hw : ∀ t, HasDerivAt (fun s => (y s).2)
      (0 - -X 0 t * (y t).2 - (-c 0 t + lam) * (y t).1) t := fun t => p334_snd (hy t)
  have hBs : ContDiff ℝ ∞ (fun t => -X 0 t) := (hX 0).1.neg
  have hCs : ContDiff ℝ ∞ (fun t => -c 0 t + lam) := (hc 0).1.neg.add contDiff_const
  refine ⟨fun i => ⟨contDiff_infty.mpr (fun n =>
    (p334_smooth (fun t => -X 0 t) (fun t => -c 0 t + lam) (fun _ => 0) hBs hCs contDiff_const
      (fun s => (y s).1) (fun s => (y s).2) hu hw n).1), fun t => ?_⟩, ?_, fun i x => ?_⟩
  · show (y (t + 1)).1 = (y t).1
    rw [hper t]
  · obtain ⟨t, ht⟩ := hne
    intro h0
    apply ht
    exact congrFun (congrFun h0 0) t
  · have hdu : deriv (fun s => (y s).1) = fun s => (y s).2 := funext (fun t => (hu t).deriv)
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    show -deriv (deriv (fun s => (y s).1)) x + X 0 x * deriv (fun s => (y s).1) x
      + c 0 x * (y x).1 = lam * (y x).1
    rw [hdu, (hw x).deriv]
    ring

/-- The repaired statement for one circle. -/
theorem p334_main (X c : Fin 1 → ℝ → ℝ) (hX : OMA.S_mo_361947.SmoothPeriodic X)
    (hc : OMA.S_mo_361947.SmoothPeriodic c) (hc0 : ∀ i x, 0 ≤ c i x)
    (hcne : ∃ i x, c i x ≠ 0) :
    ∃ eigenvalue : ℝ, 0 < eigenvalue ∧
      OMA.S_mo_361947.IsPrincipalEigenvalue X c eigenvalue ∧
      ∃ u, OMA.S_mo_361947.IsEigenfunction X c eigenvalue u ∧ OMA.S_mo_361947.HasSign u ∧
        OMA.S_mo_361947.UniqueUpToScaling X c eigenvalue := by
  have hXcp : p334_CP (X 0) := ⟨(hX 0).1.continuous, (hX 0).2⟩
  have hccp : p334_CP (c 0) := ⟨(hc 0).1.continuous, (hc 0).2⟩
  obtain ⟨lam, ψ, hψ, hψper, hpos⟩ := p334_exists (X 0) (c 0) hXcp hccp (hc0 0)
  obtain ⟨i, x₀, hx₀⟩ := hcne
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hlam := p334_lam_pos (X 0) (c 0) hXcp (hc0 0) x₀ hx₀ lam ψ hψ hψper hpos
  have heig := p334_to_eig X c hX hc lam ψ hψ hψper ⟨0, (hpos 0).ne'⟩
  refine ⟨lam, hlam, ⟨⟨_, heig⟩, ?_⟩, _, heig, Or.inl (fun i x => (hpos x).le), ?_⟩
  · intro μ hμ
    obtain ⟨u, hu⟩ := hμ
    obtain ⟨husol, huper, hune⟩ := p334_of_eig X c μ u hu
    obtain ⟨t, ht⟩ := hune
    exact p334_minimal (X 0) (c 0) hXcp hccp lam μ ψ (fun t => (u 0 t, deriv (u 0) t)) hψ hψper
      hpos husol huper ⟨t, fun h0 => ht (congrArg Prod.fst h0)⟩
  · intro u v hu hv
    obtain ⟨husol, huper, hune⟩ := p334_of_eig X c lam u hu
    obtain ⟨hvsol, hvper, -⟩ := p334_of_eig X c lam v hv
    obtain ⟨a, ha⟩ := p334_simple (X 0) (c 0) hXcp hccp lam ψ
      (fun t => (u 0 t, deriv (u 0) t)) hψ hψper hpos husol huper
    obtain ⟨b, hb⟩ := p334_simple (X 0) (c 0) hXcp hccp lam ψ
      (fun t => (v 0 t, deriv (v 0) t)) hψ hψper hpos hvsol hvper
    have hua : ∀ x, u 0 x = a * (ψ x).1 := fun x => congrArg Prod.fst (ha x)
    have hvb : ∀ x, v 0 x = b * (ψ x).1 := fun x => congrArg Prod.fst (hb x)
    have ha0 : a ≠ 0 := by
      intro h0
      obtain ⟨t, ht⟩ := hune
      apply ht
      rw [hua t, h0, zero_mul]
    refine ⟨b / a, ?_⟩
    funext i x
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    show v 0 x = b / a * u 0 x
    rw [hua x, hvb x, ← mul_assoc, div_mul_cancel₀ b ha0]

end Mo361947Corrected

open scoped ContDiff in
open OMA.S_mo_361947 Mo361947Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_361947.main := by
  intro n X c hn hX hc hc0 hcne
  subst hn
  exact p334_main X c hX hc hc0 hcne
