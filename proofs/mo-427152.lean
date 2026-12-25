import OMAStatements.S_mo_427152

import Mathlib

/-!
# MathOverflow 427152, the true direction: for C < 0 the equation u″ + B u′ + C u = f on the circle is solvable

The paper argument is the one given by sassmama27 in issue 186057 (maximum principle for the periodic kernel,
then a fixed point of the period map). `p328_exists` states the existence of a smooth periodic solution for every
smooth periodic B, C, f with C < 0, with no hypothesis on the Poisson equation; `main` follows by ignoring its
hypothesis. The equation is treated as a first-order system for y = (u, u′) in ℝ × ℝ.
1. Global existence on ℝ for y′ = v(t, y) with v continuous, K-Lipschitz in y uniformly in t and v(t, 0) bounded
   (`p328_int_bound`, `p328_global_exists`, `p328_sol_exists`): the Banach fixed point theorem on bounded
   continuous functions, applied to y(t)/cosh(λt) with λ = K + 1 (contraction constant K/λ). Uniqueness is
   Mathlib's `ODE_solution_unique_univ` (`p328_sol_unique`); continuous periodic coefficients are bounded
   (`p328_bdd`, `p328_field_lip`).
2. Maximum principle (`p328_max`, `p328_kernel`): a periodic solution of the homogeneous equation is zero. At a
   positive global maximum u′ = 0 and u″ = −C u > 0, so by the second derivative test the point is
   also a local minimum; then u is constant near it and u″ = 0 there, a contradiction. The same for −u.
3. Shooting (`p328_sol_add`, `p328_sol_smul`, `p328_shoot`): the homogeneous solution H(a) with value a at 0 is
   linear in a; a ↦ H(a)(L) − a is an injective linear endomorphism of ℝ × ℝ by step 2, hence surjective. With ψ
   the solution of the full system with ψ(0) = 0, choose a with H(a)(L) − a = −ψ(L); then y = ψ + H(a) has
   y(L) = y(0).
4. Periodicity and smoothness (`p328_sol_shift`, `p328_sol_periodic`, `p328_smooth`): y(· + L) solves the same
   system, so y is periodic by uniqueness; u is Cⁿ for every n by induction.
-/

namespace Mo427152Corrected
open OMA.S_mo_427152
open scoped ContDiff

/-- Weighted bound for a primitive: if `‖F s‖ ≤ D cosh (lam s)` then
`‖∫₀ᵗ F‖ ≤ (D / lam) cosh (lam t)`. -/
theorem p328_int_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
theorem p328_global_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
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
        have h1 := p328_int_bound _ (K * ‖φ‖ + G) lam hlam (by positivity) (hbd φ) t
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
    have := p328_int_bound _ (K * dist φ ψ) lam hlam (by positivity) hb t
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
noncomputable def p328_field (B C f : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, f t - B t * p.2 - C t * p.1)

/-- `y = (u, u')` is a global solution of the first-order system. -/
def p328_Sol (B C f : ℝ → ℝ) (y : ℝ → ℝ × ℝ) : Prop :=
  ∀ t, HasDerivAt y (p328_field B C f t (y t)) t

theorem p328_fst {y : ℝ → ℝ × ℝ} {y' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt y y' t) :
    HasDerivAt (fun s => (y s).1) y'.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem p328_snd {y : ℝ → ℝ × ℝ} {y' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt y y' t) :
    HasDerivAt (fun s => (y s).2) y'.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

/-- A continuous periodic function is bounded. -/
theorem p328_bdd (g : ℝ → ℝ) (L : ℝ) (hL : 0 < L) (hg : Continuous g)
    (hp : Function.Periodic g L) : ∃ M, ∀ t, |g t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := L)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨M, fun t => ?_⟩
  obtain ⟨s, hs, hst⟩ := hp.exists_mem_Ico₀ hL t
  rw [hst]
  have := hM s (Set.Ico_subset_Icc_self hs)
  rwa [Real.norm_eq_abs] at this

/-- The field is Lipschitz in the state, uniformly in time. -/
theorem p328_field_lip (B C f : ℝ → ℝ) (Mb Mc : ℝ) (hB : ∀ t, |B t| ≤ Mb)
    (hC : ∀ t, |C t| ≤ Mc) (t : ℝ) (p q : ℝ × ℝ) :
    ‖p328_field B C f t p - p328_field B C f t q‖ ≤ (1 + Mb + Mc) * ‖p - q‖ := by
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
theorem p328_sol_exists (B C f : ℝ → ℝ) (Mb Mc Mf : ℝ) (hBc : Continuous B)
    (hCc : Continuous C) (hfc : Continuous f) (hB : ∀ t, |B t| ≤ Mb) (hC : ∀ t, |C t| ≤ Mc)
    (hf : ∀ t, |f t| ≤ Mf) (x₀ : ℝ × ℝ) :
    ∃ y : ℝ → ℝ × ℝ, y 0 = x₀ ∧ p328_Sol B C f y := by
  have hMb : 0 ≤ Mb := (abs_nonneg _).trans (hB 0)
  have hMc : 0 ≤ Mc := (abs_nonneg _).trans (hC 0)
  refine p328_global_exists (p328_field B C f) (1 + Mb + Mc) Mf (by positivity) ?_
    (p328_field_lip B C f Mb Mc hB hC) ?_ x₀
  · show Continuous (fun z : ℝ × (ℝ × ℝ) => (z.2.2, f z.1 - B z.1 * z.2.2 - C z.1 * z.2.1))
    exact (continuous_snd.snd).prodMk
      (((hfc.comp continuous_fst).sub ((hBc.comp continuous_fst).mul continuous_snd.snd)).sub
        ((hCc.comp continuous_fst).mul continuous_snd.fst))
  · intro t
    have e : p328_field B C f t 0 = (0, f t) := by
      simp only [p328_field, Prod.snd_zero, Prod.fst_zero, mul_zero, sub_zero]
    rw [e, Prod.norm_def]
    refine max_le ?_ ?_
    · rw [norm_zero]
      exact (abs_nonneg _).trans (hf t)
    · rw [Real.norm_eq_abs]
      exact hf t

/-- Uniqueness of global solutions with the same value at `0`. -/
theorem p328_sol_unique (B C f : ℝ → ℝ) (Mb Mc : ℝ) (hB : ∀ t, |B t| ≤ Mb)
    (hC : ∀ t, |C t| ≤ Mc) (y₁ y₂ : ℝ → ℝ × ℝ) (h₁ : p328_Sol B C f y₁)
    (h₂ : p328_Sol B C f y₂) (h0 : y₁ 0 = y₂ 0) : y₁ = y₂ := by
  have hMb : 0 ≤ Mb := (abs_nonneg _).trans (hB 0)
  have hMc : 0 ≤ Mc := (abs_nonneg _).trans (hC 0)
  obtain ⟨K, hK⟩ : ∃ K : NNReal, (K : ℝ) = 1 + Mb + Mc := ⟨⟨1 + Mb + Mc, by positivity⟩, rfl⟩
  have hv : ∀ t, LipschitzOnWith K (p328_field B C f t) Set.univ := fun t =>
    lipschitzOnWith_univ.mpr (LipschitzWith.of_dist_le_mul (fun p q => by
      rw [dist_eq_norm, dist_eq_norm, hK]
      exact p328_field_lip B C f Mb Mc hB hC t p q))
  exact ODE_solution_unique_univ (v := p328_field B C f) (s := fun _ => Set.univ) (t₀ := 0) hv
    (fun t => ⟨h₁ t, Set.mem_univ _⟩) (fun t => ⟨h₂ t, Set.mem_univ _⟩) h0

/-- Superposition: sums of solutions. -/
theorem p328_sol_add (B C f g : ℝ → ℝ) (y₁ y₂ : ℝ → ℝ × ℝ) (h₁ : p328_Sol B C f y₁)
    (h₂ : p328_Sol B C g y₂) :
    p328_Sol B C (fun t => f t + g t) (fun t => y₁ t + y₂ t) := by
  intro t
  have h := (h₁ t).add (h₂ t)
  have e : p328_field B C f t (y₁ t) + p328_field B C g t (y₂ t)
      = p328_field B C (fun t => f t + g t) t (y₁ t + y₂ t) := by
    ext
    · simp only [p328_field, Prod.fst_add, Prod.snd_add]
    · simp only [p328_field, Prod.snd_add, Prod.fst_add]
      ring
  rw [e] at h
  exact h

/-- Superposition: multiples of homogeneous solutions. -/
theorem p328_sol_smul (B C : ℝ → ℝ) (c : ℝ) (y : ℝ → ℝ × ℝ)
    (h : p328_Sol B C (fun _ => 0) y) : p328_Sol B C (fun _ => 0) (fun t => c • y t) := by
  intro t
  have h1 := (h t).const_smul c
  have e : c • p328_field B C (fun _ => 0) t (y t)
      = p328_field B C (fun _ => 0) t (c • y t) := by
    ext
    · simp only [p328_field, Prod.smul_fst, Prod.smul_snd]
    · simp only [p328_field, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      ring
  rw [e] at h1
  exact h1

/-- The shift by a period of a solution is a solution. -/
theorem p328_sol_shift (B C f : ℝ → ℝ) (L : ℝ) (hB : Function.Periodic B L)
    (hC : Function.Periodic C L) (hf : Function.Periodic f L) (y : ℝ → ℝ × ℝ)
    (h : p328_Sol B C f y) : p328_Sol B C f (fun t => y (t + L)) := by
  intro t
  have h1 := HasDerivAt.comp_add_const t L (h (t + L))
  have e : p328_field B C f (t + L) (y (t + L)) = p328_field B C f t (y (t + L)) := by
    simp only [p328_field, hB t, hC t, hf t]
  rw [e] at h1
  exact h1

/-- A solution that returns to its initial value after one period is periodic. -/
theorem p328_sol_periodic (B C f : ℝ → ℝ) (L Mb Mc : ℝ) (hBp : Function.Periodic B L)
    (hCp : Function.Periodic C L) (hfp : Function.Periodic f L) (hB : ∀ t, |B t| ≤ Mb)
    (hC : ∀ t, |C t| ≤ Mc) (y : ℝ → ℝ × ℝ) (h : p328_Sol B C f y) (hL : y L = y 0) :
    ∀ t, y (t + L) = y t := by
  have := p328_sol_unique B C f Mb Mc hB hC (fun t => y (t + L)) y
    (p328_sol_shift B C f L hBp hCp hfp y h) h (by rw [zero_add]; exact hL)
  intro t
  exact congrFun this t

/-- Maximum principle: a periodic solution of the homogeneous equation with `C < 0` has no
positive value. -/
theorem p328_max (B C : ℝ → ℝ) (L : ℝ) (hL : 0 < L) (hC : ∀ t, C t < 0) (u w : ℝ → ℝ)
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
theorem p328_kernel (B C : ℝ → ℝ) (L : ℝ) (hL : 0 < L) (hC : ∀ t, C t < 0) (y : ℝ → ℝ × ℝ)
    (h : p328_Sol B C (fun _ => 0) y) (hp : ∀ t, y (t + L) = y t) : ∀ t, y t = 0 := by
  have hu : ∀ t, HasDerivAt (fun s => (y s).1) (y t).2 t := fun t => p328_fst (h t)
  have hw : ∀ t, HasDerivAt (fun s => (y s).2) (-(B t * (y t).2) - C t * (y t).1) t := by
    intro t
    have h1 := p328_snd (h t)
    have e : (p328_field B C (fun _ => 0) t (y t)).2 = -(B t * (y t).2) - C t * (y t).1 := by
      simp only [p328_field]
      ring
    rw [e] at h1
    exact h1
  have h1 := p328_max B C L hL hC (fun s => (y s).1) (fun s => (y s).2) hu hw
    (fun t => by show (y (t + L)).1 = (y t).1; rw [hp t])
  have h2 := p328_max B C L hL hC (fun s => -(y s).1) (fun s => -(y s).2)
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

/-- Shooting: there is a periodic solution of the first-order system. -/
theorem p328_shoot (B C f : ℝ → ℝ) (L Mb Mc Mf : ℝ) (hL : 0 < L)
    (hBc : Continuous B) (hCc : Continuous C) (hfc : Continuous f)
    (hBp : Function.Periodic B L) (hCp : Function.Periodic C L) (hfp : Function.Periodic f L)
    (hB : ∀ t, |B t| ≤ Mb) (hC : ∀ t, |C t| ≤ Mc) (hf : ∀ t, |f t| ≤ Mf)
    (hCneg : ∀ t, C t < 0) :
    ∃ y : ℝ → ℝ × ℝ, p328_Sol B C f y ∧ ∀ t, y (t + L) = y t := by
  have hex0 : ∀ x : ℝ × ℝ, ∃ y : ℝ → ℝ × ℝ, y 0 = x ∧ p328_Sol B C (fun _ => 0) y :=
    fun x => p328_sol_exists B C (fun _ => 0) Mb Mc 0 hBc hCc continuous_const hB hC
      (fun _ => (abs_zero (α := ℝ)).le) x
  choose H hH0 hHs using hex0
  have hadd : ∀ a b : ℝ × ℝ, H (a + b) = fun t => H a t + H b t := by
    intro a b
    refine p328_sol_unique B C (fun _ => 0) Mb Mc hB hC _ _ (hHs _) ?_
      (by rw [hH0, hH0, hH0])
    have h1 := p328_sol_add B C (fun _ => 0) (fun _ => 0) (H a) (H b) (hHs a) (hHs b)
    have e : (fun t : ℝ => (fun _ : ℝ => (0:ℝ)) t + (fun _ : ℝ => (0:ℝ)) t)
        = fun _ => (0:ℝ) := by
      funext t
      exact add_zero (0:ℝ)
    rw [e] at h1
    exact h1
  have hsmul : ∀ (c : ℝ) (a : ℝ × ℝ), H (c • a) = fun t => c • H a t := by
    intro c a
    exact p328_sol_unique B C (fun _ => 0) Mb Mc hB hC _ _ (hHs _)
      (p328_sol_smul B C c (H a) (hHs a)) (by rw [hH0, hH0])
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun a => H a L - a
      map_add' := fun a b => by
        have e : H (a + b) L = H a L + H b L := congrFun (hadd a b) L
        show H (a + b) L - (a + b) = (H a L - a) + (H b L - b)
        rw [e]
        abel
      map_smul' := fun c a => by
        have e : H (c • a) L = c • H a L := congrFun (hsmul c a) L
        show H (c • a) L - c • a = c • (H a L - a)
        rw [e, smul_sub] }
  have hT : ∀ a, T a = H a L - a := fun a => rfl
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    rw [hT] at ha
    have haL : H a L = H a 0 := by
      rw [hH0]
      exact sub_eq_zero.mp ha
    have hper := p328_sol_periodic B C (fun _ => 0) L Mb Mc hBp hCp (fun _ => rfl) hB hC
      (H a) (hHs a) haL
    have h0 := p328_kernel B C L hL hCneg (H a) (hHs a) hper 0
    rw [hH0] at h0
    exact h0
  have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨ψ, hψ0, hψs⟩ := p328_sol_exists B C f Mb Mc Mf hBc hCc hfc hB hC hf 0
  obtain ⟨a, ha⟩ := hsurj (-ψ L)
  rw [hT] at ha
  have hsol : p328_Sol B C f (fun t => ψ t + H a t) := by
    have h1 := p328_sol_add B C f (fun _ => 0) ψ (H a) hψs (hHs a)
    have e : (fun t : ℝ => f t + (fun _ : ℝ => (0:ℝ)) t) = f := by
      funext t
      exact add_zero (f t)
    rw [e] at h1
    exact h1
  refine ⟨_, hsol, p328_sol_periodic B C f L Mb Mc hBp hCp hfp hB hC _ hsol ?_⟩
  show ψ L + H a L = ψ 0 + H a 0
  have h3 : H a L = -ψ L + a := sub_eq_iff_eq_add.mp ha
  rw [hψ0, hH0, zero_add, h3]
  abel

/-- Bootstrap: a solution with smooth coefficients is smooth. -/
theorem p328_smooth (B C f : ℝ → ℝ) (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C)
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

/-- For `C < 0` the equation `u'' + B u' + C u = f` on the circle `ℝ / Lℤ` has a smooth periodic
solution for every smooth periodic right-hand side `f`. -/
theorem p328_exists (L : ℝ) (hL : 0 < L) (B C f : ℝ → ℝ)
    (hB : OMA.S_mo_427152.CircleSmooth L B) (hC : OMA.S_mo_427152.CircleSmooth L C)
    (hf : OMA.S_mo_427152.CircleSmooth L f) (hneg : ∀ x, C x < 0) :
    ∃ u, OMA.S_mo_427152.CircleSmooth L u ∧
      ∀ x, deriv (deriv u) x + B x * deriv u x + C x * u x = f x := by
  obtain ⟨hBs, hBp⟩ := hB
  obtain ⟨hCs, hCp⟩ := hC
  obtain ⟨hfs, hfp⟩ := hf
  obtain ⟨Mb, hMb⟩ := p328_bdd B L hL hBs.continuous hBp
  obtain ⟨Mc, hMc⟩ := p328_bdd C L hL hCs.continuous hCp
  obtain ⟨Mf, hMf⟩ := p328_bdd f L hL hfs.continuous hfp
  obtain ⟨y, hy, hper⟩ := p328_shoot B C f L Mb Mc Mf hL hBs.continuous hCs.continuous
    hfs.continuous hBp hCp hfp hMb hMc hMf hneg
  have hu : ∀ t, HasDerivAt (fun s => (y s).1) (y t).2 t := fun t => p328_fst (hy t)
  have hw : ∀ t, HasDerivAt (fun s => (y s).2) (f t - B t * (y t).2 - C t * (y t).1) t :=
    fun t => p328_snd (hy t)
  refine ⟨fun s => (y s).1, ⟨contDiff_infty.mpr (fun n =>
    (p328_smooth B C f hBs hCs hfs _ _ hu hw n).1), fun t => ?_⟩, fun x => ?_⟩
  · show (y (t + L)).1 = (y t).1
    rw [hper t]
  · have hdu : deriv (fun s => (y s).1) = fun s => (y s).2 := funext (fun t => (hu t).deriv)
    rw [hdu, (hw x).deriv]
    ring

end Mo427152Corrected

open scoped ContDiff in
open OMA.S_mo_427152 Mo427152Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_427152.main := by
  intro L hL B C f hB hC hf hneg _
  exact p328_exists L hL B C f hB hC hf hneg
