import OMAStatements.S_mo_361983

import Mathlib

/-!
# MathOverflow 361983 with the usual order: the number of interior zeros is the number of lower eigenvalues

V is replaced by the bounded continuous function W(x) = V(max 0 (min x 1)) (`p335_clamp`), which agrees with V on
[0, 1]. For each λ the Prüfer angle θ_λ is the global solution of θ′ = cos²θ + ((λ − W)/c) sin²θ, θ(0) = 0
(`p335_f`, `p335_exists`; existence by a weighted Banach fixed point, `p335_global_exists`).
1. With r = exp(∫ (1 − q) sin θ cos θ), the function r sin θ solves the linear equation (`p335_amp`); by a
   uniqueness argument on [0, 1] (`p335_uniq`) every eigenfunction is a nonzero multiple of r sin θ there
   (`p335_eig_angle`), and r sin θ is an eigenfunction whenever sin θ_λ(1) = 0 (`p335_angle_eig`).
2. After a point with sin θ = 0 the angle grows at least linearly, so each level kπ is crossed once and upward
   (`p335_cross`, `p335_upper`, `p335_point`); θ_λ(1) < π for λ below the potential (`p335_low`).
3. θ_λ(1) is strictly increasing in λ (`p335_le`, `p335_lt`) and continuous (`p335_gron`, `p335_cont`).
4. Counting: θ_E maps the interior zeros of an eigenfunction for E bijectively onto
   T = {y : 0 < y < θ_E(1), sin y = 0} (`p335_nodes`), and λ ↦ θ_λ(1) maps the eigenvalues below E bijectively
   onto the same set (`p335_lower`, intermediate value theorem). Hence the two cardinalities agree, and the set of
   zeros is finite when the set of lower eigenvalues is (`p335_main`).
-/

namespace Mo361983Corrected
open OMA.S_mo_361983

/-- Weighted bound for a primitive: if `‖F s‖ ≤ D cosh (lam s)` then
`‖∫₀ᵗ F‖ ≤ (D / lam) cosh (lam t)`. -/
theorem p335_int_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
theorem p335_global_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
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
        have h1 := p335_int_bound _ (K * ‖φ‖ + G) lam hlam (by positivity) (hbd φ) t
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
    have := p335_int_bound _ (K * dist φ ψ) lam hlam (by positivity) hb t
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

/-- Right-hand side of the Pruefer angle equation `θ' = cos² θ + q sin² θ`. -/
noncomputable def p335_f (q : ℝ → ℝ) (x t : ℝ) : ℝ :=
  Real.cos t ^ 2 + q x * Real.sin t ^ 2

theorem p335_f_eq (q : ℝ → ℝ) (x t : ℝ) :
    p335_f q x t = 1 + (q x - 1) * Real.sin t ^ 2 := by
  unfold p335_f
  have h := Real.sin_sq_add_cos_sq t
  linear_combination h

/-- The field is Lipschitz in the angle. -/
theorem p335_f_lip (q : ℝ → ℝ) (x Q : ℝ) (hQ : |q x| ≤ Q) (a b : ℝ) :
    |p335_f q x a - p335_f q x b| ≤ 2 * (1 + Q) * |a - b| := by
  have e : p335_f q x a - p335_f q x b
      = (q x - 1) * ((Real.sin a - Real.sin b) * (Real.sin a + Real.sin b)) := by
    rw [p335_f_eq, p335_f_eq]
    ring
  rw [e, abs_mul, abs_mul]
  have h1 : |q x - 1| ≤ 1 + Q := by
    have h := abs_add_le (q x) (-1)
    rw [abs_neg, abs_one, ← sub_eq_add_neg] at h
    linarith
  have h2 := Real.abs_sin_sub_sin_le a b
  have h3 : |Real.sin a + Real.sin b| ≤ 2 := by
    have h := abs_add_le (Real.sin a) (Real.sin b)
    have ha := Real.abs_sin_le_one a
    have hb := Real.abs_sin_le_one b
    linarith
  have h4 : |Real.sin a - Real.sin b| * |Real.sin a + Real.sin b| ≤ |a - b| * 2 :=
    mul_le_mul h2 h3 (abs_nonneg _) (abs_nonneg _)
  have h5 : 0 ≤ 1 + Q := (abs_nonneg _).trans h1
  calc |q x - 1| * (|Real.sin a - Real.sin b| * |Real.sin a + Real.sin b|)
      ≤ (1 + Q) * (|a - b| * 2) :=
        mul_le_mul h1 h4 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h5
    _ = 2 * (1 + Q) * |a - b| := by ring

/-- L1: global existence of the Pruefer angle with `θ 0 = 0` for a bounded continuous `q`. -/
theorem p335_exists (q : ℝ → ℝ) (Q : ℝ) (hq : Continuous q) (hQ : ∀ x, |q x| ≤ Q) :
    ∃ θ : ℝ → ℝ, θ 0 = 0 ∧ ∀ x, HasDerivAt θ (p335_f q x (θ x)) x := by
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ 0)
  refine p335_global_exists (fun x t => p335_f q x t) (2 * (1 + Q)) 1 (by positivity) ?_ ?_ ?_ 0
  · show Continuous (fun z : ℝ × ℝ => Real.cos z.2 ^ 2 + q z.1 * Real.sin z.2 ^ 2)
    exact ((Real.continuous_cos.comp continuous_snd).pow 2).add
      ((hq.comp continuous_fst).mul ((Real.continuous_sin.comp continuous_snd).pow 2))
  · intro t x y
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact p335_f_lip q t Q (hQ t) x y
  · intro t
    have e : p335_f q t 0 = 1 := by
      unfold p335_f
      rw [Real.cos_zero, Real.sin_zero]
      ring
    rw [e, norm_one]

/-- L2: after a point where `sin θ = 0` the angle grows at least linearly (levels `kπ` are
crossed upward, once). -/
theorem p335_cross (q : ℝ → ℝ) (Q : ℝ) (θ : ℝ → ℝ)
    (hθ : ∀ x, HasDerivAt θ (p335_f q x (θ x)) x)
    (hQ : ∀ x ∈ Set.Icc (0:ℝ) 1, |q x| ≤ Q) (x₀ : ℝ) (hx₀ : 0 ≤ x₀)
    (hs : Real.sin (θ x₀) = 0) (x : ℝ) (hx : x ∈ Set.Icc x₀ 1) :
    θ x₀ + 1 / (2 * (Q + 1)) * (x - x₀) ≤ θ x := by
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ 0 ⟨le_refl _, zero_le_one⟩)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (2 * (Q + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 / 2 := by
    rw [hη, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hηQ : (Q + 1) * η = 1 / 2 := by
    rw [hη]
    field_simp
  rw [← hη]
  have hc : Continuous θ := continuous_iff_continuousAt.mpr (fun t => (hθ t).continuousAt)
  refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun t => θ x₀ + η * (t - x₀))
    (f' := fun _ => η) (B := θ) (B' := fun t => p335_f q t (θ t)) (a := x₀) (b := 1)
    ?_ ?_ ?_ hc.continuousOn (fun t _ => (hθ t).hasDerivWithinAt) ?_ hx
  · exact (continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  · intro t _
    have h := (((hasDerivAt_id t).sub_const x₀).const_mul η).const_add (θ x₀)
    rw [mul_one] at h
    exact h.hasDerivWithinAt
  · show θ x₀ + η * (x₀ - x₀) ≤ θ x₀
    rw [sub_self, mul_zero, add_zero]
  · intro t ht htouch
    show η < p335_f q t (θ t)
    have htouch' : θ t = θ x₀ + η * (t - x₀) := htouch.symm
    have hq := hQ t ⟨hx₀.trans ht.1, ht.2.le⟩
    have hd0 : 0 ≤ η * (t - x₀) := mul_nonneg hη0.le (sub_nonneg.mpr ht.1)
    have hd1 : η * (t - x₀) ≤ η := by
      have h1 : t - x₀ ≤ 1 := by linarith [ht.2]
      nlinarith
    have hsin : Real.sin (θ t) ^ 2 ≤ η ^ 2 := by
      rw [htouch', Real.sin_add, hs, zero_mul, zero_add, mul_pow]
      have h1 := Real.sin_sq_le_sq (x := η * (t - x₀))
      have h2 : Real.cos (θ x₀) ^ 2 ≤ 1 := Real.cos_sq_le_one _
      have h3 : (η * (t - x₀)) ^ 2 ≤ η ^ 2 := by nlinarith
      have h4 := sq_nonneg (Real.sin (η * (t - x₀)))
      nlinarith
    rw [p335_f_eq]
    have h5 : 0 ≤ q t - 1 + (Q + 1) := by
      have h := (abs_le.mp hq).1
      linarith
    have h6 := mul_nonneg h5 (sq_nonneg (Real.sin (θ t)))
    have h7 := mul_nonneg (by linarith : (0:ℝ) ≤ Q + 1) (sub_nonneg.mpr hsin)
    have h8 : (Q + 1) * η ^ 2 = η / 2 := by
      rw [pow_two, ← mul_assoc, hηQ]
      ring
    nlinarith

/-- L2u: the angle starting at `0` is at most `(Q + 2) x` on `[0, 1]`. -/
theorem p335_upper (q : ℝ → ℝ) (Q : ℝ) (θ : ℝ → ℝ)
    (hθ : ∀ x, HasDerivAt θ (p335_f q x (θ x)) x) (h0 : θ 0 = 0)
    (hQ : ∀ x ∈ Set.Icc (0:ℝ) 1, |q x| ≤ Q) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    θ x ≤ (Q + 2) * x := by
  have hc : Continuous θ := continuous_iff_continuousAt.mpr (fun t => (hθ t).continuousAt)
  refine image_le_of_deriv_right_lt_deriv_boundary' (f := θ) (f' := fun t => p335_f q t (θ t))
    (B := fun t => (Q + 2) * t) (B' := fun _ => Q + 2) (a := 0) (b := 1) hc.continuousOn
    (fun t _ => (hθ t).hasDerivWithinAt) ?_ ?_ ?_ ?_ hx
  · show θ 0 ≤ (Q + 2) * 0
    rw [h0, mul_zero]
  · exact (continuous_const.mul continuous_id).continuousOn
  · intro t _
    have h := (hasDerivAt_id t).const_mul (Q + 2)
    rw [mul_one] at h
    exact h.hasDerivWithinAt
  · intro t ht _
    show p335_f q t (θ t) < Q + 2
    have hq := hQ t ⟨ht.1, ht.2.le⟩
    rw [p335_f_eq]
    have h1 : 0 ≤ Q - (q t - 1) := by
      have h := (abs_le.mp hq).2
      linarith
    have h2 : Real.sin (θ t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have h3 := sq_nonneg (Real.sin (θ t))
    have hQ0 : 0 ≤ Q := (abs_nonneg _).trans hq
    nlinarith [mul_nonneg h1 h3, mul_nonneg hQ0 (sub_nonneg.mpr h2)]

/-- L2b: there is an interior point where the angle lies strictly between `0` and `π`. -/
theorem p335_point (q : ℝ → ℝ) (Q : ℝ) (θ : ℝ → ℝ)
    (hθ : ∀ x, HasDerivAt θ (p335_f q x (θ x)) x) (h0 : θ 0 = 0)
    (hQ : ∀ x ∈ Set.Icc (0:ℝ) 1, |q x| ≤ Q) :
    ∃ x ∈ Set.Ioo (0:ℝ) 1, 0 < θ x ∧ θ x < Real.pi := by
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ 0 ⟨le_refl _, zero_le_one⟩)
  have hx0 : (0:ℝ) < 1 / (Q + 2) := by positivity
  have hx1 : 1 / (Q + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  refine ⟨1 / (Q + 2), ⟨hx0, hx1⟩, ?_, ?_⟩
  · have h := p335_cross q Q θ hθ hQ 0 (le_refl _) (by rw [h0, Real.sin_zero]) (1 / (Q + 2))
      ⟨hx0.le, hx1.le⟩
    rw [h0, zero_add, sub_zero] at h
    have h2 : 0 < 1 / (2 * (Q + 1)) * (1 / (Q + 2)) := by positivity
    linarith
  · have h := p335_upper q Q θ hθ h0 hQ (1 / (Q + 2)) ⟨hx0.le, hx1.le⟩
    have e : (Q + 2) * (1 / (Q + 2)) = 1 := by
      field_simp
    rw [e] at h
    have h3 := Real.two_le_pi
    linarith

/-- L2': if `q ≤ 0` on `[0, 1]` then the angle stays below `π` at `1`. -/
theorem p335_low (q : ℝ → ℝ) (θ : ℝ → ℝ)
    (hθ : ∀ x, HasDerivAt θ (p335_f q x (θ x)) x) (h0 : θ 0 = 0)
    (hq : ∀ x ∈ Set.Icc (0:ℝ) 1, q x ≤ 0) : θ 1 < Real.pi := by
  have hc : Continuous θ := continuous_iff_continuousAt.mpr (fun t => (hθ t).continuousAt)
  have h3 := Real.two_le_pi
  have key : θ 1 ≤ Real.pi / 2 + 1 / 2 * 1 := by
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := θ)
      (f' := fun t => p335_f q t (θ t)) (B := fun t => Real.pi / 2 + 1 / 2 * t)
      (B' := fun _ => 1 / 2) (a := 0) (b := 1) hc.continuousOn
      (fun t _ => (hθ t).hasDerivWithinAt) ?_ ?_ ?_ ?_ ⟨zero_le_one, le_refl _⟩
    · show θ 0 ≤ Real.pi / 2 + 1 / 2 * 0
      rw [h0]
      linarith
    · exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    · intro t _
      have h := ((hasDerivAt_id t).const_mul (1 / 2 : ℝ)).const_add (Real.pi / 2)
      rw [mul_one] at h
      exact h.hasDerivWithinAt
    · intro t ht htouch
      show p335_f q t (θ t) < 1 / 2
      have htouch' : θ t = Real.pi / 2 + 1 / 2 * t := htouch
      have hq' := hq t ⟨ht.1, ht.2.le⟩
      unfold p335_f
      have hcos : Real.cos (θ t) ^ 2 ≤ 1 / 4 := by
        rw [htouch', Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul,
          zero_sub, neg_sq]
        have h1 := Real.sin_sq_le_sq (x := 1 / 2 * t)
        have h2 : (1 / 2 * t) ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
        linarith
      have h2 := mul_nonneg (neg_nonneg.mpr hq') (sq_nonneg (Real.sin (θ t)))
      nlinarith
  linarith

/-- L3: weak comparison of two angles with `q₁ ≤ q₂` on `[0, 1]`. -/
theorem p335_le (q₁ q₂ : ℝ → ℝ) (Q : ℝ) (θ₁ θ₂ : ℝ → ℝ)
    (h₁ : ∀ x, HasDerivAt θ₁ (p335_f q₁ x (θ₁ x)) x)
    (h₂ : ∀ x, HasDerivAt θ₂ (p335_f q₂ x (θ₂ x)) x)
    (h0 : θ₁ 0 ≤ θ₂ 0) (hq : ∀ x ∈ Set.Icc (0:ℝ) 1, q₁ x ≤ q₂ x)
    (hQ : ∀ x ∈ Set.Icc (0:ℝ) 1, |q₁ x| ≤ Q) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    θ₁ x ≤ θ₂ x := by
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ 0 ⟨le_refl _, zero_le_one⟩)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * (1 + Q) + 1 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hc₁ : Continuous θ₁ := continuous_iff_continuousAt.mpr (fun t => (h₁ t).continuousAt)
  have hc₂ : Continuous θ₂ := continuous_iff_continuousAt.mpr (fun t => (h₂ t).continuousAt)
  have hexp : ∀ t, HasDerivAt (fun s => Real.exp (K * s)) (K * Real.exp (K * t)) t := by
    intro t
    have h := (Real.hasDerivAt_exp (K * t)).comp t ((hasDerivAt_id t).const_mul K)
    rw [mul_one, mul_comm] at h
    exact h
  have key : ∀ ε : ℝ, 0 < ε → θ₁ x ≤ θ₂ x + ε * Real.exp (K * x) := by
    intro ε hε
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := θ₁)
      (f' := fun t => p335_f q₁ t (θ₁ t)) (B := fun t => θ₂ t + ε * Real.exp (K * t))
      (B' := fun t => p335_f q₂ t (θ₂ t) + ε * (K * Real.exp (K * t))) (a := 0) (b := 1)
      hc₁.continuousOn (fun t _ => (h₁ t).hasDerivWithinAt) ?_ ?_ ?_ ?_ hx
    · show θ₁ 0 ≤ θ₂ 0 + ε * Real.exp (K * 0)
      rw [mul_zero, Real.exp_zero, mul_one]
      linarith
    · exact (hc₂.add (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
    · intro t _
      exact ((h₂ t).add ((hexp t).const_mul ε)).hasDerivWithinAt
    · intro t ht htouch
      show p335_f q₁ t (θ₁ t) < p335_f q₂ t (θ₂ t) + ε * (K * Real.exp (K * t))
      have htouch' : θ₁ t = θ₂ t + ε * Real.exp (K * t) := htouch
      have ht01 : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1, ht.2.le⟩
      have hl := p335_f_lip q₁ t Q (hQ t ht01) (θ₁ t) (θ₂ t)
      have he : 0 < ε * Real.exp (K * t) := mul_pos hε (Real.exp_pos _)
      have e1 : θ₁ t - θ₂ t = ε * Real.exp (K * t) := by
        rw [htouch']
        ring
      rw [e1, abs_of_pos he] at hl
      have hl' := (le_abs_self _).trans hl
      have hm : p335_f q₁ t (θ₂ t) ≤ p335_f q₂ t (θ₂ t) := by
        unfold p335_f
        have h := mul_le_mul_of_nonneg_right (hq t ht01) (sq_nonneg (Real.sin (θ₂ t)))
        linarith
      have hfin : ε * (K * Real.exp (K * t))
          = 2 * (1 + Q) * (ε * Real.exp (K * t)) + ε * Real.exp (K * t) := by
        rw [hK]
        ring
      linarith
  by_contra hcon
  rw [not_le] at hcon
  have hg : 0 < θ₁ x - θ₂ x := sub_pos.mpr hcon
  have hpos : 0 < Real.exp K := Real.exp_pos _
  have h := key ((θ₁ x - θ₂ x) / (2 * Real.exp K)) (div_pos hg (by positivity))
  have hle : Real.exp (K * x) ≤ Real.exp K :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hK0 (sub_nonneg.mpr hx.2)])
  have h2 : (θ₁ x - θ₂ x) / (2 * Real.exp K) * Real.exp (K * x) ≤ (θ₁ x - θ₂ x) / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hle hg.le]
  linarith

/-- L4: strict comparison at `1` when `q₁ + d ≤ q₂` with `d > 0`. -/
theorem p335_lt (q₁ q₂ : ℝ → ℝ) (Q d : ℝ) (θ₁ θ₂ : ℝ → ℝ)
    (h₁ : ∀ x, HasDerivAt θ₁ (p335_f q₁ x (θ₁ x)) x)
    (h₂ : ∀ x, HasDerivAt θ₂ (p335_f q₂ x (θ₂ x)) x)
    (h01 : θ₁ 0 = 0) (h02 : θ₂ 0 = 0) (hd : 0 < d)
    (hq : ∀ x ∈ Set.Icc (0:ℝ) 1, q₁ x + d ≤ q₂ x)
    (hQ₁ : ∀ x ∈ Set.Icc (0:ℝ) 1, |q₁ x| ≤ Q) (hQ₂ : ∀ x ∈ Set.Icc (0:ℝ) 1, |q₂ x| ≤ Q) :
    θ₁ 1 < θ₂ 1 := by
  by_contra hcon
  rw [not_lt] at hcon
  have hle : ∀ x ∈ Set.Icc (0:ℝ) 1, θ₁ x ≤ θ₂ x := fun x hx =>
    p335_le q₁ q₂ Q θ₁ θ₂ h₁ h₂ (by rw [h01, h02]) (fun t ht => by linarith [hq t ht]) hQ₁ x hx
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * (1 + Q) := ⟨_, rfl⟩
  have hexp : ∀ t, HasDerivAt (fun s => Real.exp (K * s)) (K * Real.exp (K * t)) t := by
    intro t
    have h := (Real.hasDerivAt_exp (K * t)).comp t ((hasDerivAt_id t).const_mul K)
    rw [mul_one, mul_comm] at h
    exact h
  have hh : ∀ t, HasDerivAt (fun s => Real.exp (K * s) * (θ₂ s - θ₁ s))
      (K * Real.exp (K * t) * (θ₂ t - θ₁ t)
        + Real.exp (K * t) * (p335_f q₂ t (θ₂ t) - p335_f q₁ t (θ₁ t))) t :=
    fun t => (hexp t).mul ((h₂ t).sub (h₁ t))
  have hmono : ∀ x ∈ Set.Icc (0:ℝ) 1,
      Real.exp (K * x) * (θ₂ x - θ₁ x) ≤ Real.exp (K * 1) * (θ₂ 1 - θ₁ 1) := by
    intro x hx
    refine image_le_of_deriv_right_le_deriv_boundary
      (f := fun _ => Real.exp (K * x) * (θ₂ x - θ₁ x)) (f' := fun _ => 0)
      (B := fun s => Real.exp (K * s) * (θ₂ s - θ₁ s))
      (B' := fun t => K * Real.exp (K * t) * (θ₂ t - θ₁ t)
        + Real.exp (K * t) * (p335_f q₂ t (θ₂ t) - p335_f q₁ t (θ₁ t)))
      (a := x) (b := 1) continuousOn_const
      (fun t _ => (hasDerivAt_const t _).hasDerivWithinAt) (le_refl _)
      (continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt).continuousOn
      (fun t _ => (hh t).hasDerivWithinAt) ?_ ⟨hx.2, le_refl _⟩
    intro t ht
    show (0:ℝ) ≤ K * Real.exp (K * t) * (θ₂ t - θ₁ t)
        + Real.exp (K * t) * (p335_f q₂ t (θ₂ t) - p335_f q₁ t (θ₁ t))
    have ht01 : t ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.trans ht.1, ht.2.le⟩
    have hl := p335_f_lip q₁ t Q (hQ₁ t ht01) (θ₂ t) (θ₁ t)
    rw [abs_of_nonneg (sub_nonneg.mpr (hle t ht01))] at hl
    have hl' := (abs_le.mp hl).1
    have hm : p335_f q₁ t (θ₂ t) ≤ p335_f q₂ t (θ₂ t) := by
      unfold p335_f
      have h := mul_le_mul_of_nonneg_right (hq t ht01) (sq_nonneg (Real.sin (θ₂ t)))
      nlinarith [mul_nonneg hd.le (sq_nonneg (Real.sin (θ₂ t)))]
    have he := Real.exp_pos (K * t)
    have h9 : 0 ≤ K * (θ₂ t - θ₁ t) + (p335_f q₂ t (θ₂ t) - p335_f q₁ t (θ₁ t)) := by
      rw [hK]
      linarith
    have e2 : K * Real.exp (K * t) * (θ₂ t - θ₁ t)
        + Real.exp (K * t) * (p335_f q₂ t (θ₂ t) - p335_f q₁ t (θ₁ t))
        = Real.exp (K * t) * (K * (θ₂ t - θ₁ t)
          + (p335_f q₂ t (θ₂ t) - p335_f q₁ t (θ₁ t))) := by ring
    rw [e2]
    exact mul_nonneg he.le h9
  have heq : ∀ x ∈ Set.Icc (0:ℝ) 1, θ₂ x = θ₁ x := by
    intro x hx
    have h := hmono x hx
    have h1 := mul_nonneg (Real.exp_pos (K * 1)).le (sub_nonneg.mpr hcon)
    have h2 : θ₂ x - θ₁ x ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      have h3 := mul_pos (Real.exp_pos (K * x)) hc
      nlinarith
    linarith [hle x hx]
  obtain ⟨x, hx, hpos, hpi⟩ := p335_point q₂ Q θ₂ h₂ h02 hQ₂
  have hxI : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  have hD : HasDerivAt (fun s => θ₂ s - θ₁ s) (p335_f q₂ x (θ₂ x) - p335_f q₁ x (θ₁ x)) x :=
    (h₂ x).sub (h₁ x)
  have hev : (fun s => θ₂ s - θ₁ s) =ᶠ[nhds x] fun _ => (0:ℝ) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
    rw [heq s ⟨hs.1.le, hs.2.le⟩, sub_self]
  have hz : p335_f q₂ x (θ₂ x) - p335_f q₁ x (θ₁ x) = 0 :=
    hD.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hev)
  rw [← heq x hxI] at hz
  unfold p335_f at hz
  have hs := Real.sin_pos_of_pos_of_lt_pi hpos hpi
  have hs2 : 0 < Real.sin (θ₂ x) ^ 2 := by positivity
  have hqx := hq x hxI
  nlinarith [mul_pos hd hs2, mul_nonneg (by linarith : 0 ≤ q₂ x - q₁ x - d) hs2.le]

/-- L5 (Gronwall): dependence of the angle at `1` on the coefficient. -/
theorem p335_gron (q₁ q₂ : ℝ → ℝ) (Q ε : ℝ) (θ₁ θ₂ : ℝ → ℝ)
    (h₁ : ∀ x, HasDerivAt θ₁ (p335_f q₁ x (θ₁ x)) x)
    (h₂ : ∀ x, HasDerivAt θ₂ (p335_f q₂ x (θ₂ x)) x)
    (h0 : θ₁ 0 = θ₂ 0) (hQ : ∀ x, |q₁ x| ≤ Q) (hε : ∀ x, |q₂ x - q₁ x| ≤ ε) :
    |θ₁ 1 - θ₂ 1| ≤ ε * Real.exp (2 * (1 + Q)) := by
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ 0)
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0)
  obtain ⟨K, hK⟩ : ∃ K : NNReal, (K : ℝ) = 2 * (1 + Q) := ⟨⟨2 * (1 + Q), by positivity⟩, rfl⟩
  have hK1 : (1:ℝ) ≤ K := by rw [hK]; linarith
  have hc₁ : Continuous θ₁ := continuous_iff_continuousAt.mpr (fun t => (h₁ t).continuousAt)
  have hc₂ : Continuous θ₂ := continuous_iff_continuousAt.mpr (fun t => (h₂ t).continuousAt)
  have hv : ∀ s, LipschitzWith K (p335_f q₁ s) := fun s =>
    LipschitzWith.of_dist_le_mul (fun a b => by
      rw [Real.dist_eq, Real.dist_eq, hK]
      exact p335_f_lip q₁ s Q (hQ s) a b)
  have hgb : ∀ s ∈ Set.Ico (0:ℝ) 1, dist (p335_f q₂ s (θ₂ s)) (p335_f q₁ s (θ₂ s)) ≤ ε := by
    intro s _
    rw [Real.dist_eq]
    have e : p335_f q₂ s (θ₂ s) - p335_f q₁ s (θ₂ s)
        = (q₂ s - q₁ s) * Real.sin (θ₂ s) ^ 2 := by
      unfold p335_f
      ring
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg (Real.sin (θ₂ s)))]
    calc |q₂ s - q₁ s| * Real.sin (θ₂ s) ^ 2 ≤ |q₂ s - q₁ s| * 1 :=
          mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) (abs_nonneg _)
      _ ≤ ε := by rw [mul_one]; exact hε s
  have key := dist_le_of_approx_trajectories_ODE
    (v := p335_f q₁) (K := K) (f := θ₁) (g := θ₂)
    (f' := fun s => p335_f q₁ s (θ₁ s)) (g' := fun s => p335_f q₂ s (θ₂ s)) (a := 0) (b := 1)
    (εf := 0) (εg := ε) (δ := 0) hv hc₁.continuousOn (fun s _ => (h₁ s).hasDerivWithinAt)
    (fun s _ => by rw [dist_self]) hc₂.continuousOn (fun s _ => (h₂ s).hasDerivWithinAt)
    hgb (by rw [h0, dist_self]) 1 ⟨zero_le_one, le_refl _⟩
  simp only [gronwallBound_of_K_ne_0 (by linarith : (K:ℝ) ≠ 0)] at key
  rw [Real.dist_eq] at key
  have he1 : Real.exp ((K:ℝ) * (1 - 0)) = Real.exp (2 * (1 + Q)) := by
    rw [sub_zero, mul_one, hK]
  rw [he1] at key
  have h5 : (0 + ε) / (K:ℝ) ≤ ε := by
    rw [zero_add]
    exact div_le_self hε0 hK1
  have h6 : 0 ≤ Real.exp (2 * (1 + Q)) - 1 := by
    have h := Real.add_one_le_exp (2 * (1 + Q))
    linarith
  have h7 : (0 + ε) / (K:ℝ) * (Real.exp (2 * (1 + Q)) - 1)
      ≤ ε * (Real.exp (2 * (1 + Q)) - 1) := mul_le_mul_of_nonneg_right h5 h6
  linarith

theorem p335_qb (c : ℝ) (hc : 0 < c) (W : ℝ → ℝ) (M : ℝ) (hM : ∀ x, |W x| ≤ M) (lam x : ℝ) :
    |(lam - W x) / c| ≤ (|lam| + M) / c := by
  rw [abs_div, abs_of_pos hc, div_le_div_iff₀ hc hc]
  have h := abs_add_le lam (-(W x))
  rw [abs_neg, ← sub_eq_add_neg] at h
  exact mul_le_mul_of_nonneg_right (h.trans (add_le_add le_rfl (hM x))) hc.le

/-- L5: the angle at `1` depends continuously on the spectral parameter. -/
theorem p335_cont (c : ℝ) (hc : 0 < c) (W : ℝ → ℝ) (M : ℝ) (hM : ∀ x, |W x| ≤ M)
    (Θ : ℝ → ℝ → ℝ) (h0 : ∀ lam, Θ lam 0 = 0)
    (hΘ : ∀ lam x, HasDerivAt (Θ lam) (p335_f (fun t => (lam - W t) / c) x (Θ lam x)) x) :
    Continuous (fun lam => Θ lam 1) := by
  rw [continuous_iff_continuousAt]
  intro lam
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hC : 0 < Real.exp (2 * (1 + (|lam| + M) / c)) / c := div_pos (Real.exp_pos _) hc
  refine ⟨ε / (Real.exp (2 * (1 + (|lam| + M) / c)) / c), div_pos hε hC, ?_⟩
  intro mu hmu
  rw [Real.dist_eq] at hmu ⊢
  have hg := p335_gron (fun t => (lam - W t) / c) (fun t => (mu - W t) / c) ((|lam| + M) / c)
    (|mu - lam| / c) (Θ lam) (Θ mu) (hΘ lam) (hΘ mu) (by rw [h0, h0])
    (p335_qb c hc W M hM lam) (fun x => by
      have e : (mu - W x) / c - (lam - W x) / c = (mu - lam) / c := by ring
      rw [e, abs_div, abs_of_pos hc])
  rw [abs_sub_comm]
  refine lt_of_le_of_lt hg ?_
  rw [lt_div_iff₀ hC] at hmu
  calc |mu - lam| / c * Real.exp (2 * (1 + (|lam| + M) / c))
      = |mu - lam| * (Real.exp (2 * (1 + (|lam| + M) / c)) / c) := by ring
    _ < ε := hmu

/-- L6: the Pruefer amplitude. `r sin θ` and `r cos θ` solve the linear system. -/
theorem p335_amp (q : ℝ → ℝ) (hq : Continuous q) (θ : ℝ → ℝ)
    (hθ : ∀ x, HasDerivAt θ (p335_f q x (θ x)) x) :
    ∃ r : ℝ → ℝ, (∀ x, 0 < r x) ∧ r 0 = 1 ∧
      (∀ x, HasDerivAt (fun t => r t * Real.sin (θ t)) (r x * Real.cos (θ x)) x) ∧
      (∀ x, HasDerivAt (fun t => r t * Real.cos (θ t)) (-q x * (r x * Real.sin (θ x))) x) := by
  have hc : Continuous θ := continuous_iff_continuousAt.mpr (fun t => (hθ t).continuousAt)
  have hg : Continuous (fun t => (1 - q t) * (Real.sin (θ t) * Real.cos (θ t))) :=
    (continuous_const.sub hq).mul
      ((Real.continuous_sin.comp hc).mul (Real.continuous_cos.comp hc))
  have hI : ∀ x, HasDerivAt
      (fun t => ∫ s in (0:ℝ)..t, (1 - q s) * (Real.sin (θ s) * Real.cos (θ s)))
      ((1 - q x) * (Real.sin (θ x) * Real.cos (θ x))) x :=
    fun x => (hg.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hr : ∀ x, HasDerivAt
      (fun t => Real.exp (∫ s in (0:ℝ)..t, (1 - q s) * (Real.sin (θ s) * Real.cos (θ s))))
      (Real.exp (∫ s in (0:ℝ)..x, (1 - q s) * (Real.sin (θ s) * Real.cos (θ s)))
        * ((1 - q x) * (Real.sin (θ x) * Real.cos (θ x)))) x :=
    fun x => (Real.hasDerivAt_exp _).comp x (hI x)
  have alg1 : ∀ R S C qq : ℝ, S ^ 2 + C ^ 2 = 1 →
      R * ((1 - qq) * (S * C)) * S + R * (C * (C ^ 2 + qq * S ^ 2)) = R * C := by
    intro R S C qq h
    linear_combination (R * C) * h
  have alg2 : ∀ R S C qq : ℝ, S ^ 2 + C ^ 2 = 1 →
      R * ((1 - qq) * (S * C)) * C + R * (-S * (C ^ 2 + qq * S ^ 2)) = -qq * (R * S) := by
    intro R S C qq h
    linear_combination (-(qq * R * S)) * h
  refine ⟨fun t => Real.exp (∫ s in (0:ℝ)..t, (1 - q s) * (Real.sin (θ s) * Real.cos (θ s))),
    fun x => Real.exp_pos _, ?_, fun x => ?_, fun x => ?_⟩
  · show Real.exp (∫ s in (0:ℝ)..0, (1 - q s) * (Real.sin (θ s) * Real.cos (θ s))) = 1
    rw [intervalIntegral.integral_same, Real.exp_zero]
  · have hs : HasDerivAt (fun t => Real.sin (θ t)) (Real.cos (θ x) * p335_f q x (θ x)) x :=
      (Real.hasDerivAt_sin (θ x)).comp x (hθ x)
    exact ((hr x).mul hs).congr_deriv (alg1 _ _ _ _ (Real.sin_sq_add_cos_sq (θ x)))
  · have hs : HasDerivAt (fun t => Real.cos (θ t)) (-Real.sin (θ x) * p335_f q x (θ x)) x :=
      (Real.hasDerivAt_cos (θ x)).comp x (hθ x)
    exact ((hr x).mul hs).congr_deriv (alg2 _ _ _ _ (Real.sin_sq_add_cos_sq (θ x)))

/-- A solution of `w'' = -q w` on `(0, 1)` with zero data at `0` vanishes on `[0, 1]`. -/
theorem p335_zero (q : ℝ → ℝ) (Q : ℝ) (w w₁ w₂ : ℝ → ℝ)
    (hw : ∀ t, HasDerivAt w (w₁ t) t) (hw₁ : ∀ t, HasDerivAt w₁ (w₂ t) t)
    (h0 : w 0 = 0) (h10 : w₁ 0 = 0)
    (heq : ∀ t ∈ Set.Ioo (0:ℝ) 1, w₂ t = -q t * w t)
    (hQ : ∀ t ∈ Set.Icc (0:ℝ) 1, |q t| ≤ Q) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : w x = 0 := by
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ 0 ⟨le_refl _, zero_le_one⟩)
  have he : ∀ t, HasDerivAt (fun y => w y * w y + w₁ y * w₁ y)
      (w₁ t * w t + w t * w₁ t + (w₂ t * w₁ t + w₁ t * w₂ t)) t :=
    fun t => ((hw t).mul (hw t)).add ((hw₁ t).mul (hw₁ t))
  have key := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun y => w y * w y + w₁ y * w₁ y)
    (f' := fun t => w₁ t * w t + w t * w₁ t + (w₂ t * w₁ t + w₁ t * w₂ t)) (K := 1 + Q)
    (a := 0) (b := 1)
    (continuous_iff_continuousAt.mpr fun t => (he t).continuousAt).continuousOn
    (fun t _ => (he t).hasDerivWithinAt)
    (by show w 0 * w 0 + w₁ 0 * w₁ 0 = 0; rw [h0, h10]; ring) ?_ x hx
  · have key' : w x * w x + w₁ x * w₁ x = 0 := key
    exact mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg (w x), mul_self_nonneg (w₁ x)])
  · intro t ht
    show ‖w₁ t * w t + w t * w₁ t + (w₂ t * w₁ t + w₁ t * w₂ t)‖
      ≤ (1 + Q) * ‖w t * w t + w₁ t * w₁ t‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (mul_self_nonneg (w t)) (mul_self_nonneg (w₁ t)))]
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, h0, h10]
      simp only [mul_zero, zero_mul, add_zero, abs_zero]
      exact le_refl _
    · rw [heq t ⟨h, ht.2⟩]
      have hq := hQ t ⟨ht.1, ht.2.le⟩
      have e : w₁ t * w t + w t * w₁ t + (-q t * w t * w₁ t + w₁ t * (-q t * w t))
          = (1 - q t) * (2 * (w t * w₁ t)) := by ring
      rw [e, abs_mul]
      have h1 : |1 - q t| ≤ 1 + Q := by
        have h2 := abs_add_le 1 (-(q t))
        rw [abs_neg, abs_one, ← sub_eq_add_neg] at h2
        linarith
      have h3 : |2 * (w t * w₁ t)| ≤ w t * w t + w₁ t * w₁ t :=
        abs_le.mpr ⟨by nlinarith [mul_self_nonneg (w t + w₁ t)],
          by nlinarith [mul_self_nonneg (w t - w₁ t)]⟩
      exact mul_le_mul h1 h3 (abs_nonneg _) (by linarith)

/-- L7: uniqueness on `[0, 1]` for the linear equation with data `u 0 = 0`. -/
theorem p335_uniq (q : ℝ → ℝ) (Q : ℝ) (u s s₁ : ℝ → ℝ) (hu : ContDiff ℝ 2 u) (hu0 : u 0 = 0)
    (hQ : ∀ x ∈ Set.Icc (0:ℝ) 1, |q x| ≤ Q)
    (heq : ∀ x ∈ Set.Ioo (0:ℝ) 1, deriv (deriv u) x = -q x * u x)
    (hs : ∀ x, HasDerivAt s (s₁ x) x) (hs₁ : ∀ x, HasDerivAt s₁ (-q x * s x) x)
    (hs0 : s 0 = 0) (hs10 : s₁ 0 = 1) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    u x = deriv u 0 * s x := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from one_add_one_eq_two.symm, contDiff_succ_iff_deriv] at hu
  have hu1 : ∀ t, HasDerivAt u (deriv u t) t := fun t => (hu.1 t).hasDerivAt
  have hu2 : ∀ t, HasDerivAt (deriv u) (deriv (deriv u) t) t :=
    fun t => ((hu.2.2.differentiable one_ne_zero) t).hasDerivAt
  have key := p335_zero q Q (fun y => u y - deriv u 0 * s y)
    (fun y => deriv u y - deriv u 0 * s₁ y)
    (fun y => deriv (deriv u) y - deriv u 0 * (-q y * s y))
    (fun t => (hu1 t).sub ((hs t).const_mul _)) (fun t => (hu2 t).sub ((hs₁ t).const_mul _))
    (by show u 0 - deriv u 0 * s 0 = 0; rw [hu0, hs0]; ring)
    (by show deriv u 0 - deriv u 0 * s₁ 0 = 0; rw [hs10]; ring)
    (fun t ht => by
      show deriv (deriv u) t - deriv u 0 * (-q t * s t) = -q t * (u t - deriv u 0 * s t)
      rw [heq t ht]
      ring) hQ x hx
  have key' : u x - deriv u 0 * s x = 0 := key
  linarith

/-- A bounded continuous potential that agrees with `V` on `[0, 1]`. -/
theorem p335_clamp (V : ℝ → ℝ) (hV : Continuous V) :
    ∃ W : ℝ → ℝ, Continuous W ∧ (∃ M, ∀ x, |W x| ≤ M) ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, W x = V x := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hV.continuousOn
  refine ⟨fun x => V (max 0 (min x 1)),
    hV.comp (continuous_const.max (continuous_id.min continuous_const)),
    ⟨M, fun x => ?_⟩, fun x hx => ?_⟩
  · have h := hM (max 0 (min x 1)) ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    rwa [Real.norm_eq_abs] at h
  · show V (max 0 (min x 1)) = V x
    rw [min_eq_left hx.2, max_eq_right hx.1]

/-- L8: an eigenfunction is a nonzero multiple of `r sin θ` on `[0, 1]`. -/
theorem p335_eig_angle (c : ℝ) (hc : 0 < c) (V W : ℝ → ℝ) (hWc : Continuous W) (M : ℝ)
    (hM : ∀ x, |W x| ≤ M) (hW : ∀ x ∈ Set.Icc (0:ℝ) 1, W x = V x) (F : ℝ) (u : ℝ → ℝ)
    (hu : OMA.S_mo_361983.Eigenfunction c V F u) (θ : ℝ → ℝ) (h0 : θ 0 = 0)
    (hθ : ∀ x, HasDerivAt θ (p335_f (fun t => (F - W t) / c) x (θ x)) x) :
    ∃ a : ℝ, a ≠ 0 ∧ ∃ r : ℝ → ℝ, (∀ x, 0 < r x) ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, u x = a * (r x * Real.sin (θ x)) := by
  obtain ⟨hu2, hu0, hu1, ⟨x₁, hx₁, hne⟩, heq⟩ := hu
  obtain ⟨r, hrpos, hr0, hrs, hrc⟩ := p335_amp (fun t => (F - W t) / c)
    ((continuous_const.sub hWc).div_const c) θ hθ
  have hc' : c ≠ 0 := hc.ne'
  have heq' : ∀ x ∈ Set.Ioo (0:ℝ) 1,
      deriv (deriv u) x = -(fun t => (F - W t) / c) x * u x := by
    intro x hx
    show deriv (deriv u) x = -((F - W x) / c) * u x
    have h := heq x hx
    rw [hW x ⟨hx.1.le, hx.2.le⟩]
    have e : -((F - V x) / c) * u x = -((F - V x) * u x) / c := by ring
    rw [e, eq_div_iff hc']
    linarith
  have key := p335_uniq (fun t => (F - W t) / c) ((|F| + M) / c) u
    (fun t => r t * Real.sin (θ t)) (fun t => r t * Real.cos (θ t)) hu2 hu0
    (fun x _ => p335_qb c hc W M hM F x) heq' hrs hrc
    (by show r 0 * Real.sin (θ 0) = 0; rw [h0, Real.sin_zero, mul_zero])
    (by show r 0 * Real.cos (θ 0) = 1; rw [h0, Real.cos_zero, hr0, mul_one])
  refine ⟨deriv u 0, ?_, r, hrpos, key⟩
  intro ha
  have h := key x₁ ⟨hx₁.1.le, hx₁.2.le⟩
  rw [ha, zero_mul] at h
  exact hne h

/-- L9: if `sin (θ 1) = 0` then `r sin θ` is an eigenfunction. -/
theorem p335_angle_eig (c : ℝ) (hc : 0 < c) (V W : ℝ → ℝ) (hWc : Continuous W) (M : ℝ)
    (hM : ∀ x, |W x| ≤ M) (hW : ∀ x ∈ Set.Icc (0:ℝ) 1, W x = V x) (F : ℝ) (θ : ℝ → ℝ)
    (h0 : θ 0 = 0)
    (hθ : ∀ x, HasDerivAt θ (p335_f (fun t => (F - W t) / c) x (θ x)) x)
    (h1 : Real.sin (θ 1) = 0) : ∃ v, OMA.S_mo_361983.Eigenfunction c V F v := by
  obtain ⟨r, hrpos, hr0, hrs, hrc⟩ := p335_amp (fun t => (F - W t) / c)
    ((continuous_const.sub hWc).div_const c) θ hθ
  have hc' : c ≠ 0 := hc.ne'
  obtain ⟨x₁, hx₁, hpos, hpi⟩ := p335_point (fun t => (F - W t) / c) ((|F| + M) / c) θ hθ h0
    (fun x _ => p335_qb c hc W M hM F x)
  have hd1 : deriv (fun t => r t * Real.sin (θ t)) = fun t => r t * Real.cos (θ t) :=
    funext fun t => (hrs t).deriv
  have hd2 : deriv (fun t => r t * Real.cos (θ t))
      = fun t => -((F - W t) / c) * (r t * Real.sin (θ t)) := funext fun t => (hrc t).deriv
  have hcs : Continuous (fun t => r t * Real.sin (θ t)) :=
    continuous_iff_continuousAt.mpr fun t => (hrs t).continuousAt
  have hne0 : (0 : WithTop ℕ∞) ≠ ⊤ := by
    have h := WithTop.natCast_ne_top (α := ℕ∞) 0
    rwa [Nat.cast_zero] at h
  have hne1 : (1 : WithTop ℕ∞) ≠ ⊤ := by
    have h := WithTop.natCast_ne_top (α := ℕ∞) 1
    rwa [Nat.cast_one] at h
  have hC1 : ContDiff ℝ 1 (fun t => r t * Real.cos (θ t)) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hrc t).differentiableAt, fun h => absurd h hne0, ?_⟩
    rw [hd2]
    exact contDiff_zero.mpr ((((continuous_const.sub hWc).div_const c).neg).mul hcs)
  have hC2 : ContDiff ℝ 2 (fun t => r t * Real.sin (θ t)) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from one_add_one_eq_two.symm, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hrs t).differentiableAt, fun h => absurd h hne1, ?_⟩
    rw [hd1]
    exact hC1
  refine ⟨fun t => r t * Real.sin (θ t), hC2, ?_, ?_, ⟨x₁, hx₁, ?_⟩, ?_⟩
  · show r 0 * Real.sin (θ 0) = 0
    rw [h0, Real.sin_zero, mul_zero]
  · show r 1 * Real.sin (θ 1) = 0
    rw [h1, mul_zero]
  · show r x₁ * Real.sin (θ x₁) ≠ 0
    exact (mul_pos (hrpos x₁) (Real.sin_pos_of_pos_of_lt_pi hpos hpi)).ne'
  · intro x hx
    rw [hd1, hd2]
    show -c * (-((F - W x) / c) * (r x * Real.sin (θ x))) + V x * (r x * Real.sin (θ x))
      = F * (r x * Real.sin (θ x))
    rw [hW x ⟨hx.1.le, hx.2.le⟩]
    field_simp
    ring

/-- L10: the angle maps the interior zeros of an eigenfunction bijectively onto the levels
strictly between `0` and `θ 1` where the sine vanishes. -/
theorem p335_nodes (c : ℝ) (hc : 0 < c) (V W : ℝ → ℝ) (hWc : Continuous W) (M : ℝ)
    (hM : ∀ x, |W x| ≤ M) (hW : ∀ x ∈ Set.Icc (0:ℝ) 1, W x = V x) (E : ℝ) (u : ℝ → ℝ)
    (hu : OMA.S_mo_361983.Eigenfunction c V E u) (θ : ℝ → ℝ) (h0 : θ 0 = 0)
    (hθ : ∀ x, HasDerivAt θ (p335_f (fun t => (E - W t) / c) x (θ x)) x) :
    Set.InjOn θ {x ∈ Set.Ioo (0 : ℝ) 1 | u x = 0} ∧
    θ '' {x ∈ Set.Ioo (0 : ℝ) 1 | u x = 0} = {y | 0 < y ∧ y < θ 1 ∧ Real.sin y = 0} := by
  obtain ⟨a, ha, r, hrpos, hur⟩ := p335_eig_angle c hc V W hWc M hM hW E u hu θ h0 hθ
  have hQ : ∀ x ∈ Set.Icc (0:ℝ) 1, |(fun t => (E - W t) / c) x| ≤ (|E| + M) / c :=
    fun x _ => p335_qb c hc W M hM E x
  have hQ0 : 0 ≤ (|E| + M) / c := (abs_nonneg _).trans (hQ 0 ⟨le_refl _, zero_le_one⟩)
  have hη : 0 < 1 / (2 * ((|E| + M) / c + 1)) := by positivity
  have hzero : ∀ x ∈ Set.Icc (0:ℝ) 1, (u x = 0 ↔ Real.sin (θ x) = 0) := by
    intro x hx
    rw [hur x hx]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h ha
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h (hrpos x).ne'
        · exact h
    · intro h
      rw [h, mul_zero, mul_zero]
  have hcross := p335_cross (fun t => (E - W t) / c) ((|E| + M) / c) θ hθ hQ
  have hcθ : Continuous θ := continuous_iff_continuousAt.mpr (fun t => (hθ t).continuousAt)
  have hinj : ∀ x y : ℝ, x ∈ {x ∈ Set.Ioo (0 : ℝ) 1 | u x = 0} →
      y ∈ {x ∈ Set.Ioo (0 : ℝ) 1 | u x = 0} → x < y → θ x < θ y := by
    intro x y hx hy hxy
    have h := hcross x hx.1.1.le ((hzero x ⟨hx.1.1.le, hx.1.2.le⟩).mp hx.2) y
      ⟨hxy.le, hy.1.2.le⟩
    have h2 : 0 < 1 / (2 * ((|E| + M) / c + 1)) * (y - x) := mul_pos hη (sub_pos.mpr hxy)
    linarith
  constructor
  · intro x hx y hy hxy
    rcases lt_trichotomy x y with h | h | h
    · exact absurd hxy (hinj x y hx hy h).ne
    · exact h
    · exact absurd hxy.symm (hinj y x hy hx h).ne
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxI : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.1.le, hx.1.2.le⟩
      have hs := (hzero x hxI).mp hx.2
      refine ⟨?_, ?_, hs⟩
      · have h := hcross 0 (le_refl _) (by rw [h0, Real.sin_zero]) x hxI
        rw [h0, zero_add, sub_zero] at h
        have h2 : 0 < 1 / (2 * ((|E| + M) / c + 1)) * x := mul_pos hη hx.1.1
        linarith
      · have h := hcross x hxI.1 hs 1 ⟨hxI.2, le_refl _⟩
        have h2 : 0 < 1 / (2 * ((|E| + M) / c + 1)) * (1 - x) :=
          mul_pos hη (sub_pos.mpr hx.1.2)
        linarith
    · rintro ⟨hy0, hy1, hys⟩
      have hivt := intermediate_value_Ioo (zero_le_one' ℝ) (f := θ) hcθ.continuousOn
      obtain ⟨x, hx, hxy⟩ := hivt ⟨by rw [h0]; exact hy0, hy1⟩
      exact ⟨x, ⟨hx, (hzero x ⟨hx.1.le, hx.2.le⟩).mpr (by rw [hxy]; exact hys)⟩, hxy⟩

/-- L11: the angle at `1` maps the eigenvalues below `E` bijectively onto the same levels. -/
theorem p335_lower (c : ℝ) (hc : 0 < c) (V W : ℝ → ℝ) (hWc : Continuous W) (M : ℝ)
    (hM : ∀ x, |W x| ≤ M) (hW : ∀ x ∈ Set.Icc (0:ℝ) 1, W x = V x) (E : ℝ)
    (Θ : ℝ → ℝ → ℝ) (h0 : ∀ lam, Θ lam 0 = 0)
    (hΘ : ∀ lam x, HasDerivAt (Θ lam) (p335_f (fun t => (lam - W t) / c) x (Θ lam x)) x) :
    Set.InjOn (fun lam => Θ lam 1)
      {a : ℝ | a < E ∧ ∃ F v, OMA.S_mo_361983.Eigenfunction c V F v ∧ F = a} ∧
    (fun lam => Θ lam 1) ''
        {a : ℝ | a < E ∧ ∃ F v, OMA.S_mo_361983.Eigenfunction c V F v ∧ F = a}
      = {y | 0 < y ∧ y < Θ E 1 ∧ Real.sin y = 0} := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hQn : ∀ lam : ℝ, 0 ≤ (|lam| + M) / c := fun lam =>
    div_nonneg (add_nonneg (abs_nonneg _) hM0) hc.le
  have hlt : ∀ a b : ℝ, a < b → Θ a 1 < Θ b 1 := by
    intro a b hab
    refine p335_lt (fun t => (a - W t) / c) (fun t => (b - W t) / c)
      ((|a| + M) / c + (|b| + M) / c) ((b - a) / c) (Θ a) (Θ b) (hΘ a) (hΘ b) (h0 a) (h0 b)
      (div_pos (sub_pos.mpr hab) hc) (fun x _ => ?_) (fun x _ => ?_) (fun x _ => ?_)
    · show (a - W x) / c + (b - a) / c ≤ (b - W x) / c
      exact le_of_eq (by ring)
    · exact (p335_qb c hc W M hM a x).trans (by linarith [hQn b])
    · exact (p335_qb c hc W M hM b x).trans (by linarith [hQn a])
  have hsin : ∀ F v, OMA.S_mo_361983.Eigenfunction c V F v → Real.sin (Θ F 1) = 0 := by
    intro F v hv
    obtain ⟨a, ha, r, hrpos, hur⟩ :=
      p335_eig_angle c hc V W hWc M hM hW F v hv (Θ F) (h0 F) (hΘ F)
    have h := hur 1 ⟨zero_le_one, le_refl _⟩
    rw [hv.2.2.1] at h
    rcases mul_eq_zero.mp h.symm with h | h
    · exact absurd h ha
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (hrpos 1).ne'
      · exact h
  have hpos : ∀ lam, 0 < Θ lam 1 := by
    intro lam
    have h := p335_cross (fun t => (lam - W t) / c) ((|lam| + M) / c) (Θ lam) (hΘ lam)
      (fun x _ => p335_qb c hc W M hM lam x) 0 (le_refl _) (by rw [h0, Real.sin_zero]) 1
      ⟨zero_le_one, le_refl _⟩
    rw [h0, zero_add, sub_zero, mul_one] at h
    have h2 : 0 < 1 / (2 * ((|lam| + M) / c + 1)) := by
      have h3 := hQn lam
      positivity
    linarith
  constructor
  · intro a _ b _ hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (hlt a b h).ne
    · exact h
    · exact absurd hab.symm (hlt b a h).ne
  · ext y
    constructor
    · rintro ⟨a, ⟨haE, F, v, hv, rfl⟩, rfl⟩
      exact ⟨hpos F, hlt F E haE, hsin F v hv⟩
    · rintro ⟨hy0, hy1, hys⟩
      have hypi : Real.pi ≤ y := by
        by_contra hcon
        rw [not_le] at hcon
        exact (Real.sin_pos_of_pos_of_lt_pi hy0 hcon).ne' hys
      have hlam : -M - |E| - 1 < E := by
        have h := neg_abs_le E
        linarith
      have hlow : Θ (-M - |E| - 1) 1 < Real.pi := by
        refine p335_low (fun t => (-M - |E| - 1 - W t) / c) (Θ (-M - |E| - 1)) (hΘ _) (h0 _)
          (fun x _ => ?_)
        show (-M - |E| - 1 - W x) / c ≤ 0
        have h := (abs_le.mp (hM x)).1
        have h2 := abs_nonneg E
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
      have hivt := intermediate_value_Ioo hlam.le (f := fun lam => Θ lam 1)
        (p335_cont c hc W M hM Θ h0 hΘ).continuousOn
      obtain ⟨F, hF, hFy⟩ := hivt ⟨lt_of_lt_of_le hlow hypi, hy1⟩
      have hFy' : Θ F 1 = y := hFy
      obtain ⟨v, hv⟩ := p335_angle_eig c hc V W hWc M hM hW F (Θ F) (h0 F) (hΘ F)
        (by rw [hFy']; exact hys)
      exact ⟨F, ⟨hF.2, F, v, hv, rfl⟩, hFy⟩

/-- The repaired statement with the sets written out. -/
theorem p335_main (c : ℝ) (V : ℝ → ℝ) (hc : 0 < c) (hV : Continuous V) (E : ℝ) (u : ℝ → ℝ)
    (hu : OMA.S_mo_361983.Eigenfunction c V E u)
    (hfin : {a : ℝ | a < E ∧ ∃ F v, OMA.S_mo_361983.Eigenfunction c V F v ∧ F = a}.Finite) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | u x = 0}.Finite ∧
    {x ∈ Set.Ioo (0 : ℝ) 1 | u x = 0}.ncard
      = {a : ℝ | a < E ∧ ∃ F v, OMA.S_mo_361983.Eigenfunction c V F v ∧ F = a}.ncard := by
  obtain ⟨W, hWc, ⟨M, hM⟩, hW⟩ := p335_clamp V hV
  have hex : ∀ lam : ℝ, ∃ θ : ℝ → ℝ, θ 0 = 0 ∧
      ∀ x, HasDerivAt θ (p335_f (fun t => (lam - W t) / c) x (θ x)) x :=
    fun lam => p335_exists (fun t => (lam - W t) / c) ((|lam| + M) / c)
      ((continuous_const.sub hWc).div_const c) (p335_qb c hc W M hM lam)
  choose Θ h0 hΘ using hex
  obtain ⟨hn1, hn2⟩ := p335_nodes c hc V W hWc M hM hW E u hu (Θ E) (h0 E) (hΘ E)
  obtain ⟨hl1, hl2⟩ := p335_lower c hc V W hWc M hM hW E Θ h0 hΘ
  have hT : (Θ E '' {x ∈ Set.Ioo (0 : ℝ) 1 | u x = 0}).Finite := by
    rw [hn2, ← hl2]
    exact hfin.image _
  refine ⟨hT.of_finite_image hn1, ?_⟩
  rw [← Set.InjOn.ncard_image hn1, ← Set.InjOn.ncard_image hl1, hn2, hl2]

end Mo361983Corrected

open OMA.S_mo_361983 Mo361983Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_361983.main := by
  intro c V hc hV E u hu lower nodes hfin
  exact p335_main c V hc hV E u hu hfin
