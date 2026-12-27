import OMAStatements.S_mo_221454

import Mathlib

/-!
# The smooth (C^∞) case

Tools: the Hadamard operator T q (t) = ∫₀¹ q'(s t) ds (q(t) = q(0) + t * T q (t), T q smooth), and a radial
lemma: if p is smooth with all odd derivatives zero at 0, then x ↦ p(‖x‖) is smooth.
(⇐) With h = T f and m = T (T h): f(t) = t h(t), 1 - c h(t) = -c t² m(t), and
G(x) = c² h(‖x‖)² * inner + (1 + c h)(-c m) * ⟨x,·⟩ ⊗ ⟨x,·⟩ is smooth, equals the polar form off 0, is positive
definite, and radial segments are shortest (compare with the derivative of sqrt(‖γ‖² + ε²)).
(⇒) The limit t → 0⁺ along rays gives G(0) = inner and roundness with c = 1 / f'(0); the function
t ↦ G(tθ)(u,u) is smooth, positive and even, so f agrees near 0⁺ with a smooth odd function, whose even
derivatives at 0 vanish.
-/

namespace Mo221454Corrected
open OMA.S_mo_221454

-- MODULE 1: the Hadamard operator
noncomputable def p435_H (k : ℕ) (q : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..1, s ^ k * q (s * t)

noncomputable def p435_T (q : ℝ → ℝ) : ℝ → ℝ := p435_H 0 (deriv q)

theorem p435_c1 {q : ℝ → ℝ} (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q) : ContDiff ℝ 1 q := by
  have h := contDiff_infty.mp hq 1
  exact_mod_cast h

theorem p435_H_hasDerivAt (k : ℕ) (q : ℝ → ℝ) (hq : ContDiff ℝ 1 q) (t₀ : ℝ) :
    HasDerivAt (p435_H k q) (p435_H (k + 1) (deriv q) t₀) t₀ := by
  have hq' : Continuous (deriv q) := (contDiff_one_iff_deriv.mp hq).2
  have hqd : Differentiable ℝ q := (contDiff_one_iff_deriv.mp hq).1
  have hqc : Continuous q := hqd.continuous
  obtain ⟨C, hC⟩ : ∃ C, ∀ y ∈ Set.Icc (-(|t₀| + 1)) (|t₀| + 1), ‖deriv q y‖ ≤ C :=
    (isCompact_Icc (a := -(|t₀| + 1)) (b := |t₀| + 1)).exists_bound_of_continuousOn hq'.continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := (0:ℝ)) (b := 1)
    (F := fun t s => s ^ k * q (s * t)) (F' := fun t s => s ^ (k + 1) * deriv q (s * t))
    (x₀ := t₀) (s := Metric.ball t₀ 1) (bound := fun _ => C)
    (Metric.ball_mem_nhds t₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact key.2
  · exact Filter.Eventually.of_forall fun t => Continuous.aestronglyMeasurable (by fun_prop)
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · refine Filter.Eventually.of_forall fun s hs t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have hs0 : 0 < s := hs.1
    have hs1 : s ≤ 1 := hs.2
    have habs : |s * t| ≤ |t₀| + 1 := by
      have h1 : |t| ≤ |t₀| + 1 := by
        have := abs_sub_abs_le_abs_sub t t₀
        linarith
      rw [abs_mul, abs_of_pos hs0]
      nlinarith [abs_nonneg t]
    have hmem : s * t ∈ Set.Icc (-(|t₀| + 1)) (|t₀| + 1) := by
      rw [Set.mem_Icc]
      exact abs_le.mp habs
    have hb := hC _ hmem
    rw [norm_mul]
    have hp : ‖s ^ (k + 1)‖ ≤ 1 := by
      rw [norm_pow, Real.norm_eq_abs, abs_of_pos hs0]
      exact pow_le_one₀ hs0.le hs1
    calc ‖s ^ (k + 1)‖ * ‖deriv q (s * t)‖ ≤ 1 * ‖deriv q (s * t)‖ :=
          mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ ≤ C := by rw [one_mul]; exact hb
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun s _ t _ => ?_
    have h1 : HasDerivAt (fun t => q (s * t)) (deriv q (s * t) * (s * 1)) t :=
      HasDerivAt.comp t (hqd (s * t)).hasDerivAt ((hasDerivAt_id t).const_mul s)
    have h2 := h1.const_mul (s ^ k)
    have h3 : s ^ (k + 1) * deriv q (s * t) = s ^ k * (deriv q (s * t) * (s * 1)) := by ring
    rw [h3]
    exact h2

theorem p435_H_deriv (k : ℕ) (q : ℝ → ℝ) (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q) :
    deriv (p435_H k q) = p435_H (k + 1) (deriv q) :=
  funext fun t => (p435_H_hasDerivAt k q (p435_c1 hq) t).deriv

theorem p435_H_contDiff_nat (n : ℕ) :
    ∀ (k : ℕ) (q : ℝ → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q → ContDiff ℝ n (p435_H k q) := by
  induction n with
  | zero =>
    intro k q hq
    have hd : Differentiable ℝ (p435_H k q) :=
      fun t => (p435_H_hasDerivAt k q (p435_c1 hq) t).differentiableAt
    exact_mod_cast contDiff_zero.mpr hd.continuous
  | succ n ih =>
    intro k q hq
    have hd : Differentiable ℝ (p435_H k q) :=
      fun t => (p435_H_hasDerivAt k q (p435_c1 hq) t).differentiableAt
    have h3 : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (p435_H k q) := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨hd, ?_, ?_⟩
      · intro h
        exact absurd h (by exact_mod_cast WithTop.coe_ne_top)
      · rw [p435_H_deriv k q hq]
        exact ih (k + 1) (deriv q) (contDiff_infty_iff_deriv.mp hq).2
    exact_mod_cast h3

theorem p435_H_contDiff (k : ℕ) (q : ℝ → ℝ) (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p435_H k q) :=
  contDiff_infty.mpr fun n => p435_H_contDiff_nat n k q hq

theorem p435_H_iter (j : ℕ) : ∀ (k : ℕ) (q : ℝ → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q →
    iteratedDeriv j (p435_H k q) = p435_H (k + j) (iteratedDeriv j q) := by
  induction j with
  | zero =>
    intro k q _
    simp only [iteratedDeriv_zero, Nat.add_zero]
  | succ j ih =>
    intro k q hq
    rw [iteratedDeriv_succ', iteratedDeriv_succ', p435_H_deriv k q hq,
      ih (k + 1) (deriv q) (contDiff_infty_iff_deriv.mp hq).2]
    congr 1
    omega

theorem p435_H_zero (k : ℕ) (q : ℝ → ℝ) (h : q 0 = 0) : p435_H k q 0 = 0 := by
  unfold p435_H
  simp only [mul_zero, h, intervalIntegral.integral_zero]

theorem p435_H0_zero (q : ℝ → ℝ) : p435_H 0 q 0 = q 0 := by
  unfold p435_H
  simp only [pow_zero, one_mul, mul_zero, intervalIntegral.integral_const, sub_zero, one_smul]

theorem p435_T_contDiff (q : ℝ → ℝ) (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p435_T q) :=
  p435_H_contDiff 0 (deriv q) (contDiff_infty_iff_deriv.mp hq).2

theorem p435_T_zero (q : ℝ → ℝ) : p435_T q 0 = deriv q 0 := p435_H0_zero (deriv q)

theorem p435_T_iter0 (q : ℝ → ℝ) (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q) (j : ℕ)
    (h : iteratedDeriv (j + 1) q 0 = 0) : iteratedDeriv j (p435_T q) 0 = 0 := by
  unfold p435_T
  rw [p435_H_iter j 0 (deriv q) (contDiff_infty_iff_deriv.mp hq).2]
  apply p435_H_zero
  rw [← iteratedDeriv_succ']
  exact h

theorem p435_T_eq (q : ℝ → ℝ) (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q) (t : ℝ) : q t = q 0 + t * p435_T q t := by
  have hq1 := p435_c1 hq
  have hq' : Continuous (deriv q) := (contDiff_one_iff_deriv.mp hq1).2
  have hqd : Differentiable ℝ q := (contDiff_one_iff_deriv.mp hq1).1
  have h1 : ∀ s ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun s => q (s * t)) (deriv q (s * t) * (1 * t)) s := fun s _ =>
    HasDerivAt.comp s (hqd (s * t)).hasDerivAt ((hasDerivAt_id s).mul_const t)
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have h3 : t * p435_T q t = ∫ s in (0:ℝ)..1, deriv q (s * t) * (1 * t) := by
    unfold p435_T p435_H
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    ring
  rw [h3, h2]
  simp only [one_mul, zero_mul]
  ring

-- MODULE 2: radial lemma
theorem p435_innerSL_contDiff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (n : WithTop ℕ∞) : ContDiff ℝ n (fun x : V => innerSL ℝ x) :=
  (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).contDiff

theorem p435_radial_fderiv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : ℝ → ℝ) (hp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p) (h1 : deriv p 0 = 0) (x : V) :
    HasFDerivAt (fun y : V => p ‖y‖) (p435_T (deriv p) ‖x‖ • innerSL ℝ x) x := by
  have hpd : Differentiable ℝ p := (contDiff_infty_iff_deriv.mp hp).1
  have hp' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv p) := (contDiff_infty_iff_deriv.mp hp).2
  by_cases hx : x = 0
  · subst hx
    have hd : HasDerivAt p 0 0 := by
      have h := (hpd 0).hasDerivAt
      rw [h1] at h
      exact h
    have ht : Filter.Tendsto (fun y : V => ‖y‖) (nhds 0) (nhds 0) := by
      have h := (continuous_norm (E := V)).tendsto 0
      rw [norm_zero] at h
      exact h
    have h2 := (hasDerivAt_iff_isLittleO.mp hd).comp_tendsto ht
    have h3 : Asymptotics.IsLittleO (nhds (0:V)) (fun y : V => p ‖y‖ - p 0) (fun y : V => ‖y‖) := by
      simpa only [Function.comp_def, sub_zero, smul_zero] using h2
    have h4 := Asymptotics.isLittleO_norm_right.mp h3
    rw [hasFDerivAt_iff_isLittleO]
    simpa only [norm_zero, sub_zero, map_zero, smul_zero, _root_.zero_apply] using h4
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hsq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hpos : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn
    have hnorm := hsq.sqrt hpos
    have e1 : (fun y : V => Real.sqrt (‖y‖ ^ 2)) = fun y => ‖y‖ :=
      funext fun y => Real.sqrt_sq (norm_nonneg y)
    rw [e1, Real.sqrt_sq (norm_nonneg x)] at hnorm
    have hc := HasDerivAt.comp_hasFDerivAt x (hpd ‖x‖).hasDerivAt hnorm
    have e2 : deriv p ‖x‖ = ‖x‖ * p435_T (deriv p) ‖x‖ := by
      have h := p435_T_eq (deriv p) hp' ‖x‖
      rw [h1, zero_add] at h
      exact h
    refine hc.congr_fderiv ?_
    rw [e2]
    ext w
    simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat]
    field_simp

theorem p435_radial_nat {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (n : ℕ) :
    ∀ p : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p →
      (∀ k : ℕ, iteratedDeriv (2 * k + 1) p 0 = 0) →
      ContDiff ℝ (n : WithTop ℕ∞) (fun y : V => p ‖y‖) := by
  induction n with
  | zero =>
    intro p hp _
    have hc : Continuous (fun y : V => p ‖y‖) := hp.continuous.comp continuous_norm
    exact_mod_cast contDiff_zero.mpr hc
  | succ n ih =>
    intro p hp hodd
    have h1 : deriv p 0 = 0 := by
      have h := hodd 0
      rw [Nat.mul_zero, Nat.zero_add, iteratedDeriv_one] at h
      exact h
    have hp' := (contDiff_infty_iff_deriv.mp hp).2
    have hT : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p435_T (deriv p)) := p435_T_contDiff _ hp'
    have hTodd : ∀ k : ℕ, iteratedDeriv (2 * k + 1) (p435_T (deriv p)) 0 = 0 := by
      intro k
      apply p435_T_iter0 _ hp'
      rw [← iteratedDeriv_succ']
      have h := hodd (k + 1)
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring] at h
      exact h
    have hfd : ∀ x : V, HasFDerivAt (fun y : V => p ‖y‖) (p435_T (deriv p) ‖x‖ • innerSL ℝ x) x :=
      p435_radial_fderiv p hp h1
    have h3 : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (fun y : V => p ‖y‖) := by
      rw [contDiff_succ_iff_fderiv]
      refine ⟨fun x => (hfd x).differentiableAt,
        fun h => absurd h (by exact_mod_cast WithTop.coe_ne_top), ?_⟩
      have e : fderiv ℝ (fun y : V => p ‖y‖) = fun x => p435_T (deriv p) ‖x‖ • innerSL ℝ x :=
        funext fun x => (hfd x).fderiv
      rw [e]
      exact (ih _ hT hTodd).smul (p435_innerSL_contDiff _)
    exact_mod_cast h3

theorem p435_radial {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : ℝ → ℝ) (hp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p)
    (hodd : ∀ k : ℕ, iteratedDeriv (2 * k + 1) p 0 = 0) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : V => p ‖y‖) :=
  contDiff_infty.mpr fun n => p435_radial_nat n p hp hodd

-- MODULE 3: distance lemma
theorem p435_dist {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : V → V →L[ℝ] V →L[ℝ] ℝ) (r : ℝ)
    (hG : ContinuousOn G (Metric.ball 0 r))
    (h1 : ∀ y ∈ Metric.ball (0:V) r, ∀ w : V, (inner ℝ y w) ^ 2 ≤ G y w w * ‖y‖ ^ 2)
    (h2 : ∀ y ∈ Metric.ball (0:V) r, ∀ w : V, 0 ≤ G y w w)
    (h3 : ∀ x ∈ Metric.ball (0:V) r, ∀ s ∈ Set.Icc (0:ℝ) 1, G (s • x) x x = ‖x‖ ^ 2)
    (x : V) (hx : x ∈ Metric.ball (0:V) r) :
    IsLeast {d | ∃ γ : ℝ → V, ContDiff ℝ 1 γ ∧ γ 0 = 0 ∧ γ 1 = x ∧
        Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 r) ∧
        d = ∫ s in (0 : ℝ)..1, Real.sqrt (G (γ s) (deriv γ s) (deriv γ s))} ‖x‖ := by
  constructor
  · refine ⟨fun s => s • x, ?_, ?_, ?_, ?_, ?_⟩
    · exact contDiff_id.smul contDiff_const
    · simp only [zero_smul]
    · simp only [one_smul]
    · intro s hs
      rw [Metric.mem_ball, dist_zero_right] at hx ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      calc s * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg x)
        _ < r := by rw [one_mul]; exact hx
    · have hd : ∀ s : ℝ, deriv (fun s : ℝ => s • x) s = x := fun s => by
        have h := ((hasDerivAt_id' s).smul_const x).deriv
        rw [h, one_smul]
      have hint : Set.EqOn (fun s : ℝ => Real.sqrt (G (s • x) (deriv (fun s : ℝ => s • x) s)
          (deriv (fun s : ℝ => s • x) s))) (fun _ => ‖x‖) (Set.uIcc (0:ℝ) 1) := by
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        show Real.sqrt (G (s • x) (deriv (fun s : ℝ => s • x) s)
          (deriv (fun s : ℝ => s • x) s)) = ‖x‖
        rw [hd s, h3 x hx s hs, Real.sqrt_sq (norm_nonneg x)]
      show ‖x‖ = ∫ s in (0:ℝ)..1, Real.sqrt (G (s • x) (deriv (fun s : ℝ => s • x) s)
          (deriv (fun s : ℝ => s • x) s))
      rw [intervalIntegral.integral_congr hint, intervalIntegral.integral_const, sub_zero, one_smul]
  · rintro d ⟨γ, hγ, hγ0, hγ1, hmaps, rfl⟩
    have hγd : Differentiable ℝ γ := (contDiff_one_iff_deriv.mp hγ).1
    have hγ' : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hγ).2
    have hγc : Continuous γ := hγd.continuous
    have hcont : ContinuousOn (fun s => Real.sqrt (G (γ s) (deriv γ s) (deriv γ s)))
        (Set.Icc 0 1) := by
      have hGγ : ContinuousOn (fun s => G (γ s)) (Set.Icc 0 1) :=
        hG.comp hγc.continuousOn hmaps
      have h4 : ContinuousOn (fun s => G (γ s) (deriv γ s)) (Set.Icc 0 1) :=
        hGγ.clm_apply hγ'.continuousOn
      have h5 : ContinuousOn (fun s => G (γ s) (deriv γ s) (deriv γ s)) (Set.Icc 0 1) :=
        h4.clm_apply hγ'.continuousOn
      exact Real.continuous_sqrt.comp_continuousOn h5
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨ε, hε, hεlt⟩ : ∃ ε : ℝ, 0 < ε ∧
        (∫ s in (0 : ℝ)..1, Real.sqrt (G (γ s) (deriv γ s) (deriv γ s))) + ε < ‖x‖ :=
      ⟨(‖x‖ - ∫ s in (0 : ℝ)..1, Real.sqrt (G (γ s) (deriv γ s) (deriv γ s))) / 2,
        by linarith, by linarith⟩
    have hρ : ∀ s : ℝ, HasDerivAt (fun s => Real.sqrt (‖γ s‖ ^ 2 + ε ^ 2))
        ((2 * inner ℝ (γ s) (deriv γ s)) / (2 * Real.sqrt (‖γ s‖ ^ 2 + ε ^ 2))) s := by
      intro s
      have h6 : HasDerivAt (fun s => ‖γ s‖ ^ 2 + ε ^ 2) (2 * inner ℝ (γ s) (deriv γ s)) s :=
        ((hγd s).hasDerivAt.norm_sq).add_const (ε ^ 2)
      exact h6.sqrt (by positivity)
    have hρc : Continuous (fun s => (2 * inner ℝ (γ s) (deriv γ s)) /
        (2 * Real.sqrt (‖γ s‖ ^ 2 + ε ^ 2))) := by
      have hpos : ∀ s, 2 * Real.sqrt (‖γ s‖ ^ 2 + ε ^ 2) ≠ 0 := fun s => by positivity
      exact (continuous_const.mul (hγc.inner hγ')).div (continuous_const.mul
        (Real.continuous_sqrt.comp ((hγc.norm.pow 2).add continuous_const))) hpos
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hρ s)
      (hρc.intervalIntegrable 0 1)
    have hmono : (∫ s in (0:ℝ)..1, (2 * inner ℝ (γ s) (deriv γ s)) /
        (2 * Real.sqrt (‖γ s‖ ^ 2 + ε ^ 2))) ≤
        ∫ s in (0 : ℝ)..1, Real.sqrt (G (γ s) (deriv γ s) (deriv γ s)) := by
      apply intervalIntegral.integral_mono_on zero_le_one (hρc.intervalIntegrable 0 1)
        (hcont.intervalIntegrable_of_Icc zero_le_one)
      intro s hs
      have hy := hmaps hs
      have ha := h1 (γ s) hy (deriv γ s)
      have hb := h2 (γ s) hy (deriv γ s)
      have hS : 0 < Real.sqrt (‖γ s‖ ^ 2 + ε ^ 2) := by positivity
      rw [mul_div_mul_left _ _ (two_ne_zero)]
      refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
      rw [div_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ε, mul_nonneg hb (sq_nonneg ε)]
    rw [hftc, hγ0, hγ1] at hmono
    have h7 : Real.sqrt (‖(0:V)‖ ^ 2 + ε ^ 2) = ε := by
      rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hε.le]
    have h8 : ‖x‖ ≤ Real.sqrt (‖x‖ ^ 2 + ε ^ 2) := by
      refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
      nlinarith [sq_nonneg ε]
    rw [h7] at hmono
    linarith

-- MODULE 4: the extension G and the direction (<=)
noncomputable def p435_inn {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ

theorem p435_inn_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u v : V) :
    p435_inn u v = inner ℝ u v := rfl

theorem p435_PP {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (θ u v : V)
    (hθ : ‖θ‖ = 1) :
    inner ℝ (u - inner ℝ θ u • θ) (v - inner ℝ θ v • θ) =
      inner ℝ u v - inner ℝ θ u * inner ℝ θ v := by
  have e2 : inner ℝ u θ = inner ℝ θ u := real_inner_comm _ _
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hθ, e2]
  ring

noncomputable def p435_G {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : ℝ) (h m : ℝ → ℝ) (x : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  (c ^ 2 * h ‖x‖ ^ 2) • (p435_inn : V →L[ℝ] V →L[ℝ] ℝ) +
    ((1 + c * h ‖x‖) * (-c * m ‖x‖)) • (innerSL ℝ x).smulRight (innerSL ℝ x)

theorem p435_G_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : ℝ) (h m : ℝ → ℝ) (x u v : V) :
    p435_G c h m x u v = c ^ 2 * h ‖x‖ ^ 2 * inner ℝ u v +
      (1 + c * h ‖x‖) * (-c * m ‖x‖) * (inner ℝ x u * inner ℝ x v) := by
  unfold p435_G
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_eq_mul, p435_inn_apply]

theorem p435_G_contDiff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (c : ℝ) (h m : ℝ → ℝ) (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : V => h ‖x‖))
    (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : V => m ‖x‖)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : V => p435_G c h m x) := by
  rw [contDiff_clm_apply_iff]
  intro u
  rw [contDiff_clm_apply_iff]
  intro v
  have e : (fun x : V => p435_G c h m x u v) = fun x => c ^ 2 * h ‖x‖ ^ 2 * inner ℝ u v +
      (1 + c * h ‖x‖) * (-c * m ‖x‖) * (inner ℝ x u * inner ℝ x v) :=
    funext fun x => p435_G_apply c h m x u v
  rw [e]
  exact ((contDiff_const.mul (hh.pow 2)).mul contDiff_const).add
    (((contDiff_const.add (contDiff_const.mul hh)).mul (contDiff_const.mul hm)).mul
      ((contDiff_id.inner ℝ contDiff_const).mul (contDiff_id.inner ℝ contDiff_const)))

theorem p435_cs {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (y w : V) :
    (inner ℝ y w) ^ 2 ≤ ‖w‖ ^ 2 * ‖y‖ ^ 2 := by
  have h := abs_real_inner_le_norm y w
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h2
  have h3 : (‖y‖ * ‖w‖) ^ 2 = ‖w‖ ^ 2 * ‖y‖ ^ 2 := by ring
  rw [h3] at h2
  exact h2

theorem p435_G_key {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : ℝ) (h m : ℝ → ℝ) (hstar : ∀ t : ℝ, 1 - c * h t = -c * t ^ 2 * m t) (y w : V) :
    p435_G c h m y w w * ‖y‖ ^ 2 =
      c ^ 2 * h ‖y‖ ^ 2 * (‖w‖ ^ 2 * ‖y‖ ^ 2 - (inner ℝ y w) ^ 2) + (inner ℝ y w) ^ 2 := by
  rw [p435_G_apply, real_inner_self_eq_norm_sq]
  linear_combination (-(inner ℝ y w) ^ 2 * (1 + c * h ‖y‖)) * hstar ‖y‖

theorem p435_pos_aux (k W X : ℝ) (hk : 0 < k) (hW : 0 < W) (hX0 : 0 ≤ X) (hX : X ≤ W) :
    0 < k * (W - X) + X := by
  rcases le_or_gt k 1 with h | h
  · nlinarith [mul_pos hk hW, mul_nonneg (sub_nonneg.mpr h) hX0]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hX)]

theorem p435_backward_core (n : ℕ) (a : ℝ) (f : ℝ → ℝ) (g : OMA.S_mo_221454.E n → OMA.S_mo_221454.Form n)
    (ha : 0 < a) (hfpos : ∀ t ∈ Set.Ioo 0 a, 0 < f t)
    (φ ψ : OMA.S_mo_221454.E n → OMA.S_mo_221454.E n) (c : ℝ) (hφψ : OMA.S_mo_221454.angularChange φ ψ)
    (hround : ∀ θ ∈ OMA.S_mo_221454.sphere n, ∀ u v, inner ℝ θ u = 0 → inner ℝ θ v = 0 →
      OMA.S_mo_221454.angularPullback g φ θ u v = c ^ 2 * inner ℝ u v)
    (h m : ℝ → ℝ) (hf_eq : ∀ t, f t = t * h t) (hc0 : c * h 0 = 1)
    (hstar : ∀ t : ℝ, 1 - c * h t = -c * t ^ 2 * m t)
    (hrad_h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : OMA.S_mo_221454.E n => h ‖x‖))
    (hrad_m : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : OMA.S_mo_221454.E n => m ‖x‖)) :
    OMA.S_mo_221454.hasSmoothTip f g := by
  have hGc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : OMA.S_mo_221454.E n => p435_G c h m x) :=
    p435_G_contDiff c h m hrad_h hrad_m
  have hposdef : ∀ x ∈ Metric.ball (0 : OMA.S_mo_221454.E n) a, ∀ u : OMA.S_mo_221454.E n, u ≠ 0 →
      0 < p435_G c h m x u u := by
    intro x hx u hu
    have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hu2 : 0 < ‖u‖ ^ 2 := by positivity
    by_cases hx0 : x = 0
    · subst hx0
      have e : c ^ 2 * h 0 ^ 2 = 1 := by rw [← mul_pow, hc0, one_pow]
      rw [p435_G_apply, norm_zero, inner_zero_left, real_inner_self_eq_norm_sq, e, mul_zero,
        mul_zero, add_zero, one_mul]
      exact hu2
    · have hρ : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hρa : ‖x‖ < a := by
        rw [Metric.mem_ball, dist_zero_right] at hx
        exact hx
      have hfρ := hfpos ‖x‖ ⟨hρ, hρa⟩
      rw [hf_eq] at hfρ
      have hhρ : 0 < h ‖x‖ := (mul_pos_iff_of_pos_left hρ).mp hfρ
      have hk : 0 < c ^ 2 * h ‖x‖ ^ 2 := by
        have hc' : c ≠ 0 := by
          intro hz
          rw [hz, zero_mul] at hc0
          exact zero_ne_one hc0
        positivity
      have hρ2 : 0 < ‖x‖ ^ 2 := by positivity
      have hprod : 0 < p435_G c h m x u u * ‖x‖ ^ 2 := by
        rw [p435_G_key c h m hstar x u]
        exact p435_pos_aux _ _ _ hk (mul_pos hu2 hρ2) (sq_nonneg _) (p435_cs x u)
      exact (mul_pos_iff_of_pos_right hρ2).mp hprod
  refine ⟨φ, ψ, a, fun x => p435_G c h m x, hφψ, ha, hGc.contDiffOn, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨fun u v => ?_, hposdef x hx⟩
    show p435_G c h m x u v = p435_G c h m x v u
    rw [p435_G_apply, p435_G_apply, real_inner_comm u v]
    ring
  · intro x hx hx0 u v
    have hρ : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    have hθn : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hρ]
    have hθ : ‖x‖⁻¹ • x ∈ OMA.S_mo_221454.sphere n := by
      unfold OMA.S_mo_221454.sphere
      rw [mem_sphere_zero_iff_norm]
      exact hθn
    have htu : ∀ w : OMA.S_mo_221454.E n, inner ℝ (‖x‖⁻¹ • x) (OMA.S_mo_221454.tangentPart (‖x‖⁻¹ • x) w) = 0 := by
      intro w
      unfold OMA.S_mo_221454.tangentPart
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hθn]
      ring
    have hAP := hround _ hθ _ _ (htu u) (htu v)
    have hPP : inner ℝ (OMA.S_mo_221454.tangentPart (‖x‖⁻¹ • x) u) (OMA.S_mo_221454.tangentPart (‖x‖⁻¹ • x) v) =
        inner ℝ u v - inner ℝ (‖x‖⁻¹ • x) u * inner ℝ (‖x‖⁻¹ • x) v :=
      p435_PP (‖x‖⁻¹ • x) u v hθn
    have hxu : ∀ w : OMA.S_mo_221454.E n, inner ℝ x w = ‖x‖ * inner ℝ (‖x‖⁻¹ • x) w := by
      intro w
      rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]
    have hfh : f ‖x‖ / ‖x‖ = h ‖x‖ := by
      rw [hf_eq, mul_div_cancel_left₀ _ hρ]
    show p435_G c h m x u v = inner ℝ (‖x‖⁻¹ • x) u * inner ℝ (‖x‖⁻¹ • x) v +
      (f ‖x‖ / ‖x‖) ^ 2 * OMA.S_mo_221454.angularPullback g φ (‖x‖⁻¹ • x)
        (OMA.S_mo_221454.tangentPart (‖x‖⁻¹ • x) u) (OMA.S_mo_221454.tangentPart (‖x‖⁻¹ • x) v)
    rw [hAP, hPP, hfh, p435_G_apply, hxu u, hxu v]
    linear_combination
      (-(inner ℝ (‖x‖⁻¹ • x) u * inner ℝ (‖x‖⁻¹ • x) v * (1 + c * h ‖x‖))) * hstar ‖x‖
  · intro x hx
    refine p435_dist (fun x => p435_G c h m x) a hGc.continuous.continuousOn ?_ ?_ ?_ x hx
    · intro y _ w
      show (inner ℝ y w) ^ 2 ≤ p435_G c h m y w w * ‖y‖ ^ 2
      rw [p435_G_key c h m hstar y w]
      nlinarith [mul_nonneg (sq_nonneg (c * h ‖y‖)) (sub_nonneg.mpr (p435_cs y w))]
    · intro y hy w
      show 0 ≤ p435_G c h m y w w
      by_cases hw : w = 0
      · subst hw
        simp only [map_zero, le_refl]
      · exact (hposdef y hy w hw).le
    · intro x' _ s _
      show p435_G c h m (s • x') x' x' = ‖x'‖ ^ 2
      rw [p435_G_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have ht2 : ‖s • x'‖ ^ 2 = s ^ 2 * ‖x'‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have e := hstar ‖s • x'‖
      rw [ht2] at e
      linear_combination (-(‖x'‖ ^ 2 * (1 + c * h ‖s • x'‖))) * e

theorem p435_backward (n : ℕ) (a : ℝ) (f : ℝ → ℝ) (g : OMA.S_mo_221454.E n → OMA.S_mo_221454.Form n)
    (ha : 0 < a) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hf0 : f 0 = 0) (hfpos : ∀ t ∈ Set.Ioo 0 a, 0 < f t)
    (φ ψ : OMA.S_mo_221454.E n → OMA.S_mo_221454.E n) (c : ℝ) (hφψ : OMA.S_mo_221454.angularChange φ ψ) (hc1 : c * deriv f 0 = 1)
    (heven : ∀ k : ℕ, iteratedDeriv (2 * k) f 0 = 0)
    (hround : ∀ θ ∈ OMA.S_mo_221454.sphere n, ∀ u v, inner ℝ θ u = 0 → inner ℝ θ v = 0 →
      OMA.S_mo_221454.angularPullback g φ θ u v = c ^ 2 * inner ℝ u v) :
    OMA.S_mo_221454.hasSmoothTip f g := by
  have hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p435_T f) := p435_T_contDiff f hf
  have hTh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p435_T (p435_T f)) := p435_T_contDiff _ hh
  have hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p435_T (p435_T (p435_T f))) := p435_T_contDiff _ hTh
  have hf_eq : ∀ t, f t = t * p435_T f t := fun t => by
    have e := p435_T_eq f hf t
    rw [hf0, zero_add] at e
    exact e
  have hodd_h : ∀ k : ℕ, iteratedDeriv (2 * k + 1) (p435_T f) 0 = 0 := fun k => by
    apply p435_T_iter0 f hf
    have e := heven (k + 1)
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring] at e
    exact e
  have hh0 : p435_T f 0 = deriv f 0 := p435_T_zero f
  have hTh0 : p435_T (p435_T f) 0 = 0 := by
    rw [p435_T_zero]
    have e := hodd_h 0
    rw [Nat.mul_zero, Nat.zero_add, iteratedDeriv_one] at e
    exact e
  have hh_eq : ∀ t, p435_T f t = deriv f 0 + t * p435_T (p435_T f) t := fun t => by
    have e := p435_T_eq (p435_T f) hh t
    rw [hh0] at e
    exact e
  have hTh_eq : ∀ t, p435_T (p435_T f) t = t * p435_T (p435_T (p435_T f)) t := fun t => by
    have e := p435_T_eq (p435_T (p435_T f)) hTh t
    rw [hTh0, zero_add] at e
    exact e
  have hodd_m : ∀ k : ℕ, iteratedDeriv (2 * k + 1) (p435_T (p435_T (p435_T f))) 0 = 0 :=
    fun k => by
      apply p435_T_iter0 _ hTh
      apply p435_T_iter0 _ hh
      have e := hodd_h (k + 1)
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring] at e
      exact e
  have hstar : ∀ t : ℝ, 1 - c * p435_T f t = -c * t ^ 2 * p435_T (p435_T (p435_T f)) t :=
    fun t => by
      rw [hh_eq t, hTh_eq t]
      linear_combination (-1 : ℝ) * hc1
  exact p435_backward_core n a f g ha hfpos φ ψ c hφψ hround (p435_T f)
    (p435_T (p435_T (p435_T f))) hf_eq (by rw [hh0]; exact hc1) hstar
    (p435_radial _ hh hodd_h) (p435_radial _ hm hodd_m)

theorem p435_inner1 (x y : OMA.S_mo_221454.E 0) : inner ℝ x y = x 0 * y 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [RCLike.inner_apply, conj_trivial]
  try ring

theorem p435_tan1 (θ u : OMA.S_mo_221454.E 0) (hθ : ‖θ‖ = 1) : OMA.S_mo_221454.tangentPart θ u = 0 := by
  have h1 : θ 0 * θ 0 = 1 := by
    have e := real_inner_self_eq_norm_sq θ
    rw [p435_inner1, hθ, one_pow] at e
    exact e
  unfold OMA.S_mo_221454.tangentPart
  ext i
  have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  subst hi
  rw [p435_inner1]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
  linear_combination (-(u 0)) * h1

theorem p435_prod1 (θ u v : OMA.S_mo_221454.E 0) (hθ : ‖θ‖ = 1) :
    inner ℝ θ u * inner ℝ θ v = inner ℝ u v := by
  have h1 : θ 0 * θ 0 = 1 := by
    have e := real_inner_self_eq_norm_sq θ
    rw [p435_inner1, hθ, one_pow] at e
    exact e
  rw [p435_inner1, p435_inner1, p435_inner1]
  linear_combination (u 0 * v 0) * h1

theorem p435_n0 (f : ℝ → ℝ) (g : OMA.S_mo_221454.E 0 → OMA.S_mo_221454.Form 0) : OMA.S_mo_221454.hasSmoothTip f g := by
  refine ⟨id, id, 1, fun _ => (innerSL ℝ : OMA.S_mo_221454.E 0 →L[ℝ] OMA.S_mo_221454.E 0 →L[ℝ] ℝ),
    ⟨contDiff_id, contDiff_id, fun x hx => hx, fun x hx => hx, fun x _ => rfl, fun x _ => rfl⟩,
    one_pos, contDiffOn_const, ?_, ?_, ?_⟩
  · intro x _
    refine ⟨fun u v => ?_, fun u hu => ?_⟩
    · show inner ℝ u v = inner ℝ v u
      exact real_inner_comm v u
    · show 0 < inner ℝ u u
      exact real_inner_self_pos.mpr hu
  · intro x _ hx0 u v
    have hρ : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    have hθn : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hρ]
    show inner ℝ u v = inner ℝ (‖x‖⁻¹ • x) u * inner ℝ (‖x‖⁻¹ • x) v +
      (f ‖x‖ / ‖x‖) ^ 2 * (g (id (‖x‖⁻¹ • x))
        (fderiv ℝ id (‖x‖⁻¹ • x) (OMA.S_mo_221454.tangentPart (‖x‖⁻¹ • x) u))
        (fderiv ℝ id (‖x‖⁻¹ • x) (OMA.S_mo_221454.tangentPart (‖x‖⁻¹ • x) v)))
    rw [p435_tan1 _ u hθn, p435_tan1 _ v hθn, p435_prod1 _ u v hθn]
    simp only [map_zero, mul_zero, add_zero]
  · intro x hx
    refine p435_dist (fun _ => (innerSL ℝ : OMA.S_mo_221454.E 0 →L[ℝ] OMA.S_mo_221454.E 0 →L[ℝ] ℝ)) 1 continuousOn_const
      ?_ ?_ ?_ x hx
    · intro y _ w
      show (inner ℝ y w) ^ 2 ≤ inner ℝ w w * ‖y‖ ^ 2
      rw [real_inner_self_eq_norm_sq]
      exact p435_cs y w
    · intro y _ w
      show 0 ≤ inner ℝ w w
      exact real_inner_self_nonneg
    · intro x' _ s _
      show inner ℝ x' x' = ‖x'‖ ^ 2
      exact real_inner_self_eq_norm_sq x'

-- MODULE 5: jets at 0
theorem p435_jet (k : ℕ) : ∀ (u w : ℝ → ℝ) (δ : ℝ), 0 < δ →
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u (Set.Ioo (-δ) δ) →
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w (Set.Ioo (-δ) δ) →
    (∀ t ∈ Set.Ioo 0 δ, u t = w t) → iteratedDeriv k u 0 = iteratedDeriv k w 0 := by
  induction k with
  | zero =>
    intro u w δ hδ hu hw h
    simp only [iteratedDeriv_zero]
    have h0 : (0:ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
    have hu0 : ContinuousAt u 0 := hu.continuousOn.continuousAt (Ioo_mem_nhds h0.1 h0.2)
    have hw0 : ContinuousAt w 0 := hw.continuousOn.continuousAt (Ioo_mem_nhds h0.1 h0.2)
    have t1 : Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds (u 0)) :=
      hu0.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds (w 0)) := by
      refine (hw0.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      have hmem : Set.Ioo (0:ℝ) δ ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT hδ
      filter_upwards [hmem] with t ht using (h t ht).symm
    exact tendsto_nhds_unique t1 t2
  | succ k ih =>
    intro u w δ hδ hu hw h
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    refine ih (deriv u) (deriv w) δ hδ (hu.deriv_of_isOpen isOpen_Ioo le_rfl)
      (hw.deriv_of_isOpen isOpen_Ioo le_rfl) ?_
    intro t ht
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using h s hs

theorem p435_odd_jet (w : ℝ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hodd : ∀ t ∈ Set.Ioo (-δ) δ, w (-t) = -w t) (k : ℕ) :
    iteratedDeriv (2 * k) w 0 = 0 := by
  have h1 : w =ᶠ[nhds 0] fun t => -w (-t) := by
    filter_upwards [Ioo_mem_nhds (by linarith : -δ < 0) hδ] with t ht
    rw [hodd t ht, neg_neg]
  have h2 := h1.iteratedDeriv_eq (2 * k)
  rw [iteratedDeriv_fun_neg, iteratedDeriv_comp_neg, neg_zero, pow_mul, neg_one_sq, one_pow,
    one_smul] at h2
  linarith

-- MODULE 6: the direction (=>)
theorem p435_slope (f : ℝ → ℝ) (hf : DifferentiableAt ℝ f 0) (hf0 : f 0 = 0) :
    Filter.Tendsto (fun t => f t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv f 0)) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp hf.hasDerivAt
  have h2 : (fun t : ℝ => t⁻¹ • (f (0 + t) - f 0)) = fun t => f t / t := by
    funext t
    rw [zero_add, hf0, sub_zero, smul_eq_mul, inv_mul_eq_div]
  rw [h2] at h
  exact h.mono_left (nhdsWithin_mono 0 (fun t ht => (Set.mem_Ioi.mp ht).ne'))

theorem p435_ray (n : ℕ) (f : ℝ → ℝ) (g : OMA.S_mo_221454.E n → OMA.S_mo_221454.Form n) (φ : OMA.S_mo_221454.E n → OMA.S_mo_221454.E n) (r : ℝ)
    (G : OMA.S_mo_221454.E n → OMA.S_mo_221454.Form n)
    (hpolar : ∀ x ∈ Metric.ball (0 : OMA.S_mo_221454.E n) r, x ≠ 0 → ∀ u v,
      G x u v = OMA.S_mo_221454.polarForm f g φ x u v)
    (θ : OMA.S_mo_221454.E n) (hθ : ‖θ‖ = 1) (t : ℝ) (ht0 : 0 < t) (htr : t < r) (u v : OMA.S_mo_221454.E n) :
    G (t • θ) u v = inner ℝ θ u * inner ℝ θ v +
      (f t / t) ^ 2 * OMA.S_mo_221454.angularPullback g φ θ (OMA.S_mo_221454.tangentPart θ u) (OMA.S_mo_221454.tangentPart θ v) := by
  have hnorm : ‖t • θ‖ = t := by
    rw [norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_pos ht0]
  have hx : t • θ ∈ Metric.ball (0 : OMA.S_mo_221454.E n) r := by
    rw [Metric.mem_ball, dist_zero_right, hnorm]
    exact htr
  have hx0 : t • θ ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm]
    exact ht0.ne'
  have hdir : ‖t • θ‖⁻¹ • (t • θ) = θ := by
    rw [hnorm, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
  rw [hpolar _ hx hx0 u v]
  show inner ℝ (‖t • θ‖⁻¹ • (t • θ)) u * inner ℝ (‖t • θ‖⁻¹ • (t • θ)) v +
    (f ‖t • θ‖ / ‖t • θ‖) ^ 2 * OMA.S_mo_221454.angularPullback g φ (‖t • θ‖⁻¹ • (t • θ))
      (OMA.S_mo_221454.tangentPart (‖t • θ‖⁻¹ • (t • θ)) u) (OMA.S_mo_221454.tangentPart (‖t • θ‖⁻¹ • (t • θ)) v) = _
  rw [hdir, hnorm]

theorem p435_lim (n : ℕ) (f : ℝ → ℝ) (g : OMA.S_mo_221454.E n → OMA.S_mo_221454.Form n) (φ : OMA.S_mo_221454.E n → OMA.S_mo_221454.E n) (r : ℝ)
    (G : OMA.S_mo_221454.E n → OMA.S_mo_221454.Form n) (hr : 0 < r) (hG : ContinuousOn G (Metric.ball 0 r))
    (hfd : DifferentiableAt ℝ f 0) (hf0 : f 0 = 0)
    (hpolar : ∀ x ∈ Metric.ball (0 : OMA.S_mo_221454.E n) r, x ≠ 0 → ∀ u v,
      G x u v = OMA.S_mo_221454.polarForm f g φ x u v)
    (θ : OMA.S_mo_221454.E n) (hθ : ‖θ‖ = 1) (u v : OMA.S_mo_221454.E n) :
    G 0 u v = inner ℝ θ u * inner ℝ θ v +
      (deriv f 0) ^ 2 * OMA.S_mo_221454.angularPullback g φ θ (OMA.S_mo_221454.tangentPart θ u) (OMA.S_mo_221454.tangentPart θ v) := by
  have hG0 : ContinuousAt G 0 := hG.continuousAt (Metric.ball_mem_nhds 0 hr)
  have hc : ContinuousAt (fun t : ℝ => G (t • θ)) 0 := by
    have h1 : ContinuousAt (fun t : ℝ => t • θ) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have h2 : ContinuousAt G ((fun t : ℝ => t • θ) 0) := by
      show ContinuousAt G ((0:ℝ) • θ)
      rw [zero_smul]
      exact hG0
    exact ContinuousAt.comp (f := fun t : ℝ => t • θ) (g := G) h2 h1
  have hc2 : ContinuousAt (fun t : ℝ => G (t • θ) u v) 0 :=
    (hc.clm_apply continuousAt_const).clm_apply continuousAt_const
  have t1 : Filter.Tendsto (fun t : ℝ => G (t • θ) u v) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (G 0 u v)) := by
    have h3 : Filter.Tendsto (fun t : ℝ => G (t • θ) u v) (nhds 0)
        (nhds (G ((0:ℝ) • θ) u v)) := hc2.tendsto
    rw [zero_smul] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have t2 : Filter.Tendsto (fun t : ℝ => G (t • θ) u v) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (inner ℝ θ u * inner ℝ θ v + (deriv f 0) ^ 2 *
        OMA.S_mo_221454.angularPullback g φ θ (OMA.S_mo_221454.tangentPart θ u) (OMA.S_mo_221454.tangentPart θ v))) := by
    have h4 := (((p435_slope f hfd hf0).pow 2).mul_const
      (OMA.S_mo_221454.angularPullback g φ θ (OMA.S_mo_221454.tangentPart θ u) (OMA.S_mo_221454.tangentPart θ v))).const_add
      (inner ℝ θ u * inner ℝ θ v)
    refine h4.congr' ?_
    have hmem : Set.Ioo (0:ℝ) r ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT hr
    filter_upwards [hmem] with t ht
    exact (p435_ray n f g φ r G hpolar θ hθ t ht.1 ht.2 u v).symm
  exact tendsto_nhds_unique t1 t2

theorem p435_G0_diag (n : ℕ) (f : ℝ → ℝ) (g : OMA.S_mo_221454.E n → OMA.S_mo_221454.Form n) (φ : OMA.S_mo_221454.E n → OMA.S_mo_221454.E n) (r : ℝ)
    (G : OMA.S_mo_221454.E n → OMA.S_mo_221454.Form n) (hr : 0 < r) (hG : ContinuousOn G (Metric.ball 0 r))
    (hfd : DifferentiableAt ℝ f 0) (hf0 : f 0 = 0)
    (hpolar : ∀ x ∈ Metric.ball (0 : OMA.S_mo_221454.E n) r, x ≠ 0 → ∀ u v,
      G x u v = OMA.S_mo_221454.polarForm f g φ x u v) (w : OMA.S_mo_221454.E n) :
    G 0 w w = ‖w‖ ^ 2 := by
  by_cases hw : w = 0
  · subst hw
    rw [map_zero, norm_zero]
    norm_num
  · have hρ : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hθ : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hρ]
    have e := p435_lim n f g φ r G hr hG hfd hf0 hpolar (‖w‖⁻¹ • w) hθ w w
    have hin : inner ℝ (‖w‖⁻¹ • w) w = ‖w‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
        inv_mul_cancel₀ hρ, one_mul]
    have hP : OMA.S_mo_221454.tangentPart (‖w‖⁻¹ • w) w = 0 := by
      unfold OMA.S_mo_221454.tangentPart
      rw [hin, smul_smul, mul_inv_cancel₀ hρ, one_smul, sub_self]
    have hK : OMA.S_mo_221454.angularPullback g φ (‖w‖⁻¹ • w) 0 0 = 0 := by
      unfold OMA.S_mo_221454.angularPullback
      simp only [map_zero]
    rw [hP, hin, hK, mul_zero, add_zero] at e
    rw [e]
    ring

theorem p435_tangent (n : ℕ) (f : ℝ → ℝ) (g : OMA.S_mo_221454.E n → OMA.S_mo_221454.Form n) (φ : OMA.S_mo_221454.E n → OMA.S_mo_221454.E n) (r : ℝ)
    (G : OMA.S_mo_221454.E n → OMA.S_mo_221454.Form n) (hr : 0 < r) (hG : ContinuousOn G (Metric.ball 0 r))
    (hfd : DifferentiableAt ℝ f 0) (hf0 : f 0 = 0)
    (hpolar : ∀ x ∈ Metric.ball (0 : OMA.S_mo_221454.E n) r, x ≠ 0 → ∀ u v,
      G x u v = OMA.S_mo_221454.polarForm f g φ x u v)
    (hsym0 : ∀ u v, G 0 u v = G 0 v u)
    (θ : OMA.S_mo_221454.E n) (hθ : ‖θ‖ = 1) (u v : OMA.S_mo_221454.E n) (hu : inner ℝ θ u = 0) (hv : inner ℝ θ v = 0) :
    inner ℝ u v = (deriv f 0) ^ 2 * OMA.S_mo_221454.angularPullback g φ θ u v := by
  have e := p435_lim n f g φ r G hr hG hfd hf0 hpolar θ hθ u v
  have hPu : OMA.S_mo_221454.tangentPart θ u = u := by
    unfold OMA.S_mo_221454.tangentPart
    rw [hu, zero_smul, sub_zero]
  have hPv : OMA.S_mo_221454.tangentPart θ v = v := by
    unfold OMA.S_mo_221454.tangentPart
    rw [hv, zero_smul, sub_zero]
  rw [hPu, hPv, hu, hv, mul_zero, zero_add] at e
  have d1 := p435_G0_diag n f g φ r G hr hG hfd hf0 hpolar (u + v)
  have d2 := p435_G0_diag n f g φ r G hr hG hfd hf0 hpolar u
  have d3 := p435_G0_diag n f g φ r G hr hG hfd hf0 hpolar v
  simp only [map_add, _root_.add_apply] at d1
  rw [norm_add_sq_real] at d1
  have d4 := hsym0 u v
  linarith

theorem p435_exists_tangent (n : ℕ) (hn : n ≠ 0) (θ : OMA.S_mo_221454.E n) :
    ∃ u : OMA.S_mo_221454.E n, inner ℝ θ u = 0 ∧ u ≠ 0 := by
  have hlt : Module.finrank ℝ ℝ < Module.finrank ℝ (OMA.S_mo_221454.E n) := by
    rw [Module.finrank_self, finrank_euclideanSpace_fin]
    omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt
    (f := (innerSL ℝ θ : OMA.S_mo_221454.E n →L[ℝ] ℝ).toLinearMap) hlt
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨u, ?_, hu0⟩
  have h := LinearMap.mem_ker.mp hu
  simpa only [ContinuousLinearMap.coe_coe, innerSL_apply_apply] using h

theorem p435_even (n : ℕ) (f : ℝ → ℝ) (g : OMA.S_mo_221454.E n → OMA.S_mo_221454.Form n) (φ : OMA.S_mo_221454.E n → OMA.S_mo_221454.E n) (r : ℝ)
    (G : OMA.S_mo_221454.E n → OMA.S_mo_221454.Form n) (a : ℝ) (ha : 0 < a) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hfpos : ∀ t ∈ Set.Ioo 0 a, 0 < f t) (hr : 0 < r)
    (hGs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G (Metric.ball 0 r))
    (hpos : ∀ x ∈ Metric.ball (0 : OMA.S_mo_221454.E n) r, ∀ u, u ≠ 0 → 0 < G x u u)
    (hpolar : ∀ x ∈ Metric.ball (0 : OMA.S_mo_221454.E n) r, x ≠ 0 → ∀ u v,
      G x u v = OMA.S_mo_221454.polarForm f g φ x u v)
    (d : ℝ) (hd : 0 < d)
    (hD : ∀ θ : OMA.S_mo_221454.E n, ‖θ‖ = 1 → ∀ u, inner ℝ θ u = 0 →
      ‖u‖ ^ 2 = d ^ 2 * OMA.S_mo_221454.angularPullback g φ θ u u)
    (θ u : OMA.S_mo_221454.E n) (hθ : ‖θ‖ = 1) (hu : inner ℝ θ u = 0) (hu0 : u ≠ 0) (k : ℕ) :
    iteratedDeriv (2 * k) f 0 = 0 := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hd' : d ≠ 0 := hd.ne'
  have hun' : ‖u‖ ≠ 0 := hun.ne'
  have hval : ∀ θ' : OMA.S_mo_221454.E n, ‖θ'‖ = 1 → inner ℝ θ' u = 0 → ∀ t ∈ Set.Ioo 0 r,
      G (t • θ') u u = (f t / t * (‖u‖ / d)) ^ 2 := by
    intro θ' h1 h2 t ht
    have hPu : OMA.S_mo_221454.tangentPart θ' u = u := by
      unfold OMA.S_mo_221454.tangentPart
      rw [h2, zero_smul, sub_zero]
    rw [p435_ray n f g φ r G hpolar θ' h1 t ht.1 ht.2 u u, hPu, h2]
    have e := hD θ' h1 u h2
    have e2 : OMA.S_mo_221454.angularPullback g φ θ' u u = ‖u‖ ^ 2 / d ^ 2 := by
      rw [e]
      field_simp
    rw [e2]
    ring
  have hΦdef : ∀ t : ℝ, |t| < r → t • θ ∈ Metric.ball (0 : OMA.S_mo_221454.E n) r := fun t ht => by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, hθ, mul_one, Real.norm_eq_abs]
    exact ht
  have hΦs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => G (t • θ) u u) (Set.Ioo (-r) r) := by
    have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => G (t • θ)) (Set.Ioo (-r) r) :=
      hGs.comp (contDiff_id.smul contDiff_const).contDiffOn
        (fun t ht => hΦdef t (abs_lt.mpr ht))
    exact (h1.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hΦpos : ∀ t ∈ Set.Ioo (-r) r, 0 < G (t • θ) u u := fun t ht =>
    hpos _ (hΦdef t (abs_lt.mpr ht)) u hu0
  have hposcase : ∀ t ∈ Set.Ioo 0 r, G ((-t) • θ) u u = G (t • θ) u u := by
    intro t ht
    have e1 := hval θ hθ hu t ht
    have e2 := hval (-θ) (by rw [norm_neg]; exact hθ)
      (by rw [inner_neg_left, hu, neg_zero]) t ht
    rw [smul_neg, ← neg_smul] at e2
    rw [e1, e2]
  have hΦeven : ∀ t ∈ Set.Ioo (-r) r, G ((-t) • θ) u u = G (t • θ) u u := by
    intro t ht
    rcases lt_trichotomy t 0 with h | h | h
    · have e := hposcase (-t) ⟨by linarith, by linarith [ht.1]⟩
      rw [neg_neg] at e
      exact e.symm
    · subst h
      rw [neg_zero]
    · exact hposcase t ⟨h, ht.2⟩
  have hws : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun t : ℝ => t * Real.sqrt (G (t • θ) u u) * (d / ‖u‖)) (Set.Ioo (-r) r) :=
    (contDiffOn_id.mul (hΦs.sqrt (fun t ht => (hΦpos t ht).ne'))).mul contDiffOn_const
  have hwodd : ∀ t ∈ Set.Ioo (-r) r,
      (fun t : ℝ => t * Real.sqrt (G (t • θ) u u) * (d / ‖u‖)) (-t) =
        -((fun t : ℝ => t * Real.sqrt (G (t • θ) u u) * (d / ‖u‖)) t) := by
    intro t ht
    show -t * Real.sqrt (G ((-t) • θ) u u) * (d / ‖u‖) =
      -(t * Real.sqrt (G (t • θ) u u) * (d / ‖u‖))
    rw [hΦeven t ht]
    ring
  have hwf : ∀ t ∈ Set.Ioo 0 (min a r),
      f t = (fun t : ℝ => t * Real.sqrt (G (t • θ) u u) * (d / ‖u‖)) t := by
    intro t ht
    have hta : t < a := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have htr : t < r := lt_of_lt_of_le ht.2 (min_le_right _ _)
    have hft := hfpos t ⟨ht.1, hta⟩
    have ht0 : t ≠ 0 := ht.1.ne'
    show f t = t * Real.sqrt (G (t • θ) u u) * (d / ‖u‖)
    rw [hval θ hθ hu t ⟨ht.1, htr⟩,
      Real.sqrt_sq (mul_nonneg (div_nonneg hft.le ht.1.le) (div_nonneg hun.le hd.le))]
    field_simp
  have hδ : 0 < min a r := lt_min ha hr
  have hsub : Set.Ioo (-(min a r)) (min a r) ⊆ Set.Ioo (-r) r := fun t ht =>
    ⟨by linarith [ht.1, min_le_right a r], by linarith [ht.2, min_le_right a r]⟩
  have hj := p435_jet (2 * k) f (fun t : ℝ => t * Real.sqrt (G (t • θ) u u) * (d / ‖u‖))
    (min a r) hδ hf.contDiffOn (hws.mono hsub) hwf
  rw [hj]
  exact p435_odd_jet _ r hr hwodd k

theorem p435_forward (n : ℕ) (a : ℝ) (f : ℝ → ℝ) (g : OMA.S_mo_221454.E n → OMA.S_mo_221454.Form n)
    (ha : 0 < a) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hf0 : f 0 = 0) (hfpos : ∀ t ∈ Set.Ioo 0 a, 0 < f t)
    (hn : n ≠ 0) (h : OMA.S_mo_221454.hasSmoothTip f g) :
    ∃ (φ ψ : OMA.S_mo_221454.E n → OMA.S_mo_221454.E n) (c : ℝ),
      OMA.S_mo_221454.angularChange φ ψ ∧ 0 < c ∧ c * deriv f 0 = 1 ∧
      (∀ k : ℕ, iteratedDeriv (2 * k) f 0 = 0) ∧
      ∀ θ ∈ OMA.S_mo_221454.sphere n, ∀ u v, inner ℝ θ u = 0 → inner ℝ θ v = 0 →
        OMA.S_mo_221454.angularPullback g φ θ u v = c ^ 2 * inner ℝ u v := by
  obtain ⟨φ, ψ, r, G, hφψ, hr, hGs, hsp, hpolar, _⟩ := h
  have hfd : DifferentiableAt ℝ f 0 := (contDiff_infty_iff_deriv.mp hf).1 0
  have hG : ContinuousOn G (Metric.ball 0 r) := hGs.continuousOn
  have h0 : (0 : OMA.S_mo_221454.E n) ∈ Metric.ball (0 : OMA.S_mo_221454.E n) r := Metric.mem_ball_self hr
  have hsym0 := (hsp 0 h0).1
  have hD : ∀ θ : OMA.S_mo_221454.E n, ‖θ‖ = 1 → ∀ u v, inner ℝ θ u = 0 → inner ℝ θ v = 0 →
      inner ℝ u v = (deriv f 0) ^ 2 * OMA.S_mo_221454.angularPullback g φ θ u v := fun θ hθ u v hu hv =>
    p435_tangent n f g φ r G hr hG hfd hf0 hpolar hsym0 θ hθ u v hu hv
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : OMA.S_mo_221454.E n, ‖θ₀‖ = 1 :=
    ⟨EuclideanSpace.single 0 1, by rw [PiLp.norm_single, norm_one]⟩
  obtain ⟨u₀, hu₀, hu₀0⟩ := p435_exists_tangent n hn θ₀
  have hd0 : deriv f 0 ≠ 0 := by
    intro hz
    have e := hD θ₀ hθ₀ u₀ u₀ hu₀ hu₀
    rw [hz, real_inner_self_eq_norm_sq, zero_pow two_ne_zero, zero_mul] at e
    exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu₀0)) e
  have hd1 : 0 ≤ deriv f 0 := by
    refine ge_of_tendsto (p435_slope f hfd hf0) ?_
    have hmem : Set.Ioo (0:ℝ) a ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT ha
    filter_upwards [hmem] with t ht
    exact (div_pos (hfpos t ht) ht.1).le
  have hd : 0 < deriv f 0 := lt_of_le_of_ne hd1 (Ne.symm hd0)
  refine ⟨φ, ψ, (deriv f 0)⁻¹, hφψ, inv_pos.mpr hd, inv_mul_cancel₀ hd0, ?_, ?_⟩
  · intro k
    refine p435_even n f g φ r G a ha hf hfpos hr hGs (fun x hx => (hsp x hx).2) hpolar
      (deriv f 0) hd ?_ θ₀ u₀ hθ₀ hu₀ hu₀0 k
    intro θ hθ u hu
    have e := hD θ hθ u u hu hu
    rw [real_inner_self_eq_norm_sq] at e
    exact e
  · intro θ hθ u v hu hv
    have hθ' : ‖θ‖ = 1 := by
      unfold OMA.S_mo_221454.sphere at hθ
      exact mem_sphere_zero_iff_norm.mp hθ
    have e := hD θ hθ' u v hu hv
    rw [e]
    field_simp

end Mo221454Corrected

open OMA.S_mo_221454 Mo221454Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_221454.main := by
  intro n a f g ha hf hf0 hfpos _ _ _
  constructor
  · intro h
    by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr (p435_forward n a f g ha hf hf0 hfpos hn h)
  · rintro (hn | ⟨φ, ψ, c, hφψ, _, hc1, heven, hround⟩)
    · subst hn
      exact p435_n0 f g
    · exact p435_backward n a f g ha hf hf0 hfpos φ ψ c hφψ hc1 heven hround
