import OMAStatements.S_mo_229849

import Mathlib

/-!
# MathOverflow 229849 with an invertible differential at the centre: the six arcs cannot be straightened

The example is the one attributed to A. Henriques in issue 355149. Let α = √((√5 − 1)/2), so α² + α⁴ = 1, and
a₀(t) = αt + iα²t², a₃ = −a₀, a_i(t) = t·direction i for i = 1, 2, 4, 5. Written as a_i(t) = direction i · b_i(t)
(`p327_a`), all six are arcs, with initial tangents along direction i (u = 1), and their images of (0, 1] lie
in six pairwise disjoint regions `p327_Q i`; so `Pizza a` holds (`p327_pizza`).
Suppose F is C² on the disk, with injective differential at 0, and maps a₀ onto [0, 1] and a₃ onto [−1, 0].
Then φ = Im F vanishes on both half-parabolas t ↦ ±(αt + iα²t²), which together form the curve y = x|x|.
Differentiating φ along each branch twice at t = 0 gives D²φ(0)(α, α) ± 2α²·Dφ(0)(i) = 0, hence Dφ(0)(i) = 0, and
also Dφ(0)(1) = 0 (`p327_core`). So DF(0) maps 1 and i to real numbers r and s and kills s·1 − r·i; injectivity
forces r = s = 0, so DF(0)(1) = 0, a contradiction.
Of the existential body only the regularity of F, the new conjunct and the image conditions for i = 0 and i = 3
are used.
-/

namespace Mo229849Corrected
open OMA.S_mo_229849

/-! ### Module 2: the analytic core -/

/-- A real function vanishing on a set with unique differentials has zero derivative at
every point of that set. -/
theorem p327_deriv_zero {f : ℝ → ℝ} {S : Set ℝ} (hS : UniqueDiffOn ℝ S) {t D : ℝ} (ht : t ∈ S)
    (hz : ∀ y ∈ S, f y = 0) (hD : HasDerivAt f D t) : D = 0 :=
  UniqueDiffWithinAt.eq_deriv S (hS t ht) (HasDerivAt.hasDerivWithinAt hD)
    (HasDerivWithinAt.congr (hasDerivWithinAt_const t S (0 : ℝ)) hz (hz t ht))

/-- The real line included in the complex plane has derivative `1`. -/
theorem p327_ofReal_hasDerivAt (t : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := by
  have h := HasDerivAt.ofReal_comp (hasDerivAt_id t)
  simpa only [id, Complex.ofReal_one] using h

/-- Derivative of the quadratic curve `y ↦ y v + y² e`. -/
theorem p327_curve_hasDerivAt (v e : ℂ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) * v + (y : ℂ) * (y : ℂ) * e) (v + (t : ℂ) * (2 * e)) t := by
  have h1 := p327_ofReal_hasDerivAt t
  have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) * v + (y : ℂ) * (y : ℂ) * e)
      (1 * v + (1 * (t : ℂ) + (t : ℂ) * 1) * e) t :=
    HasDerivAt.fun_add (HasDerivAt.mul_const h1 v)
      (HasDerivAt.mul_const (HasDerivAt.fun_mul h1 h1) e)
  exact HasDerivAt.congr_deriv h2 (by ring)

/-- Derivative of the velocity `y ↦ v + y (2 e)` of the quadratic curve. -/
theorem p327_vel_hasDerivAt (v e : ℂ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => v + (y : ℂ) * (2 * e)) (2 * e) t := by
  have h2 : HasDerivAt (fun y : ℝ => v + (y : ℂ) * (2 * e)) (1 * (2 * e)) t :=
    HasDerivAt.const_add v (HasDerivAt.mul_const (p327_ofReal_hasDerivAt t) (2 * e))
  exact HasDerivAt.congr_deriv h2 (by ring)

/-- Core: if `φ` vanishes along the quadratic curve `t ↦ t v + t² e` for `t` in a set `S ∋ 0` with
unique differentials, `φ` is differentiable along the curve and `Dφ` is differentiable at `0`, then
`Dφ(0) v = 0` and `D²φ(0)(v, v) + Dφ(0)(2 e) = 0`. -/
theorem p327_core (φ : ℂ → ℝ) (v e : ℂ) (S : Set ℝ) (hS : UniqueDiffOn ℝ S) (h0 : (0 : ℝ) ∈ S)
    (hφ : ∀ t ∈ S, DifferentiableAt ℝ φ ((t : ℂ) * v + (t : ℂ) * (t : ℂ) * e))
    (hG : DifferentiableAt ℝ (fderiv ℝ φ) 0)
    (hz : ∀ t ∈ S, φ ((t : ℂ) * v + (t : ℂ) * (t : ℂ) * e) = 0) :
    fderiv ℝ φ 0 v = 0 ∧ fderiv ℝ (fderiv ℝ φ) 0 v v + fderiv ℝ φ 0 (2 * e) = 0 := by
  have hP : ∀ t ∈ S,
      fderiv ℝ φ ((t : ℂ) * v + (t : ℂ) * (t : ℂ) * e) (v + (t : ℂ) * (2 * e)) = 0 := by
    intro t ht
    have h1 : HasDerivAt (fun y : ℝ => φ ((y : ℂ) * v + (y : ℂ) * (y : ℂ) * e))
        (fderiv ℝ φ ((t : ℂ) * v + (t : ℂ) * (t : ℂ) * e) (v + (t : ℂ) * (2 * e))) t :=
      HasFDerivAt.comp_hasDerivAt t (DifferentiableAt.hasFDerivAt (hφ t ht))
        (p327_curve_hasDerivAt v e t)
    exact p327_deriv_zero hS ht hz h1
  have hc0 : ((0 : ℝ) : ℂ) * v + ((0 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * e = 0 := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
  have hv0 : v + ((0 : ℝ) : ℂ) * (2 * e) = v := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
  constructor
  · have h := hP 0 h0
    rwa [hc0, hv0] at h
  · have hG' : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) 0)
        (((0 : ℝ) : ℂ) * v + ((0 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * e) := by
      rw [hc0]; exact DifferentiableAt.hasFDerivAt hG
    have h1 : HasDerivAt (fun y : ℝ => fderiv ℝ φ ((y : ℂ) * v + (y : ℂ) * (y : ℂ) * e))
        (fderiv ℝ (fderiv ℝ φ) 0 (v + ((0 : ℝ) : ℂ) * (2 * e))) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 hG' (p327_curve_hasDerivAt v e 0)
    have h2 := HasDerivAt.clm_apply h1 (p327_vel_hasDerivAt v e 0)
    have h3 := p327_deriv_zero hS h0 hP h2
    rwa [hc0, hv0] at h3

/-! ### Module 1: the six arcs and `Pizza` -/

/-- `α = √((√5 − 1)/2)`. -/
noncomputable def p327_al : ℝ := Real.sqrt ((Real.sqrt 5 - 1) / 2)

theorem p327_sqrt5 : (1 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem p327_al_sq : p327_al ^ 2 = (Real.sqrt 5 - 1) / 2 :=
  Real.sq_sqrt (by linarith [p327_sqrt5])

theorem p327_al_pos : 0 < p327_al :=
  Real.sqrt_pos.2 (by linarith [p327_sqrt5])

theorem p327_al_eq : p327_al ^ 2 + p327_al ^ 4 = 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h4 : p327_al ^ 4 = (p327_al ^ 2) ^ 2 := by ring
  rw [h4, p327_al_sq]
  linear_combination (1 / 4 : ℝ) * h5

theorem p327_al_lt : p327_al < 1 := by
  have h1 := p327_al_eq
  have h2 := p327_al_pos
  have h3 : 0 < p327_al ^ 4 := pow_pos h2 4
  by_contra hc
  have h4 : 1 ≤ p327_al := not_lt.1 hc
  have h5 : 1 ≤ p327_al ^ 2 := by nlinarith
  linarith

/-- The quadratic coefficient `α² i` of the parabola. -/
noncomputable def p327_e : ℂ := ((p327_al ^ 2 : ℝ) : ℂ) * Complex.I

/-- The parabola arc `t ↦ α t + i α² t²`. -/
noncomputable def p327_par (t : ℝ) : ℂ :=
  ((t * p327_al : ℝ) : ℂ) + ((t * t * p327_al ^ 2 : ℝ) : ℂ) * Complex.I

theorem p327_mk_re (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]

theorem p327_mk_im (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_add]

theorem p327_mk_re' (x t y : ℝ) : ((x : ℂ) + (t : ℂ) * (2 * ((y : ℂ) * Complex.I))).re = x := by
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Complex.im_ofNat,
    Complex.mul_im, add_zero, zero_mul]

theorem p327_par_re (t : ℝ) : (p327_par t).re = t * p327_al :=
  p327_mk_re _ _

theorem p327_par_im (t : ℝ) : (p327_par t).im = t * t * p327_al ^ 2 :=
  p327_mk_im _ _

theorem p327_par_eq (t : ℝ) :
    p327_par t = (t : ℂ) * (p327_al : ℂ) + (t : ℂ) * (t : ℂ) * p327_e := by
  simp only [p327_par, p327_e, Complex.ofReal_mul]
  ring

theorem p327_par_hasDerivAt (t : ℝ) :
    HasDerivAt p327_par ((p327_al : ℂ) + (t : ℂ) * (2 * p327_e)) t := by
  have he : p327_par = fun y : ℝ => (y : ℂ) * (p327_al : ℂ) + (y : ℂ) * (y : ℂ) * p327_e :=
    funext p327_par_eq
  rw [he]
  exact p327_curve_hasDerivAt (p327_al : ℂ) p327_e t

theorem p327_norm_eq_one {z : ℂ} (h : z.re * z.re + z.im * z.im = 1) : ‖z‖ = 1 := by
  have h2 : ‖z‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; exact h
  have h3 := norm_nonneg z
  nlinarith

theorem p327_norm_lt_one {z : ℂ} (h : z.re * z.re + z.im * z.im < 1) : ‖z‖ < 1 := by
  have h2 : ‖z‖ ^ 2 < 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; exact h
  have h3 := norm_nonneg z
  nlinarith

theorem p327_ofReal_analyticAt {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun t : ℝ => ((f t : ℝ) : ℂ)) x :=
  AnalyticAt.comp (ContinuousLinearMap.analyticAt Complex.ofRealCLM (f x)) hf

theorem p327_par_arc : OMA.S_mo_229849.Arc p327_par := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    have h1 : AnalyticAt ℝ (fun t : ℝ => t * p327_al) x :=
      AnalyticAt.mul analyticAt_id analyticAt_const
    have h2 : AnalyticAt ℝ (fun t : ℝ => t * t * p327_al ^ 2) x :=
      AnalyticAt.mul (AnalyticAt.mul analyticAt_id analyticAt_id) analyticAt_const
    exact AnalyticAt.add (p327_ofReal_analyticAt h1)
      (AnalyticAt.mul (p327_ofReal_analyticAt h2) analyticAt_const)
  · intro s _ t _ h
    have h2 := congrArg Complex.re h
    rw [p327_par_re, p327_par_re] at h2
    exact mul_right_cancel₀ p327_al_pos.ne' h2
  · intro t _ h
    rw [HasDerivAt.deriv (p327_par_hasDerivAt t)] at h
    have h2 := congrArg Complex.re h
    rw [p327_e, p327_mk_re', Complex.zero_re] at h2
    exact p327_al_pos.ne' h2
  · simp only [p327_par, zero_mul, Complex.ofReal_zero, mul_zero, add_zero]
  · apply p327_norm_eq_one
    rw [p327_par_re, p327_par_im]
    have h := p327_al_eq
    nlinarith
  · intro t ht
    apply p327_norm_lt_one
    rw [p327_par_re, p327_par_im]
    have h := p327_al_eq
    have hp := p327_al_pos
    have h2 : 0 < p327_al ^ 2 := pow_pos hp 2
    have h4 : 0 < p327_al ^ 4 := pow_pos hp 4
    have hu : t * t < 1 := by nlinarith [ht.1, ht.2]
    have hu0 : 0 < t * t := mul_pos ht.1 ht.1
    have hA : t * t * p327_al ^ 2 < p327_al ^ 2 := by nlinarith
    have huu : (t * t) * (t * t) < 1 := by nlinarith
    have hB : (t * t) * (t * t) * p327_al ^ 4 < p327_al ^ 4 := by
      nlinarith [mul_pos (sub_pos.2 huu) h4]
    have hE : t * p327_al * (t * p327_al) + t * t * p327_al ^ 2 * (t * t * p327_al ^ 2)
        = t * t * p327_al ^ 2 + (t * t) * (t * t) * p327_al ^ 4 := by ring
    rw [hE]
    linarith

theorem p327_line_arc : OMA.S_mo_229849.Arc (fun t : ℝ => (t : ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    exact p327_ofReal_analyticAt analyticAt_id
  · intro s _ t _ h
    exact Complex.ofReal_injective h
  · intro t _
    rw [HasDerivAt.deriv (p327_ofReal_hasDerivAt t)]
    exact one_ne_zero
  · exact Complex.ofReal_zero
  · show ‖((1 : ℝ) : ℂ)‖ = 1
    rw [Complex.ofReal_one, norm_one]
  · intro t ht
    show ‖(t : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1], ht.2⟩

/-- Multiplying an arc by a unit complex number gives an arc. -/
theorem p327_arc_mul {b : ℝ → ℂ} (hb : OMA.S_mo_229849.Arc b) {d : ℂ} (hd : ‖d‖ = 1) :
    OMA.S_mo_229849.Arc (fun t => d * b t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hd
    exact zero_ne_one hd
  refine ⟨fun x hx => AnalyticAt.mul analyticAt_const (h1 x hx), ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht h
    exact h2 hs ht (mul_left_cancel₀ hd0 h)
  · intro t ht
    rw [deriv_const_mul_field]
    exact mul_ne_zero hd0 (h3 t ht)
  · show d * b 0 = 0
    rw [h4, mul_zero]
  · show ‖d * b 1‖ = 1
    rw [norm_mul, hd, h5, one_mul]
  · intro t ht
    show ‖d * b t‖ < 1
    rw [norm_mul, hd, one_mul]
    exact h6 t ht

/-- The undirected base arcs: the parabola for `i = 0, 3`, the unit segment otherwise. -/
noncomputable def p327_b (i : Fin 6) : ℝ → ℂ :=
  if i = 0 ∨ i = 3 then p327_par else fun t : ℝ => (t : ℂ)

/-- The six arcs of the counterexample. -/
noncomputable def p327_a (i : Fin 6) : ℝ → ℂ :=
  fun t => OMA.S_mo_229849.direction i * p327_b i t

theorem p327_b_arc (i : Fin 6) : OMA.S_mo_229849.Arc (p327_b i) := by
  unfold p327_b
  split_ifs
  · exact p327_par_arc
  · exact p327_line_arc

theorem p327_b_deriv (i : Fin 6) : ∃ c : ℝ, 0 < c ∧ deriv (p327_b i) 0 = (c : ℂ) := by
  unfold p327_b
  split_ifs
  · refine ⟨p327_al, p327_al_pos, ?_⟩
    rw [HasDerivAt.deriv (p327_par_hasDerivAt 0), Complex.ofReal_zero, zero_mul, add_zero]
  · refine ⟨1, one_pos, ?_⟩
    rw [HasDerivAt.deriv (p327_ofReal_hasDerivAt 0), Complex.ofReal_one]

theorem p327_dir_norm (i : Fin 6) : ‖OMA.S_mo_229849.direction i‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem p327_dir_re (i : Fin 6) (k : ℝ) (hk : (i.val : ℝ) = k) :
    (OMA.S_mo_229849.direction i).re = Real.cos (k * Real.pi / 3) := by
  rw [← hk]
  exact Complex.exp_ofReal_mul_I_re _

theorem p327_dir_im (i : Fin 6) (k : ℝ) (hk : (i.val : ℝ) = k) :
    (OMA.S_mo_229849.direction i).im = Real.sin (k * Real.pi / 3) := by
  rw [← hk]
  exact Complex.exp_ofReal_mul_I_im _

theorem p327_val0 : (((0 : Fin 6).val : ℕ) : ℝ) = 0 := by
  show ((0 : ℕ) : ℝ) = 0
  norm_num

theorem p327_val1 : (((1 : Fin 6).val : ℕ) : ℝ) = 1 := by
  show ((1 : ℕ) : ℝ) = 1
  norm_num

theorem p327_val2 : (((2 : Fin 6).val : ℕ) : ℝ) = 2 := by
  show ((2 : ℕ) : ℝ) = 2
  norm_num

theorem p327_val3 : (((3 : Fin 6).val : ℕ) : ℝ) = 3 := by
  show ((3 : ℕ) : ℝ) = 3
  norm_num

theorem p327_val4 : (((4 : Fin 6).val : ℕ) : ℝ) = 4 := by
  show ((4 : ℕ) : ℝ) = 4
  norm_num

theorem p327_val5 : (((5 : Fin 6).val : ℕ) : ℝ) = 5 := by
  show ((5 : ℕ) : ℝ) = 5
  norm_num

theorem p327_dir0 : OMA.S_mo_229849.direction 0 = 1 := by
  apply Complex.ext
  · rw [p327_dir_re 0 0 p327_val0]
    simp only [zero_mul, zero_div, Real.cos_zero, Complex.one_re]
  · rw [p327_dir_im 0 0 p327_val0]
    simp only [zero_mul, zero_div, Real.sin_zero, Complex.one_im]

theorem p327_dir3 : OMA.S_mo_229849.direction 3 = -1 := by
  have h : (3 : ℝ) * Real.pi / 3 = Real.pi := by ring
  apply Complex.ext
  · rw [p327_dir_re 3 3 p327_val3, h, Real.cos_pi, Complex.neg_re, Complex.one_re]
  · rw [p327_dir_im 3 3 p327_val3, h, Real.sin_pi, Complex.neg_im, Complex.one_im, neg_zero]

theorem p327_dir1_re : (OMA.S_mo_229849.direction 1).re = 1 / 2 := by
  have h : (1 : ℝ) * Real.pi / 3 = Real.pi / 3 := by ring
  rw [p327_dir_re 1 1 p327_val1, h, Real.cos_pi_div_three]

theorem p327_dir1_im : (OMA.S_mo_229849.direction 1).im = Real.sqrt 3 / 2 := by
  have h : (1 : ℝ) * Real.pi / 3 = Real.pi / 3 := by ring
  rw [p327_dir_im 1 1 p327_val1, h, Real.sin_pi_div_three]

theorem p327_dir2_re : (OMA.S_mo_229849.direction 2).re = -(1 / 2) := by
  have h : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [p327_dir_re 2 2 p327_val2, h, Real.cos_pi_sub, Real.cos_pi_div_three]

theorem p327_dir2_im : (OMA.S_mo_229849.direction 2).im = Real.sqrt 3 / 2 := by
  have h : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [p327_dir_im 2 2 p327_val2, h, Real.sin_pi_sub, Real.sin_pi_div_three]

theorem p327_dir4_re : (OMA.S_mo_229849.direction 4).re = -(1 / 2) := by
  have h : (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
  rw [p327_dir_re 4 4 p327_val4, h, Real.cos_add_pi, Real.cos_pi_div_three]

theorem p327_dir4_im : (OMA.S_mo_229849.direction 4).im = -(Real.sqrt 3 / 2) := by
  have h : (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
  rw [p327_dir_im 4 4 p327_val4, h, Real.sin_add_pi, Real.sin_pi_div_three]

theorem p327_dir5_re : (OMA.S_mo_229849.direction 5).re = 1 / 2 := by
  have h : (5 : ℝ) * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 := by ring
  rw [p327_dir_re 5 5 p327_val5, h, Real.cos_two_pi_sub, Real.cos_pi_div_three]

theorem p327_dir5_im : (OMA.S_mo_229849.direction 5).im = -(Real.sqrt 3 / 2) := by
  have h : (5 : ℝ) * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 := by ring
  rw [p327_dir_im 5 5 p327_val5, h, Real.sin_two_pi_sub, Real.sin_pi_div_three]

theorem p327_sqrt3 : (1 : ℝ) < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem p327_a0 (t : ℝ) : p327_a 0 t = p327_par t := by
  have hb : p327_b 0 = p327_par := if_pos (Or.inl rfl)
  show OMA.S_mo_229849.direction 0 * p327_b 0 t = p327_par t
  rw [p327_dir0, hb, one_mul]

theorem p327_a3 (t : ℝ) : p327_a 3 t = -p327_par t := by
  have hb : p327_b 3 = p327_par := if_pos (Or.inr rfl)
  show OMA.S_mo_229849.direction 3 * p327_b 3 t = -p327_par t
  rw [p327_dir3, hb, neg_one_mul]

/-- For the four straight arcs: real and imaginary part. -/
theorem p327_a_ray (i : Fin 6) (h0 : i ≠ 0) (h3 : i ≠ 3) (t : ℝ) :
    (p327_a i t).re = (OMA.S_mo_229849.direction i).re * t ∧
      (p327_a i t).im = (OMA.S_mo_229849.direction i).im * t := by
  have hb : p327_b i = fun t : ℝ => (t : ℂ) := if_neg (by tauto)
  have ha : p327_a i t = OMA.S_mo_229849.direction i * (t : ℂ) := by
    show OMA.S_mo_229849.direction i * p327_b i t = _
    rw [hb]
  rw [ha]
  constructor
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  · simp only [Complex.mul_im, Complex.ofReal_im, mul_zero, Complex.ofReal_re, zero_add]

/-- Six pairwise exclusive regions of the plane; the `i`-th arc without its starting point lies in
the `i`-th region. -/
def p327_Q (i : Fin 6) (z : ℂ) : Prop :=
  (i = 0 ∧ 0 < z.re ∧ 0 < z.im ∧ z.im < z.re) ∨ (i = 1 ∧ 0 < z.re ∧ z.re < z.im) ∨
  (i = 2 ∧ z.re < 0 ∧ 0 < z.im) ∨ (i = 3 ∧ z.re < 0 ∧ z.im < 0 ∧ z.re < z.im) ∨
  (i = 4 ∧ z.re < 0 ∧ z.im < z.re) ∨ (i = 5 ∧ 0 < z.re ∧ z.im < 0)

theorem p327_Q_excl {i j : Fin 6} {z : ℂ} (hi : p327_Q i z) (hj : p327_Q j z) : i = j := by
  rcases hi with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ <;>
  rcases hj with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;>
  first
    | rfl
    | (exfalso; linarith [hi.1, hi.2, hj.1, hj.2])

theorem p327_par_small {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    0 < t * p327_al ∧ t * t * p327_al ^ 2 < t * p327_al := by
  have hp := p327_al_pos
  have hl := p327_al_lt
  have h1 : 0 < t * p327_al := mul_pos ht.1 hp
  have h2 : t * p327_al < 1 := by nlinarith [ht.1, ht.2]
  refine ⟨h1, ?_⟩
  have h3 : t * t * p327_al ^ 2 = (t * p327_al) * (t * p327_al) := by ring
  rw [h3]
  nlinarith

theorem p327_Q_a (i : Fin 6) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : p327_Q i (p327_a i t) := by
  have ht0 : 0 < t := ht.1
  have hs := p327_sqrt3
  obtain ⟨hs1, hs2⟩ := p327_par_small ht
  have hpos : 0 < t * t * p327_al ^ 2 := mul_pos (mul_pos ht0 ht0) (pow_pos p327_al_pos 2)
  fin_cases i
  · refine Or.inl ⟨rfl, ?_, ?_, ?_⟩
    · show 0 < (p327_a 0 t).re
      rw [p327_a0, p327_par_re]; exact hs1
    · show 0 < (p327_a 0 t).im
      rw [p327_a0, p327_par_im]; exact hpos
    · show (p327_a 0 t).im < (p327_a 0 t).re
      rw [p327_a0, p327_par_re, p327_par_im]; exact hs2
  · refine Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)
    · show 0 < (p327_a 1 t).re
      rw [(p327_a_ray 1 (by decide) (by decide) t).1, p327_dir1_re]; linarith
    · show (p327_a 1 t).re < (p327_a 1 t).im
      rw [(p327_a_ray 1 (by decide) (by decide) t).1, (p327_a_ray 1 (by decide) (by decide) t).2,
        p327_dir1_re, p327_dir1_im]
      nlinarith
  · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_, ?_⟩))
    · show (p327_a 2 t).re < 0
      rw [(p327_a_ray 2 (by decide) (by decide) t).1, p327_dir2_re]; linarith
    · show 0 < (p327_a 2 t).im
      rw [(p327_a_ray 2 (by decide) (by decide) t).2, p327_dir2_im]
      nlinarith
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_, ?_, ?_⟩)))
    · show (p327_a 3 t).re < 0
      rw [p327_a3, Complex.neg_re, p327_par_re]; linarith
    · show (p327_a 3 t).im < 0
      rw [p327_a3, Complex.neg_im, p327_par_im]; linarith
    · show (p327_a 3 t).re < (p327_a 3 t).im
      rw [p327_a3, Complex.neg_re, Complex.neg_im, p327_par_re, p327_par_im]; linarith
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_, ?_⟩))))
    · show (p327_a 4 t).re < 0
      rw [(p327_a_ray 4 (by decide) (by decide) t).1, p327_dir4_re]; linarith
    · show (p327_a 4 t).im < (p327_a 4 t).re
      rw [(p327_a_ray 4 (by decide) (by decide) t).1, (p327_a_ray 4 (by decide) (by decide) t).2,
        p327_dir4_re, p327_dir4_im]
      nlinarith
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_, ?_⟩))))
    · show 0 < (p327_a 5 t).re
      rw [(p327_a_ray 5 (by decide) (by decide) t).1, p327_dir5_re]; linarith
    · show (p327_a 5 t).im < 0
      rw [(p327_a_ray 5 (by decide) (by decide) t).2, p327_dir5_im]
      nlinarith

theorem p327_pizza : OMA.S_mo_229849.Pizza p327_a := by
  refine ⟨fun i => p327_arc_mul (p327_b_arc i) (p327_dir_norm i), ?_, 1, norm_one, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro z ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    have h1 := p327_Q_a j ht
    rw [hst] at h1
    exact hij (p327_Q_excl (p327_Q_a i hs) h1)
  · intro i
    obtain ⟨c, hc, hd⟩ := p327_b_deriv i
    refine ⟨c, hc, ?_⟩
    show deriv (fun t => OMA.S_mo_229849.direction i * p327_b i t) 0 = _
    rw [deriv_const_mul_field, hd]
    ring

/-! ### Module 3: non-injectivity of the differential and assembly -/

theorem p327_seg_im {d z : ℂ} (hd : d.im = 0) (hz : z ∈ segment ℝ 0 d) : z.im = 0 := by
  rw [segment_eq_image] at hz
  obtain ⟨θ, -, rfl⟩ := hz
  simp only [smul_zero, Complex.real_smul, zero_add, Complex.mul_im, Complex.ofReal_re, hd,
    mul_zero, Complex.ofReal_im, zero_mul, add_zero]

theorem p327_curve_small {v e : ℂ} (hv : ‖v‖ ≤ 1) (he : ‖e‖ ≤ 1) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ‖(t : ℂ) * v + (t : ℂ) * (t : ℂ) * e‖ < 1 := by
  have h1 : ‖(t : ℂ) * v + (t : ℂ) * (t : ℂ) * e‖ ≤ |t| * ‖v‖ + |t| * |t| * ‖e‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h0 := abs_nonneg t
  have hv0 := norm_nonneg v
  have he0 := norm_nonneg e
  have h2 : |t| * ‖v‖ ≤ 1 / 2 := by nlinarith
  have h3 : |t| * |t| ≤ 1 / 4 := by nlinarith
  have h4 : |t| * |t| * ‖e‖ ≤ 1 / 4 := by nlinarith [mul_nonneg h0 h0]
  linarith

theorem p327_al_norm : ‖(p327_al : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos p327_al_pos]
  exact p327_al_lt.le

theorem p327_e_norm : ‖p327_e‖ ≤ 1 := by
  have h : ‖p327_e‖ = p327_al ^ 2 := by
    unfold p327_e
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_pos (pow_pos p327_al_pos 2)]
  rw [h]
  nlinarith [p327_al_pos, p327_al_lt]

/-- If `Im F` vanishes on the parabola and on its reflection, then the differential of the `C²`
map `F` at `0` is not injective. -/
theorem p327_noninj (F : ℂ → ℂ) (hF : ContDiffOn ℝ 2 F (Metric.closedBall (0 : ℂ) 1))
    (h0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (F (p327_par t)).im = 0)
    (h3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (F (-p327_par t)).im = 0) :
    ¬ Function.Injective (fderiv ℝ F 0) := by
  have hFat : ∀ z : ℂ, ‖z‖ < 1 → ContDiffAt ℝ 2 F z := fun z hz =>
    ContDiffOn.contDiffAt hF (Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hz))
  have hφat : ∀ z : ℂ, ‖z‖ < 1 → ContDiffAt ℝ 2 (fun w => (F w).im) z := fun z hz =>
    ContDiffAt.comp z (ContDiff.contDiffAt (ContinuousLinearMap.contDiff Complex.imCLM)) (hFat z hz)
  have hφd : ∀ z : ℂ, ‖z‖ < 1 → DifferentiableAt ℝ (fun w => (F w).im) z := fun z hz =>
    ContDiffAt.differentiableAt (hφat z hz) two_ne_zero
  have hG : DifferentiableAt ℝ (fderiv ℝ (fun w => (F w).im)) 0 :=
    ContDiffAt.differentiableAt (ContDiffAt.fderiv_right (m := 1)
      (hφat 0 (by rw [norm_zero]; exact one_pos)) one_add_one_eq_two.le) one_ne_zero
  have hF0 : HasFDerivAt F (fderiv ℝ F 0) 0 :=
    DifferentiableAt.hasFDerivAt
      (ContDiffAt.differentiableAt (hFat 0 (by rw [norm_zero]; exact one_pos)) two_ne_zero)
  have hfd : fderiv ℝ (fun w => (F w).im) 0 = Complex.imCLM.comp (fderiv ℝ F 0) :=
    HasFDerivAt.fderiv
      (HasFDerivAt.comp 0 (ContinuousLinearMap.hasFDerivAt Complex.imCLM) hF0)
  -- the two branches
  have hplus := p327_core (fun w => (F w).im) (p327_al : ℂ) p327_e (Set.Icc 0 (1 / 2))
    (uniqueDiffOn_Icc (by norm_num)) ⟨le_refl 0, by norm_num⟩
    (fun t ht => hφd _ (p327_curve_small p327_al_norm p327_e_norm
      (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)))
    hG
    (fun t ht => by
      rw [← p327_par_eq]
      exact h0 t ⟨ht.1, by linarith [ht.2]⟩)
  have hminus := p327_core (fun w => (F w).im) (p327_al : ℂ) (-p327_e) (Set.Icc (-(1 / 2)) 0)
    (uniqueDiffOn_Icc (by norm_num)) ⟨by norm_num, le_refl 0⟩
    (fun t ht => hφd _ (p327_curve_small p327_al_norm (by rw [norm_neg]; exact p327_e_norm)
      (abs_le.2 ⟨ht.1, by linarith [ht.2]⟩)))
    hG
    (fun t ht => by
      have he : (t : ℂ) * (p327_al : ℂ) + (t : ℂ) * (t : ℂ) * (-p327_e) = -p327_par (-t) := by
        rw [p327_par_eq, Complex.ofReal_neg]
        ring
      rw [he]
      exact h3 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  obtain ⟨hA, hB⟩ := hplus
  obtain ⟨-, hB'⟩ := hminus
  rw [hfd] at hA hB hB'
  have hneg : (2 : ℂ) * (-p327_e) = -(2 * p327_e) := by ring
  rw [hneg, map_neg] at hB'
  have hC : (Complex.imCLM.comp (fderiv ℝ F 0)) (2 * p327_e) = 0 := by linarith
  -- translate into statements about `fderiv ℝ F 0`
  have e1 : ((p327_al : ℝ) : ℂ) = p327_al • (1 : ℂ) := by
    rw [Complex.real_smul, mul_one]
  have e2 : (2 : ℂ) * p327_e = (2 * p327_al ^ 2 : ℝ) • Complex.I := by
    unfold p327_e
    simp only [Complex.ofReal_pow, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hA1 : (fderiv ℝ F 0 1).im = 0 := by
    rw [e1, map_smul] at hA
    have hA' : p327_al * (fderiv ℝ F 0 1).im = 0 := by
      simpa only [ContinuousLinearMap.comp_apply, Complex.imCLM_apply, smul_eq_mul] using hA
    exact (mul_eq_zero.1 hA').resolve_left p327_al_pos.ne'
  have hAI : (fderiv ℝ F 0 Complex.I).im = 0 := by
    rw [e2, map_smul] at hC
    have hC' : 2 * p327_al ^ 2 * (fderiv ℝ F 0 Complex.I).im = 0 := by
      simpa only [ContinuousLinearMap.comp_apply, Complex.imCLM_apply, smul_eq_mul] using hC
    exact (mul_eq_zero.1 hC').resolve_left (mul_pos two_pos (pow_pos p327_al_pos 2)).ne'
  intro hinj
  have hw : fderiv ℝ F 0 ((fderiv ℝ F 0 Complex.I).re • (1 : ℂ)
      - (fderiv ℝ F 0 1).re • Complex.I) = fderiv ℝ F 0 0 := by
    rw [map_sub, map_smul, map_smul, map_zero]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]
      ring
    · simp only [Complex.sub_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im, hA1, hAI, mul_zero, sub_zero]
  have hw0 := hinj hw
  have hre := congrArg Complex.re hw0
  have him := congrArg Complex.im hw0
  simp only [Complex.real_smul, mul_one, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_self, sub_zero, Complex.zero_re,
    Complex.sub_im, Complex.mul_im, add_zero, zero_sub, Complex.zero_im, neg_eq_zero] at hre him
  have h1 : fderiv ℝ F 0 1 = fderiv ℝ F 0 0 := by
    rw [map_zero]
    apply Complex.ext
    · rw [him]; rfl
    · rw [hA1]; rfl
  exact one_ne_zero (hinj h1)

end Mo229849Corrected

open OMA.S_mo_229849 Mo229849Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229849.main) := by
  intro H
  obtain ⟨-, F, hF, -, -, hinj, hseg⟩ := H p327_a p327_pizza
  refine p327_noninj F hF ?_ ?_ hinj
  · intro t ht
    have hm : F (p327_a 0 t) ∈ segment ℝ 0 (OMA.S_mo_229849.direction 0) := by
      rw [← hseg 0]
      exact ⟨t, ht, rfl⟩
    have h2 := p327_seg_im (by rw [p327_dir0]; exact Complex.one_im) hm
    rwa [p327_a0] at h2
  · intro t ht
    have hm : F (p327_a 3 t) ∈ segment ℝ 0 (OMA.S_mo_229849.direction 3) := by
      rw [← hseg 3]
      exact ⟨t, ht, rfl⟩
    have h2 := p327_seg_im (by rw [p327_dir3, Complex.neg_im, Complex.one_im, neg_zero]) hm
    rwa [p327_a3] at h2
