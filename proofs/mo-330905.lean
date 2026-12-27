import OMAStatements.S_mo_330905

import Mathlib

/-!
# The value of the double contour integral

The formula is from a comment by ckpxgfnksd-max in issue 235857; the proof here is different from the derivation
given there (Cauchy's integral formula twice, with explicit partial fractions; no series).
Inner integral (in a, for |b| = 0.99, x ≠ 0): the integrand is K(b) g_b(a) / ((a - b x)(a - x / b)(a - x)²) with g_b
holomorphic on the unit disc; Cauchy's formula and its derivative form give 2πi (T1 + T2 + T3) with
T1 = h1(b)/(b - x)², T2 = h2(b)/((b - x)² (b - x²)² (b + x)), T3 = h3(b)/((b - x)² (b - x²)²), h_i holomorphic on the
unit disc. Outer integral: the same engines at the poles x, x², -x. The resulting identity in x alone is checked
by field_simp and ring. The case x = 0 is separate: the integrand is (1/a - 1)(1/b - 1).
-/

namespace Mo330905Corrected
open OMA.S_mo_330905

/-- `f` is circle integrable on `C(0, R)` and its circle integral is `v`. -/
def p441_HI (f : ℂ → ℂ) (R : ℝ) (v : ℂ) : Prop :=
  CircleIntegrable f 0 R ∧ circleIntegral f 0 R = v

theorem p441_HI_add {f g : ℂ → ℂ} {R : ℝ} {u v : ℂ} (hf : p441_HI f R u) (hg : p441_HI g R v) :
    p441_HI (fun z => f z + g z) R (u + v) :=
  ⟨hf.1.fun_add hg.1, by rw [circleIntegral.integral_add hf.1 hg.1, hf.2, hg.2]⟩

theorem p441_HI_cmul {f : ℂ → ℂ} {R : ℝ} {u : ℂ} (c : ℂ) (hf : p441_HI f R u) :
    p441_HI (fun z => c * f z) R (c * u) :=
  ⟨hf.1.const_fun_smul, by rw [circleIntegral.integral_const_mul, hf.2]⟩

theorem p441_HI_congr {f g : ℂ → ℂ} {R : ℝ} {v : ℂ} (hR : 0 ≤ R) (hg : p441_HI g R v)
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) R, f z = g z) : p441_HI f R v := by
  refine ⟨(circleIntegrable_congr ?_).2 hg.1, ?_⟩
  · rw [abs_of_nonneg hR]
    exact fun z hz => h z hz
  · rw [circleIntegral.integral_congr hR (fun z hz => h z hz), hg.2]

theorem p441_HI_val {f : ℂ → ℂ} {R : ℝ} {u v : ℂ} (hf : p441_HI f R u) (h : u = v) :
    p441_HI f R v := h ▸ hf

theorem p441_sub_ne {R : ℝ} {w z : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) R)
    (hz : z ∈ Metric.sphere (0 : ℂ) R) : z - w ≠ 0 := by
  intro h
  have h1 : z = w := sub_eq_zero.1 h
  rw [h1, Metric.mem_sphere] at hz
  rw [Metric.mem_ball] at hw
  exact absurd hz (ne_of_lt hw)

theorem p441_R_nonneg {R : ℝ} {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) R) : 0 ≤ R :=
  le_of_lt (lt_of_le_of_lt dist_nonneg (Metric.mem_ball.1 hw))

/-- Cauchy integral formula. -/
theorem p441_c1 {U : Set ℂ} {R : ℝ} (hc : Metric.closedBall (0 : ℂ) R ⊆ U) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) R) :
    p441_HI (fun z => h z / (z - w)) R (2 * Real.pi * Complex.I * h w) := by
  constructor
  · apply ContinuousOn.circleIntegrable (p441_R_nonneg hw)
    exact ContinuousOn.div (hh.continuousOn.mono (Metric.sphere_subset_closedBall.trans hc))
      (by fun_prop) (fun z hz => p441_sub_ne hw hz)
  · have h1 := (hh.mono hc).circleIntegral_sub_inv_smul hw
    simp only [smul_eq_mul] at h1
    rw [← h1]
    congr 1
    funext z
    rw [div_eq_inv_mul]

/-- Cauchy integral formula for the derivative. -/
theorem p441_c2 {U : Set ℂ} (hU : IsOpen U) {R : ℝ} (hc : Metric.closedBall (0 : ℂ) R ⊆ U)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) R) :
    p441_HI (fun z => h z / (z - w) ^ 2) R (2 * Real.pi * Complex.I * deriv h w) := by
  constructor
  · apply ContinuousOn.circleIntegrable (p441_R_nonneg hw)
    exact ContinuousOn.div (hh.continuousOn.mono (Metric.sphere_subset_closedBall.trans hc))
      (by fun_prop) (fun z hz => pow_ne_zero 2 (p441_sub_ne hw hz))
  · have h1 := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable hU hc hh hw
    simp only [smul_eq_mul] at h1
    have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
    rw [← h1, mul_inv_cancel_left₀ h2]
    congr 1
    funext z
    rw [div_eq_inv_mul]

/-- Two simple poles `p`, `q` and a double pole `r`. -/
theorem p441_eA {U : Set ℂ} (hU : IsOpen U) {R : ℝ} (hc : Metric.closedBall (0 : ℂ) R ⊆ U)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) {p q r : ℂ} (hp : p ∈ Metric.ball (0 : ℂ) R)
    (hq : q ∈ Metric.ball (0 : ℂ) R) (hr : r ∈ Metric.ball (0 : ℂ) R)
    (hpq : p - q ≠ 0) (hpr : p - r ≠ 0) (hqr : q - r ≠ 0) :
    p441_HI (fun z => h z / ((z - p) * (z - q) * (z - r) ^ 2)) R
      (2 * Real.pi * Complex.I * (h p / ((p - q) * (p - r) ^ 2) + h q / ((q - p) * (q - r) ^ 2)
        - h r * (1 / ((r - p) ^ 2 * (r - q)) + 1 / ((r - p) * (r - q) ^ 2))
        + deriv h r / ((r - p) * (r - q)))) := by
  have hqp : q - p ≠ 0 := fun e => hpq (by rw [← neg_sub, e, neg_zero])
  have hrp : r - p ≠ 0 := fun e => hpr (by rw [← neg_sub, e, neg_zero])
  have hrq : r - q ≠ 0 := fun e => hqr (by rw [← neg_sub, e, neg_zero])
  have H := p441_HI_add (p441_HI_add (p441_HI_add
    (p441_HI_cmul (1 / ((p - q) * (p - r) ^ 2)) (p441_c1 hc hh hp))
    (p441_HI_cmul (1 / ((q - p) * (q - r) ^ 2)) (p441_c1 hc hh hq)))
    (p441_HI_cmul (-(1 / ((r - p) ^ 2 * (r - q)) + 1 / ((r - p) * (r - q) ^ 2))) (p441_c1 hc hh hr)))
    (p441_HI_cmul (1 / ((r - p) * (r - q))) (p441_c2 hU hc hh hr))
  refine p441_HI_val (p441_HI_congr (p441_R_nonneg hp) H ?_) (by ring)
  intro z hz
  have hzp := p441_sub_ne hp hz
  have hzq := p441_sub_ne hq hz
  have hzr := p441_sub_ne hr hz
  field_simp
  ring

/-- Two double poles `p`, `q`. -/
theorem p441_eD {U : Set ℂ} (hU : IsOpen U) {R : ℝ} (hc : Metric.closedBall (0 : ℂ) R ⊆ U)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) {p q : ℂ} (hp : p ∈ Metric.ball (0 : ℂ) R)
    (hq : q ∈ Metric.ball (0 : ℂ) R) (hpq : p - q ≠ 0) :
    p441_HI (fun z => h z / ((z - p) ^ 2 * (z - q) ^ 2)) R
      (2 * Real.pi * Complex.I * (deriv h p / (p - q) ^ 2 - 2 * h p / (p - q) ^ 3
        + deriv h q / (q - p) ^ 2 - 2 * h q / (q - p) ^ 3)) := by
  have hqp : q - p ≠ 0 := fun e => hpq (by rw [← neg_sub, e, neg_zero])
  have H := p441_HI_add (p441_HI_add (p441_HI_add
    (p441_HI_cmul (1 / (p - q) ^ 2) (p441_c2 hU hc hh hp))
    (p441_HI_cmul (-2 / (p - q) ^ 3) (p441_c1 hc hh hp)))
    (p441_HI_cmul (1 / (q - p) ^ 2) (p441_c2 hU hc hh hq)))
    (p441_HI_cmul (-2 / (q - p) ^ 3) (p441_c1 hc hh hq))
  refine p441_HI_val (p441_HI_congr (p441_R_nonneg hp) H ?_) (by ring)
  intro z hz
  have hzp := p441_sub_ne hp hz
  have hzq := p441_sub_ne hq hz
  field_simp
  ring

/-- Two double poles `p`, `q` and a simple pole `s`. -/
theorem p441_eC {U : Set ℂ} (hU : IsOpen U) {R : ℝ} (hc : Metric.closedBall (0 : ℂ) R ⊆ U)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) {p q s : ℂ} (hp : p ∈ Metric.ball (0 : ℂ) R)
    (hq : q ∈ Metric.ball (0 : ℂ) R) (hs : s ∈ Metric.ball (0 : ℂ) R)
    (hpq : p - q ≠ 0) (hps : p - s ≠ 0) (hqs : q - s ≠ 0) :
    p441_HI (fun z => h z / ((z - p) ^ 2 * (z - q) ^ 2 * (z - s))) R
      (2 * Real.pi * Complex.I * (h s / ((s - p) ^ 2 * (s - q) ^ 2)
        + deriv h p / ((p - s) * (p - q) ^ 2)
        - h p * (1 / ((p - s) ^ 2 * (p - q) ^ 2) + 2 / ((p - s) * (p - q) ^ 3))
        + deriv h q / ((q - s) * (q - p) ^ 2)
        - h q * (1 / ((q - s) ^ 2 * (q - p) ^ 2) + 2 / ((q - s) * (q - p) ^ 3)))) := by
  have hqp : q - p ≠ 0 := fun e => hpq (by rw [← neg_sub, e, neg_zero])
  have hsp : s - p ≠ 0 := fun e => hps (by rw [← neg_sub, e, neg_zero])
  have hsq : s - q ≠ 0 := fun e => hqs (by rw [← neg_sub, e, neg_zero])
  have H := p441_HI_add (p441_HI_add (p441_HI_add (p441_HI_add
    (p441_HI_cmul (1 / ((s - p) ^ 2 * (s - q) ^ 2)) (p441_c1 hc hh hs))
    (p441_HI_cmul (1 / ((p - s) * (p - q) ^ 2)) (p441_c2 hU hc hh hp)))
    (p441_HI_cmul (-(1 / ((p - s) ^ 2 * (p - q) ^ 2) + 2 / ((p - s) * (p - q) ^ 3))) (p441_c1 hc hh hp)))
    (p441_HI_cmul (1 / ((q - s) * (q - p) ^ 2)) (p441_c2 hU hc hh hq)))
    (p441_HI_cmul (-(1 / ((q - s) ^ 2 * (q - p) ^ 2) + 2 / ((q - s) * (q - p) ^ 3))) (p441_c1 hc hh hq))
  refine p441_HI_val (p441_HI_congr (p441_R_nonneg hp) H ?_) (by ring)
  intro z hz
  have hzp := p441_sub_ne hp hz
  have hzq := p441_sub_ne hq hz
  have hzs := p441_sub_ne hs hz
  field_simp
  ring

theorem p441_ne1 {y : ℂ} (hy : ‖y‖ < 1) : 1 - y ≠ 0 := by
  intro h
  have h1 : y = 1 := (sub_eq_zero.1 h).symm
  rw [h1, norm_one] at hy
  exact lt_irrefl _ hy

theorem p441_sub_one_ne {y : ℂ} (hy : ‖y‖ < 1) : y - 1 ≠ 0 := by
  intro h
  have h1 : y = 1 := sub_eq_zero.1 h
  rw [h1, norm_one] at hy
  exact lt_irrefl _ hy

theorem p441_one_add_ne {y : ℂ} (hy : ‖y‖ < 1) : 1 + y ≠ 0 := by
  intro h
  have h1 : y = -1 := by linear_combination h
  rw [h1, norm_neg, norm_one] at hy
  exact lt_irrefl _ hy

theorem p441_add_one_ne {y : ℂ} (hy : ‖y‖ < 1) : y + 1 ≠ 0 := by
  rw [add_comm]
  exact p441_one_add_ne hy

theorem p441_nm {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : ‖u * v‖ < 1 := by
  rw [norm_mul]
  have h0 := norm_nonneg u
  have h1 := norm_nonneg v
  nlinarith

theorem p441_p2 {u : ℂ} (hu : ‖u‖ < 1) : ‖u ^ 2‖ < 1 := by
  rw [pow_two]
  exact p441_nm hu hu

noncomputable def p441_g (b x a : ℂ) : ℂ :=
  ((1 - a) * (a ^ 3)) / (((1 - ((a * b) * x)) * (1 - ((a * b⁻¹) * x))) * ((1 - (a * x)) ^ 2))

noncomputable def p441_gd (b x w : ℂ) : ℂ :=
  ((((0 - 1) * (w ^ 3) + (1 - w) * (3 * w ^ 2 * 1)) * (((1 - ((w * b) * x)) * (1 - ((w * b⁻¹) * x))) * ((1 - (w * x)) ^ 2)) - ((1 - w) * (w ^ 3)) * (((0 - ((1 * b + w * 0) * x + (w * b) * 0)) * (1 - ((w * b⁻¹) * x)) + (1 - ((w * b) * x)) * (0 - ((1 * b⁻¹ + w * 0) * x + (w * b⁻¹) * 0))) * ((1 - (w * x)) ^ 2) + ((1 - ((w * b) * x)) * (1 - ((w * b⁻¹) * x))) * (2 * (1 - (w * x)) ^ 1 * (0 - (1 * x + w * 0))))) / (((1 - ((w * b) * x)) * (1 - ((w * b⁻¹) * x))) * ((1 - (w * x)) ^ 2)) ^ 2)

theorem p441_g_hd (b x w : ℂ) (hD : (((1 - ((w * b) * x)) * (1 - ((w * b⁻¹) * x))) * ((1 - (w * x)) ^ 2)) ≠ 0) :
    HasDerivAt (p441_g b x) (p441_gd b x w) w := by
  have H := HasDerivAt.fun_div (HasDerivAt.fun_mul (HasDerivAt.fun_sub (hasDerivAt_const w (1 : ℂ)) (hasDerivAt_id' w)) (HasDerivAt.fun_pow (hasDerivAt_id' w) 3))
    (HasDerivAt.fun_mul (HasDerivAt.fun_mul (HasDerivAt.fun_sub (hasDerivAt_const w (1 : ℂ)) (HasDerivAt.fun_mul (HasDerivAt.fun_mul (hasDerivAt_id' w) (hasDerivAt_const w (b : ℂ))) (hasDerivAt_const w (x : ℂ)))) (HasDerivAt.fun_sub (hasDerivAt_const w (1 : ℂ)) (HasDerivAt.fun_mul (HasDerivAt.fun_mul (hasDerivAt_id' w) (hasDerivAt_const w (b⁻¹ : ℂ))) (hasDerivAt_const w (x : ℂ))))) (HasDerivAt.fun_pow (HasDerivAt.fun_sub (hasDerivAt_const w (1 : ℂ)) (HasDerivAt.fun_mul (hasDerivAt_id' w) (hasDerivAt_const w (x : ℂ)))) 2)) hD
  have e : HasDerivAt (fun z : ℂ => ((1 - z) * (z ^ 3)) / (((1 - ((z * b) * x)) * (1 - ((z * b⁻¹) * x))) * ((1 - (z * x)) ^ 2)))
      ((((0 - 1) * (w ^ 3) + (1 - w) * (3 * w ^ 2 * 1)) * (((1 - ((w * b) * x)) * (1 - ((w * b⁻¹) * x))) * ((1 - (w * x)) ^ 2)) - ((1 - w) * (w ^ 3)) * (((0 - ((1 * b + w * 0) * x + (w * b) * 0)) * (1 - ((w * b⁻¹) * x)) + (1 - ((w * b) * x)) * (0 - ((1 * b⁻¹ + w * 0) * x + (w * b⁻¹) * 0))) * ((1 - (w * x)) ^ 2) + ((1 - ((w * b) * x)) * (1 - ((w * b⁻¹) * x))) * (2 * (1 - (w * x)) ^ 1 * (0 - (1 * x + w * 0))))) / (((1 - ((w * b) * x)) * (1 - ((w * b⁻¹) * x))) * ((1 - (w * x)) ^ 2)) ^ 2) w :=
    H.congr_deriv (by simp only [Nat.reduceSub, Nat.cast_ofNat])
  exact e

theorem p441_g_ne (b x w : ℂ) (hx : ‖x‖ < 1 / 10) (hb : ‖b‖ = 99 / 100) (hw : ‖w‖ < 1) :
    (((1 - ((w * b) * x)) * (1 - ((w * b⁻¹) * x))) * ((1 - (w * x)) ^ 2)) ≠ 0 := by
  have hx1 : ‖x‖ < 1 := by linarith
  have hb1 : ‖b‖ < 1 := by rw [hb]; norm_num
  have hbx : ‖b⁻¹ * x‖ < 1 := by
    rw [norm_mul, norm_inv, hb]
    have h0 : ((99 : ℝ) / 100)⁻¹ = 100 / 99 := by norm_num
    rw [h0]
    linarith
  have hwbx : ‖w * b⁻¹ * x‖ < 1 := by
    rw [mul_assoc]
    exact p441_nm hw hbx
  exact (mul_ne_zero (mul_ne_zero (p441_ne1 (p441_nm (p441_nm hw hb1) hx1)) (p441_ne1 hwbx)) (pow_ne_zero 2 (p441_ne1 (p441_nm hw hx1))))

theorem p441_g_diff (b x : ℂ) (hx : ‖x‖ < 1 / 10) (hb : ‖b‖ = 99 / 100) :
    DifferentiableOn ℂ (p441_g b x) (Metric.ball (0 : ℂ) 1) := fun w hw =>
  (p441_g_hd b x w (p441_g_ne b x w hx hb (mem_ball_zero_iff.1 hw))).differentiableAt.differentiableWithinAt

noncomputable def p441_h1 (x b : ℂ) : ℂ :=
  ((-1) * (b ^ 5)) / ((((((1 - (b * x)) * (b + 1)) * ((b - 1) ^ 2)) * (1 - ((b ^ 2) * (x ^ 2)))) * (1 - (x ^ 2))) * ((1 - (b * (x ^ 2))) ^ 2))

noncomputable def p441_h1d (x w : ℂ) : ℂ :=
  (((0 * (w ^ 5) + (-1) * (5 * w ^ 4 * 1)) * ((((((1 - (w * x)) * (w + 1)) * ((w - 1) ^ 2)) * (1 - ((w ^ 2) * (x ^ 2)))) * (1 - (x ^ 2))) * ((1 - (w * (x ^ 2))) ^ 2)) - ((-1) * (w ^ 5)) * ((((((0 - (1 * x + w * 0)) * (w + 1) + (1 - (w * x)) * (1 + 0)) * ((w - 1) ^ 2) + ((1 - (w * x)) * (w + 1)) * (2 * (w - 1) ^ 1 * (1 - 0))) * (1 - ((w ^ 2) * (x ^ 2))) + (((1 - (w * x)) * (w + 1)) * ((w - 1) ^ 2)) * (0 - ((2 * w ^ 1 * 1) * (x ^ 2) + (w ^ 2) * 0))) * (1 - (x ^ 2)) + ((((1 - (w * x)) * (w + 1)) * ((w - 1) ^ 2)) * (1 - ((w ^ 2) * (x ^ 2)))) * (0 - 0)) * ((1 - (w * (x ^ 2))) ^ 2) + (((((1 - (w * x)) * (w + 1)) * ((w - 1) ^ 2)) * (1 - ((w ^ 2) * (x ^ 2)))) * (1 - (x ^ 2))) * (2 * (1 - (w * (x ^ 2))) ^ 1 * (0 - (1 * (x ^ 2) + w * 0))))) / ((((((1 - (w * x)) * (w + 1)) * ((w - 1) ^ 2)) * (1 - ((w ^ 2) * (x ^ 2)))) * (1 - (x ^ 2))) * ((1 - (w * (x ^ 2))) ^ 2)) ^ 2)

theorem p441_h1_hd (x w : ℂ) (hD : ((((((1 - (w * x)) * (w + 1)) * ((w - 1) ^ 2)) * (1 - ((w ^ 2) * (x ^ 2)))) * (1 - (x ^ 2))) * ((1 - (w * (x ^ 2))) ^ 2)) ≠ 0) :
    HasDerivAt (p441_h1 x) (p441_h1d x w) w := by
  have H := HasDerivAt.fun_div (HasDerivAt.fun_mul (hasDerivAt_const w ((-1) : ℂ)) (HasDerivAt.fun_pow (hasDerivAt_id' w) 5))
    (HasDerivAt.fun_mul (HasDerivAt.fun_mul (HasDerivAt.fun_mul (HasDerivAt.fun_mul (HasDerivAt.fun_mul (HasDerivAt.fun_sub (hasDerivAt_const w (1 : ℂ)) (HasDerivAt.fun_mul (hasDerivAt_id' w) (hasDerivAt_const w (x : ℂ)))) (HasDerivAt.fun_add (hasDerivAt_id' w) (hasDerivAt_const w (1 : ℂ)))) (HasDerivAt.fun_pow (HasDerivAt.fun_sub (hasDerivAt_id' w) (hasDerivAt_const w (1 : ℂ))) 2)) (HasDerivAt.fun_sub (hasDerivAt_const w (1 : ℂ)) (HasDerivAt.fun_mul (HasDerivAt.fun_pow (hasDerivAt_id' w) 2) (hasDerivAt_const w ((x ^ 2) : ℂ))))) (HasDerivAt.fun_sub (hasDerivAt_const w (1 : ℂ)) (hasDerivAt_const w ((x ^ 2) : ℂ)))) (HasDerivAt.fun_pow (HasDerivAt.fun_sub (hasDerivAt_const w (1 : ℂ)) (HasDerivAt.fun_mul (hasDerivAt_id' w) (hasDerivAt_const w ((x ^ 2) : ℂ)))) 2)) hD
  have e : HasDerivAt (fun z : ℂ => ((-1) * (z ^ 5)) / ((((((1 - (z * x)) * (z + 1)) * ((z - 1) ^ 2)) * (1 - ((z ^ 2) * (x ^ 2)))) * (1 - (x ^ 2))) * ((1 - (z * (x ^ 2))) ^ 2)))
      (((0 * (w ^ 5) + (-1) * (5 * w ^ 4 * 1)) * ((((((1 - (w * x)) * (w + 1)) * ((w - 1) ^ 2)) * (1 - ((w ^ 2) * (x ^ 2)))) * (1 - (x ^ 2))) * ((1 - (w * (x ^ 2))) ^ 2)) - ((-1) * (w ^ 5)) * ((((((0 - (1 * x + w * 0)) * (w + 1) + (1 - (w * x)) * (1 + 0)) * ((w - 1) ^ 2) + ((1 - (w * x)) * (w + 1)) * (2 * (w - 1) ^ 1 * (1 - 0))) * (1 - ((w ^ 2) * (x ^ 2))) + (((1 - (w * x)) * (w + 1)) * ((w - 1) ^ 2)) * (0 - ((2 * w ^ 1 * 1) * (x ^ 2) + (w ^ 2) * 0))) * (1 - (x ^ 2)) + ((((1 - (w * x)) * (w + 1)) * ((w - 1) ^ 2)) * (1 - ((w ^ 2) * (x ^ 2)))) * (0 - 0)) * ((1 - (w * (x ^ 2))) ^ 2) + (((((1 - (w * x)) * (w + 1)) * ((w - 1) ^ 2)) * (1 - ((w ^ 2) * (x ^ 2)))) * (1 - (x ^ 2))) * (2 * (1 - (w * (x ^ 2))) ^ 1 * (0 - (1 * (x ^ 2) + w * 0))))) / ((((((1 - (w * x)) * (w + 1)) * ((w - 1) ^ 2)) * (1 - ((w ^ 2) * (x ^ 2)))) * (1 - (x ^ 2))) * ((1 - (w * (x ^ 2))) ^ 2)) ^ 2) w :=
    H.congr_deriv (by simp only [Nat.reduceSub, Nat.cast_ofNat])
  exact e

theorem p441_h1_ne (x w : ℂ) (hx : ‖x‖ < 1 / 10)  (hw : ‖w‖ < 1) :
    ((((((1 - (w * x)) * (w + 1)) * ((w - 1) ^ 2)) * (1 - ((w ^ 2) * (x ^ 2)))) * (1 - (x ^ 2))) * ((1 - (w * (x ^ 2))) ^ 2)) ≠ 0 := by
  have hx1 : ‖x‖ < 1 := by linarith
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (p441_ne1 (p441_nm hw hx1)) (p441_add_one_ne hw)) (pow_ne_zero 2 (p441_sub_one_ne hw))) (p441_ne1 (p441_nm (p441_p2 hw) (p441_p2 hx1)))) (p441_ne1 (p441_p2 hx1))) (pow_ne_zero 2 (p441_ne1 (p441_nm hw (p441_p2 hx1)))))

theorem p441_h1_diff (x : ℂ) (hx : ‖x‖ < 1 / 10)  :
    DifferentiableOn ℂ (p441_h1 x) (Metric.ball (0 : ℂ) 1) := fun w hw =>
  (p441_h1_hd x w (p441_h1_ne x w hx  (mem_ball_zero_iff.1 hw))).differentiableAt.differentiableWithinAt

noncomputable def p441_h2 (x b : ℂ) : ℂ :=
  (b ^ 4) / (((((1 - (b * x)) ^ 2) * (1 + b)) * ((1 - b) ^ 2)) * (1 - (x ^ 2)))

noncomputable def p441_h2d (x w : ℂ) : ℂ :=
  (((4 * w ^ 3 * 1) * (((((1 - (w * x)) ^ 2) * (1 + w)) * ((1 - w) ^ 2)) * (1 - (x ^ 2))) - (w ^ 4) * ((((2 * (1 - (w * x)) ^ 1 * (0 - (1 * x + w * 0))) * (1 + w) + ((1 - (w * x)) ^ 2) * (0 + 1)) * ((1 - w) ^ 2) + (((1 - (w * x)) ^ 2) * (1 + w)) * (2 * (1 - w) ^ 1 * (0 - 1))) * (1 - (x ^ 2)) + ((((1 - (w * x)) ^ 2) * (1 + w)) * ((1 - w) ^ 2)) * (0 - 0))) / (((((1 - (w * x)) ^ 2) * (1 + w)) * ((1 - w) ^ 2)) * (1 - (x ^ 2))) ^ 2)

theorem p441_h2_hd (x w : ℂ) (hD : (((((1 - (w * x)) ^ 2) * (1 + w)) * ((1 - w) ^ 2)) * (1 - (x ^ 2))) ≠ 0) :
    HasDerivAt (p441_h2 x) (p441_h2d x w) w := by
  have H := HasDerivAt.fun_div (HasDerivAt.fun_pow (hasDerivAt_id' w) 4)
    (HasDerivAt.fun_mul (HasDerivAt.fun_mul (HasDerivAt.fun_mul (HasDerivAt.fun_pow (HasDerivAt.fun_sub (hasDerivAt_const w (1 : ℂ)) (HasDerivAt.fun_mul (hasDerivAt_id' w) (hasDerivAt_const w (x : ℂ)))) 2) (HasDerivAt.fun_add (hasDerivAt_const w (1 : ℂ)) (hasDerivAt_id' w))) (HasDerivAt.fun_pow (HasDerivAt.fun_sub (hasDerivAt_const w (1 : ℂ)) (hasDerivAt_id' w)) 2)) (HasDerivAt.fun_sub (hasDerivAt_const w (1 : ℂ)) (hasDerivAt_const w ((x ^ 2) : ℂ)))) hD
  have e : HasDerivAt (fun z : ℂ => (z ^ 4) / (((((1 - (z * x)) ^ 2) * (1 + z)) * ((1 - z) ^ 2)) * (1 - (x ^ 2))))
      (((4 * w ^ 3 * 1) * (((((1 - (w * x)) ^ 2) * (1 + w)) * ((1 - w) ^ 2)) * (1 - (x ^ 2))) - (w ^ 4) * ((((2 * (1 - (w * x)) ^ 1 * (0 - (1 * x + w * 0))) * (1 + w) + ((1 - (w * x)) ^ 2) * (0 + 1)) * ((1 - w) ^ 2) + (((1 - (w * x)) ^ 2) * (1 + w)) * (2 * (1 - w) ^ 1 * (0 - 1))) * (1 - (x ^ 2)) + ((((1 - (w * x)) ^ 2) * (1 + w)) * ((1 - w) ^ 2)) * (0 - 0))) / (((((1 - (w * x)) ^ 2) * (1 + w)) * ((1 - w) ^ 2)) * (1 - (x ^ 2))) ^ 2) w :=
    H.congr_deriv (by simp only [Nat.reduceSub, Nat.cast_ofNat])
  exact e

theorem p441_h2_ne (x w : ℂ) (hx : ‖x‖ < 1 / 10)  (hw : ‖w‖ < 1) :
    (((((1 - (w * x)) ^ 2) * (1 + w)) * ((1 - w) ^ 2)) * (1 - (x ^ 2))) ≠ 0 := by
  have hx1 : ‖x‖ < 1 := by linarith
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (p441_ne1 (p441_nm hw hx1))) (p441_one_add_ne hw)) (pow_ne_zero 2 (p441_ne1 hw))) (p441_ne1 (p441_p2 hx1)))

theorem p441_h2_diff (x : ℂ) (hx : ‖x‖ < 1 / 10)  :
    DifferentiableOn ℂ (p441_h2 x) (Metric.ball (0 : ℂ) 1) := fun w hw =>
  (p441_h2_hd x w (p441_h2_ne x w hx  (mem_ball_zero_iff.1 hw))).differentiableAt.differentiableWithinAt

noncomputable def p441_h3 (x b : ℂ) : ℂ :=
  (((1 - x) * (b ^ 3)) * ((((-(x + 2)) * (1 - (b * (x ^ 2)))) * (b - (x ^ 2))) - ((1 + x) * (((b * (x ^ 2)) * (b - (x ^ 2))) + ((x ^ 2) * (1 - (b * (x ^ 2)))))))) / (((((1 + x) * (1 - b)) * ((1 - (b * x)) ^ 2)) * ((1 - (b * (x ^ 2))) ^ 2)) * ((1 - (x ^ 2)) ^ 2))

noncomputable def p441_h3d (x w : ℂ) : ℂ :=
  ((((0 * (w ^ 3) + (1 - x) * (3 * w ^ 2 * 1)) * ((((-(x + 2)) * (1 - (w * (x ^ 2)))) * (w - (x ^ 2))) - ((1 + x) * (((w * (x ^ 2)) * (w - (x ^ 2))) + ((x ^ 2) * (1 - (w * (x ^ 2))))))) + ((1 - x) * (w ^ 3)) * (((0 * (1 - (w * (x ^ 2))) + (-(x + 2)) * (0 - (1 * (x ^ 2) + w * 0))) * (w - (x ^ 2)) + ((-(x + 2)) * (1 - (w * (x ^ 2)))) * (1 - 0)) - (0 * (((w * (x ^ 2)) * (w - (x ^ 2))) + ((x ^ 2) * (1 - (w * (x ^ 2))))) + (1 + x) * (((1 * (x ^ 2) + w * 0) * (w - (x ^ 2)) + (w * (x ^ 2)) * (1 - 0)) + (0 * (1 - (w * (x ^ 2))) + (x ^ 2) * (0 - (1 * (x ^ 2) + w * 0))))))) * (((((1 + x) * (1 - w)) * ((1 - (w * x)) ^ 2)) * ((1 - (w * (x ^ 2))) ^ 2)) * ((1 - (x ^ 2)) ^ 2)) - (((1 - x) * (w ^ 3)) * ((((-(x + 2)) * (1 - (w * (x ^ 2)))) * (w - (x ^ 2))) - ((1 + x) * (((w * (x ^ 2)) * (w - (x ^ 2))) + ((x ^ 2) * (1 - (w * (x ^ 2)))))))) * (((((0 + 0) * (1 - w) + (1 + x) * (0 - 1)) * ((1 - (w * x)) ^ 2) + ((1 + x) * (1 - w)) * (2 * (1 - (w * x)) ^ 1 * (0 - (1 * x + w * 0)))) * ((1 - (w * (x ^ 2))) ^ 2) + (((1 + x) * (1 - w)) * ((1 - (w * x)) ^ 2)) * (2 * (1 - (w * (x ^ 2))) ^ 1 * (0 - (1 * (x ^ 2) + w * 0)))) * ((1 - (x ^ 2)) ^ 2) + ((((1 + x) * (1 - w)) * ((1 - (w * x)) ^ 2)) * ((1 - (w * (x ^ 2))) ^ 2)) * (2 * (1 - (x ^ 2)) ^ 1 * (0 - 0)))) / (((((1 + x) * (1 - w)) * ((1 - (w * x)) ^ 2)) * ((1 - (w * (x ^ 2))) ^ 2)) * ((1 - (x ^ 2)) ^ 2)) ^ 2)

theorem p441_h3_hd (x w : ℂ) (hD : (((((1 + x) * (1 - w)) * ((1 - (w * x)) ^ 2)) * ((1 - (w * (x ^ 2))) ^ 2)) * ((1 - (x ^ 2)) ^ 2)) ≠ 0) :
    HasDerivAt (p441_h3 x) (p441_h3d x w) w := by
  have H := HasDerivAt.fun_div (HasDerivAt.fun_mul (HasDerivAt.fun_mul (hasDerivAt_const w ((1 - x) : ℂ)) (HasDerivAt.fun_pow (hasDerivAt_id' w) 3)) (HasDerivAt.fun_sub (HasDerivAt.fun_mul (HasDerivAt.fun_mul (hasDerivAt_const w ((-(x + 2)) : ℂ)) (HasDerivAt.fun_sub (hasDerivAt_const w (1 : ℂ)) (HasDerivAt.fun_mul (hasDerivAt_id' w) (hasDerivAt_const w ((x ^ 2) : ℂ))))) (HasDerivAt.fun_sub (hasDerivAt_id' w) (hasDerivAt_const w ((x ^ 2) : ℂ)))) (HasDerivAt.fun_mul (hasDerivAt_const w ((1 + x) : ℂ)) (HasDerivAt.fun_add (HasDerivAt.fun_mul (HasDerivAt.fun_mul (hasDerivAt_id' w) (hasDerivAt_const w ((x ^ 2) : ℂ))) (HasDerivAt.fun_sub (hasDerivAt_id' w) (hasDerivAt_const w ((x ^ 2) : ℂ)))) (HasDerivAt.fun_mul (hasDerivAt_const w ((x ^ 2) : ℂ)) (HasDerivAt.fun_sub (hasDerivAt_const w (1 : ℂ)) (HasDerivAt.fun_mul (hasDerivAt_id' w) (hasDerivAt_const w ((x ^ 2) : ℂ)))))))))
    (HasDerivAt.fun_mul (HasDerivAt.fun_mul (HasDerivAt.fun_mul (HasDerivAt.fun_mul (HasDerivAt.fun_add (hasDerivAt_const w (1 : ℂ)) (hasDerivAt_const w (x : ℂ))) (HasDerivAt.fun_sub (hasDerivAt_const w (1 : ℂ)) (hasDerivAt_id' w))) (HasDerivAt.fun_pow (HasDerivAt.fun_sub (hasDerivAt_const w (1 : ℂ)) (HasDerivAt.fun_mul (hasDerivAt_id' w) (hasDerivAt_const w (x : ℂ)))) 2)) (HasDerivAt.fun_pow (HasDerivAt.fun_sub (hasDerivAt_const w (1 : ℂ)) (HasDerivAt.fun_mul (hasDerivAt_id' w) (hasDerivAt_const w ((x ^ 2) : ℂ)))) 2)) (HasDerivAt.fun_pow (HasDerivAt.fun_sub (hasDerivAt_const w (1 : ℂ)) (hasDerivAt_const w ((x ^ 2) : ℂ))) 2)) hD
  have e : HasDerivAt (fun z : ℂ => (((1 - x) * (z ^ 3)) * ((((-(x + 2)) * (1 - (z * (x ^ 2)))) * (z - (x ^ 2))) - ((1 + x) * (((z * (x ^ 2)) * (z - (x ^ 2))) + ((x ^ 2) * (1 - (z * (x ^ 2)))))))) / (((((1 + x) * (1 - z)) * ((1 - (z * x)) ^ 2)) * ((1 - (z * (x ^ 2))) ^ 2)) * ((1 - (x ^ 2)) ^ 2)))
      ((((0 * (w ^ 3) + (1 - x) * (3 * w ^ 2 * 1)) * ((((-(x + 2)) * (1 - (w * (x ^ 2)))) * (w - (x ^ 2))) - ((1 + x) * (((w * (x ^ 2)) * (w - (x ^ 2))) + ((x ^ 2) * (1 - (w * (x ^ 2))))))) + ((1 - x) * (w ^ 3)) * (((0 * (1 - (w * (x ^ 2))) + (-(x + 2)) * (0 - (1 * (x ^ 2) + w * 0))) * (w - (x ^ 2)) + ((-(x + 2)) * (1 - (w * (x ^ 2)))) * (1 - 0)) - (0 * (((w * (x ^ 2)) * (w - (x ^ 2))) + ((x ^ 2) * (1 - (w * (x ^ 2))))) + (1 + x) * (((1 * (x ^ 2) + w * 0) * (w - (x ^ 2)) + (w * (x ^ 2)) * (1 - 0)) + (0 * (1 - (w * (x ^ 2))) + (x ^ 2) * (0 - (1 * (x ^ 2) + w * 0))))))) * (((((1 + x) * (1 - w)) * ((1 - (w * x)) ^ 2)) * ((1 - (w * (x ^ 2))) ^ 2)) * ((1 - (x ^ 2)) ^ 2)) - (((1 - x) * (w ^ 3)) * ((((-(x + 2)) * (1 - (w * (x ^ 2)))) * (w - (x ^ 2))) - ((1 + x) * (((w * (x ^ 2)) * (w - (x ^ 2))) + ((x ^ 2) * (1 - (w * (x ^ 2)))))))) * (((((0 + 0) * (1 - w) + (1 + x) * (0 - 1)) * ((1 - (w * x)) ^ 2) + ((1 + x) * (1 - w)) * (2 * (1 - (w * x)) ^ 1 * (0 - (1 * x + w * 0)))) * ((1 - (w * (x ^ 2))) ^ 2) + (((1 + x) * (1 - w)) * ((1 - (w * x)) ^ 2)) * (2 * (1 - (w * (x ^ 2))) ^ 1 * (0 - (1 * (x ^ 2) + w * 0)))) * ((1 - (x ^ 2)) ^ 2) + ((((1 + x) * (1 - w)) * ((1 - (w * x)) ^ 2)) * ((1 - (w * (x ^ 2))) ^ 2)) * (2 * (1 - (x ^ 2)) ^ 1 * (0 - 0)))) / (((((1 + x) * (1 - w)) * ((1 - (w * x)) ^ 2)) * ((1 - (w * (x ^ 2))) ^ 2)) * ((1 - (x ^ 2)) ^ 2)) ^ 2) w :=
    H.congr_deriv (by simp only [Nat.reduceSub, Nat.cast_ofNat])
  exact e

theorem p441_h3_ne (x w : ℂ) (hx : ‖x‖ < 1 / 10)  (hw : ‖w‖ < 1) :
    (((((1 + x) * (1 - w)) * ((1 - (w * x)) ^ 2)) * ((1 - (w * (x ^ 2))) ^ 2)) * ((1 - (x ^ 2)) ^ 2)) ≠ 0 := by
  have hx1 : ‖x‖ < 1 := by linarith
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (p441_one_add_ne hx1) (p441_ne1 hw)) (pow_ne_zero 2 (p441_ne1 (p441_nm hw hx1)))) (pow_ne_zero 2 (p441_ne1 (p441_nm hw (p441_p2 hx1))))) (pow_ne_zero 2 (p441_ne1 (p441_p2 hx1))))

theorem p441_h3_diff (x : ℂ) (hx : ‖x‖ < 1 / 10)  :
    DifferentiableOn ℂ (p441_h3 x) (Metric.ball (0 : ℂ) 1) := fun w hw =>
  (p441_h3_hd x w (p441_h3_ne x w hx  (mem_ball_zero_iff.1 hw))).differentiableAt.differentiableWithinAt

theorem p441_alg1 (a A1 B1 F1 F2 P Q F5 Rr F7 F8 : ℂ) (ha : a ≠ 0) (hF1 : F1 ≠ 0) (hF2 : F2 ≠ 0)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hF5 : F5 ≠ 0) (hR : Rr ≠ 0) (hF7 : F7 ≠ 0) (hF8 : F8 ≠ 0) :
    (A1 / a * B1) / (F1 * F2 * (P / a) * (Q / a) * F5 ^ 2 * (Rr / a) ^ 2 * F7 ^ 2 * F8 ^ 2)
      = B1 / (F7 ^ 2 * F8 ^ 2) * (A1 * a ^ 3 / (F1 * F2 * F5 ^ 2) / (P * Q * Rr ^ 2)) := by
  field_simp

theorem p441_norm_ne {R : ℝ} {z : ℂ} (hR : 0 < R) (hz : ‖z‖ = R) : z ≠ 0 := by
  intro h
  rw [h, norm_zero] at hz
  exact absurd hz (ne_of_lt hR)

theorem p441_binv {b x : ℂ} (hx : ‖x‖ < 1 / 10) (hb : ‖b‖ = 99 / 100) : ‖b⁻¹ * x‖ < 99 / 100 := by
  rw [norm_mul, norm_inv, hb]
  have h0 : ((99 : ℝ) / 100)⁻¹ = 100 / 99 := by norm_num
  rw [h0]
  linarith

theorem p441_integrand_eq (a b x : ℂ) (hx : ‖x‖ < 1 / 10) (ha : ‖a‖ = 99 / 100)
    (hb : ‖b‖ = 99 / 100) (hp : a - b * x ≠ 0) (hq : a - b⁻¹ * x ≠ 0) (hr : a - x ≠ 0) :
    OMA.S_mo_330905.integrand a b x = (b⁻¹ - 1) / ((1 - b * x) ^ 2 * (1 - b⁻¹ * x) ^ 2) *
      (p441_g b x a / ((a - b * x) * (a - b⁻¹ * x) * (a - x) ^ 2)) := by
  have hx1 : ‖x‖ < 1 := by linarith
  have ha1 : ‖a‖ < 1 := by rw [ha]; norm_num
  have hb1 : ‖b‖ < 1 := by rw [hb]; norm_num
  have ha0 : a ≠ 0 := p441_norm_ne (by norm_num) ha
  have hbx : ‖b⁻¹ * x‖ < 1 := lt_trans (p441_binv hx hb) (by norm_num)
  have hF1 : 1 - a * b * x ≠ 0 := p441_ne1 (p441_nm (p441_nm ha1 hb1) hx1)
  have hF2 : 1 - a * b⁻¹ * x ≠ 0 := p441_ne1 (by rw [mul_assoc]; exact p441_nm ha1 hbx)
  have hF5 : 1 - a * x ≠ 0 := p441_ne1 (p441_nm ha1 hx1)
  have hF7 : 1 - b * x ≠ 0 := p441_ne1 (p441_nm hb1 hx1)
  have hF8 : 1 - b⁻¹ * x ≠ 0 := p441_ne1 hbx
  have e0 : a⁻¹ - 1 = (1 - a) / a := by rw [sub_div, div_self ha0, one_div]
  have e3 : 1 - a⁻¹ * b * x = (a - b * x) / a := by rw [sub_div, div_self ha0]; ring
  have e4 : 1 - a⁻¹ * b⁻¹ * x = (a - b⁻¹ * x) / a := by rw [sub_div, div_self ha0]; ring
  have e6 : 1 - a⁻¹ * x = (a - x) / a := by rw [sub_div, div_self ha0]; ring
  unfold OMA.S_mo_330905.integrand p441_g
  rw [e0, e3, e4, e6]
  exact p441_alg1 a (1 - a) (b⁻¹ - 1) (1 - a * b * x) (1 - a * b⁻¹ * x) (a - b * x) (a - b⁻¹ * x)
    (1 - a * x) (a - x) (1 - b * x) (1 - b⁻¹ * x) ha0 hF1 hF2 hp hq hF5 hr hF7 hF8

/-- The inner integral by the Cauchy formula (poles `b x`, `b⁻¹ x`, and the double pole `x`). -/
theorem p441_inner (x b : ℂ) (hx : ‖x‖ < 1 / 10) (hx0 : x ≠ 0) (hb : ‖b‖ = 99 / 100) :
    circleIntegral (fun a => OMA.S_mo_330905.integrand a b x) 0 (99 / 100) =
      (b⁻¹ - 1) / ((1 - b * x) ^ 2 * (1 - b⁻¹ * x) ^ 2) * (2 * Real.pi * Complex.I *
        (p441_g b x (b * x) / ((b * x - b⁻¹ * x) * (b * x - x) ^ 2)
        + p441_g b x (b⁻¹ * x) / ((b⁻¹ * x - b * x) * (b⁻¹ * x - x) ^ 2)
        - p441_g b x x * (1 / ((x - b * x) ^ 2 * (x - b⁻¹ * x)) + 1 / ((x - b * x) * (x - b⁻¹ * x) ^ 2))
        + deriv (p441_g b x) x / ((x - b * x) * (x - b⁻¹ * x)))) := by
  have hc : Metric.closedBall (0 : ℂ) (99 / 100) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hpb : b * x ∈ Metric.ball (0 : ℂ) (99 / 100) := by
    rw [mem_ball_zero_iff, norm_mul, hb]
    linarith
  have hqb : b⁻¹ * x ∈ Metric.ball (0 : ℂ) (99 / 100) := mem_ball_zero_iff.2 (p441_binv hx hb)
  have hrb : x ∈ Metric.ball (0 : ℂ) (99 / 100) := by
    rw [mem_ball_zero_iff]
    linarith
  have hb0 : b ≠ 0 := p441_norm_ne (by norm_num) hb
  have hb1 : ‖b‖ < 1 := by rw [hb]; norm_num
  have hbb : b⁻¹ * b = 1 := inv_mul_cancel₀ hb0
  have hpq : b * x - b⁻¹ * x ≠ 0 := by
    have e : b * x - b⁻¹ * x = -(x * b⁻¹ * (1 - b ^ 2)) := by linear_combination (-(x * b)) * hbb
    rw [e]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hx0 (inv_ne_zero hb0)) (p441_ne1 (p441_p2 hb1)))
  have hpr : b * x - x ≠ 0 := by
    have e : b * x - x = x * (b - 1) := by ring
    rw [e]
    exact mul_ne_zero hx0 (p441_sub_one_ne hb1)
  have hqr : b⁻¹ * x - x ≠ 0 := by
    have e : b⁻¹ * x - x = x * b⁻¹ * (1 - b) := by linear_combination x * hbb
    rw [e]
    exact mul_ne_zero (mul_ne_zero hx0 (inv_ne_zero hb0)) (p441_ne1 hb1)
  have H := p441_HI_cmul ((b⁻¹ - 1) / ((1 - b * x) ^ 2 * (1 - b⁻¹ * x) ^ 2))
    (p441_eA Metric.isOpen_ball hc (p441_g_diff b x hx hb) hpb hqb hrb hpq hpr hqr)
  have H2 := p441_HI_congr (f := fun a => OMA.S_mo_330905.integrand a b x) (by norm_num) H
    (fun a ha => p441_integrand_eq a b x hx (mem_sphere_zero_iff_norm.1 ha) hb
      (p441_sub_ne hpb ha) (p441_sub_ne hqb ha) (p441_sub_ne hrb ha))
  exact H2.2

theorem p441_s1gen (b x u1 u2 u3 u4 u5 u6 u7 : ℂ) (hb : b ≠ 0) (hx : x ≠ 0) (h1 : u1 ≠ 0)
    (h2 : u2 ≠ 0) (h3 : u3 ≠ 0) (h4 : u4 ≠ 0) (h5 : u5 ≠ 0) (h6 : u6 ≠ 0) (h7 : u7 ≠ 0) :
    (-u3 / b) / (u1 ^ 2 * (u7 / b) ^ 2) * ((u1 * (b * x) ^ 3) / ((u4 * u5) * u6 ^ 2)
        / ((x * u3 * u2 / b) * (x * u3) ^ 2))
      = ((-1) * b ^ 5) / (u1 * u2 * u3 ^ 2 * u4 * u5 * u6 ^ 2) / u7 ^ 2 := by
  field_simp

theorem p441_s1 (x b : ℂ) (hx : ‖x‖ < 1 / 10) (hx0 : x ≠ 0) (hb : ‖b‖ = 99 / 100)
    (h7 : b - x ≠ 0) :
    (b⁻¹ - 1) / ((1 - b * x) ^ 2 * (1 - b⁻¹ * x) ^ 2) *
      (p441_g b x (b * x) / ((b * x - b⁻¹ * x) * (b * x - x) ^ 2)) = p441_h1 x b / (b - x) ^ 2 := by
  have hx1 : ‖x‖ < 1 := by linarith
  have hb0 : b ≠ 0 := p441_norm_ne (by norm_num) hb
  have hb1 : ‖b‖ < 1 := by rw [hb]; norm_num
  have hbb : b⁻¹ * b = 1 := inv_mul_cancel₀ hb0
  have r1 : b⁻¹ - 1 = -(b - 1) / b := by rw [eq_div_iff hb0]; linear_combination hbb
  have r2 : 1 - b⁻¹ * x = (b - x) / b := by rw [eq_div_iff hb0]; linear_combination (-x) * hbb
  have r3 : 1 - b * x * b * x = 1 - b ^ 2 * x ^ 2 := by ring
  have r4 : 1 - b * x * b⁻¹ * x = 1 - x ^ 2 := by linear_combination (-x ^ 2) * hbb
  have r5 : 1 - b * x * x = 1 - b * x ^ 2 := by ring
  have r6 : b * x - b⁻¹ * x = x * (b - 1) * (b + 1) / b := by
    rw [eq_div_iff hb0]; linear_combination (-x) * hbb
  have r7 : b * x - x = x * (b - 1) := by ring
  unfold p441_g p441_h1
  rw [r3, r4, r5, r6, r7, r2, r1]
  exact p441_s1gen b x (1 - b * x) (b + 1) (b - 1) (1 - b ^ 2 * x ^ 2) (1 - x ^ 2) (1 - b * x ^ 2)
    (b - x) hb0 hx0 (p441_ne1 (p441_nm hb1 hx1)) (p441_add_one_ne hb1) (p441_sub_one_ne hb1)
    (p441_ne1 (p441_nm (p441_p2 hb1) (p441_p2 hx1))) (p441_ne1 (p441_p2 hx1))
    (p441_ne1 (p441_nm hb1 (p441_p2 hx1))) h7

theorem p441_s2gen (b x u1 v2 v3 u5 u7 u8 u9 : ℂ) (hb : b ≠ 0) (hx : x ≠ 0) (h1 : u1 ≠ 0)
    (h2 : v2 ≠ 0) (h3 : v3 ≠ 0) (h5 : u5 ≠ 0) (h7 : u7 ≠ 0) (h8 : u8 ≠ 0) (h9 : u9 ≠ 0) :
    (v3 / b) / (u1 ^ 2 * (u7 / b) ^ 2) * (((u7 / b) * (x ^ 3 / b ^ 3))
        / ((u5 * (u7 * u9 / b ^ 2)) * (u8 / b) ^ 2) / ((x * v3 * v2 / b) * (x * v3 / b) ^ 2))
      = b ^ 4 / (u1 ^ 2 * v2 * v3 ^ 2 * u5) / (u7 ^ 2 * u8 ^ 2 * u9) := by
  field_simp

theorem p441_s2 (x b : ℂ) (hx : ‖x‖ < 1 / 10) (hx0 : x ≠ 0) (hb : ‖b‖ = 99 / 100)
    (h7 : b - x ≠ 0) (h8 : b - x ^ 2 ≠ 0) (h9 : b - (-x) ≠ 0) :
    (b⁻¹ - 1) / ((1 - b * x) ^ 2 * (1 - b⁻¹ * x) ^ 2) *
      (p441_g b x (b⁻¹ * x) / ((b⁻¹ * x - b * x) * (b⁻¹ * x - x) ^ 2))
      = p441_h2 x b / ((b - x) ^ 2 * (b - x ^ 2) ^ 2 * (b - (-x))) := by
  have hx1 : ‖x‖ < 1 := by linarith
  have hb0 : b ≠ 0 := p441_norm_ne (by norm_num) hb
  have hb1 : ‖b‖ < 1 := by rw [hb]; norm_num
  have hbb : b⁻¹ * b = 1 := inv_mul_cancel₀ hb0
  have r1 : b⁻¹ - 1 = (1 - b) / b := by rw [eq_div_iff hb0]; linear_combination hbb
  have r2 : 1 - b⁻¹ * x = (b - x) / b := by rw [eq_div_iff hb0]; linear_combination (-x) * hbb
  have r3 : (b⁻¹ * x) ^ 3 = x ^ 3 / b ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hb0)]
    linear_combination x ^ 3 * ((b⁻¹ * b) ^ 2 + b⁻¹ * b + 1) * hbb
  have r4 : 1 - b⁻¹ * x * b * x = 1 - x ^ 2 := by linear_combination (-x ^ 2) * hbb
  have r5 : 1 - b⁻¹ * x * b⁻¹ * x = (b - x) * (b - (-x)) / b ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hb0)]
    linear_combination (-x ^ 2 * (b⁻¹ * b + 1)) * hbb
  have r6 : 1 - b⁻¹ * x * x = (b - x ^ 2) / b := by
    rw [eq_div_iff hb0]; linear_combination (-x ^ 2) * hbb
  have r7 : b⁻¹ * x - b * x = x * (1 - b) * (1 + b) / b := by
    rw [eq_div_iff hb0]; linear_combination x * hbb
  have r8 : b⁻¹ * x - x = x * (1 - b) / b := by
    rw [eq_div_iff hb0]; linear_combination x * hbb
  unfold p441_g p441_h2
  rw [r4, r5, r6, r3, r7, r8, r2, r1]
  exact p441_s2gen b x (1 - b * x) (1 + b) (1 - b) (1 - x ^ 2) (b - x) (b - x ^ 2) (b - (-x))
    hb0 hx0 (p441_ne1 (p441_nm hb1 hx1)) (p441_one_add_ne hb1) (p441_ne1 hb1)
    (p441_ne1 (p441_p2 hx1)) h7 h8 h9

theorem p441_s3 (x b : ℂ) (hx : ‖x‖ < 1 / 10) (hx0 : x ≠ 0) (hb : ‖b‖ = 99 / 100)
    (h7 : b - x ≠ 0) (h8 : b - x ^ 2 ≠ 0) :
    (b⁻¹ - 1) / ((1 - b * x) ^ 2 * (1 - b⁻¹ * x) ^ 2) *
      (p441_gd b x x / ((x - b * x) * (x - b⁻¹ * x))
        - p441_g b x x * (1 / ((x - b * x) ^ 2 * (x - b⁻¹ * x)) + 1 / ((x - b * x) * (x - b⁻¹ * x) ^ 2)))
      = p441_h3 x b / ((b - x) ^ 2 * (b - x ^ 2) ^ 2) := by
  have hx1 : ‖x‖ < 1 := by linarith
  have hb0 : b ≠ 0 := p441_norm_ne (by norm_num) hb
  have hb1 : ‖b‖ < 1 := by rw [hb]; norm_num
  have hbb : b⁻¹ * b = 1 := inv_mul_cancel₀ hb0
  have r1 : b⁻¹ - 1 = (1 - b) / b := by rw [eq_div_iff hb0]; linear_combination hbb
  have r2 : 1 - b⁻¹ * x = (b - x) / b := by rw [eq_div_iff hb0]; linear_combination (-x) * hbb
  have r3 : 1 - x * b⁻¹ * x = (b - x ^ 2) / b := by
    rw [eq_div_iff hb0]; linear_combination (-x ^ 2) * hbb
  have r4 : 1 - x * b * x = 1 - b * x ^ 2 := by ring
  have r5 : 1 - x * x = 1 - x ^ 2 := by ring
  have r6 : x - b * x = x * (1 - b) := by ring
  have r7 : x - b⁻¹ * x = -(x * (1 - b)) / b := by
    rw [eq_div_iff hb0]; linear_combination (-x) * hbb
  have h1 : 1 - b * x ≠ 0 := p441_ne1 (p441_nm hb1 hx1)
  have h3 : 1 - b ≠ 0 := p441_ne1 hb1
  have h5 : 1 - x ^ 2 ≠ 0 := p441_ne1 (p441_p2 hx1)
  have h6 : 1 - b * x ^ 2 ≠ 0 := p441_ne1 (p441_nm hb1 (p441_p2 hx1))
  have h10 : 1 + x ≠ 0 := p441_one_add_ne hx1
  unfold p441_g p441_gd p441_h3
  rw [r3, r4, r5, r6, r7, r2, r1]
  field_simp
  ring

/-- The inner integral as the sum of three pieces with at most double poles in `b`. -/
theorem p441_inner' (x b : ℂ) (hx : ‖x‖ < 1 / 10) (hx0 : x ≠ 0)
    (hb : b ∈ Metric.sphere (0 : ℂ) (99 / 100)) :
    circleIntegral (fun a => OMA.S_mo_330905.integrand a b x) 0 (99 / 100) =
      2 * Real.pi * Complex.I * (p441_h1 x b / (b - x) ^ 2
        + p441_h2 x b / ((b - x) ^ 2 * (b - x ^ 2) ^ 2 * (b - (-x)))
        + p441_h3 x b / ((b - x) ^ 2 * (b - x ^ 2) ^ 2)) := by
  have hbn : ‖b‖ = 99 / 100 := mem_sphere_zero_iff_norm.1 hb
  have hx1 : ‖x‖ < 1 := by linarith
  have h7 : b - x ≠ 0 := p441_sub_ne (mem_ball_zero_iff.2 (by linarith)) hb
  have h8 : b - x ^ 2 ≠ 0 :=
    p441_sub_ne (mem_ball_zero_iff.2 (by rw [norm_pow]; nlinarith [norm_nonneg x])) hb
  have h9 : b - (-x) ≠ 0 := p441_sub_ne (mem_ball_zero_iff.2 (by rw [norm_neg]; linarith)) hb
  have hD := p441_g_ne b x x hx hbn hx1
  rw [p441_inner x b hx hx0 hbn, (p441_g_hd b x x hD).deriv]
  linear_combination (2 * Real.pi * Complex.I) * p441_s1 x b hx hx0 hbn h7
    + (2 * Real.pi * Complex.I) * p441_s2 x b hx hx0 hbn h7 h8 h9
    + (2 * Real.pi * Complex.I) * p441_s3 x b hx hx0 hbn h7 h8

/-- The final identity in `x` alone: the residues of the three pieces add up to the closed form. -/
theorem p441_final (x : ℂ) (hx : ‖x‖ < 1 / 10) (hx0 : x ≠ 0) :
    p441_h1d x x
    + (p441_h2 x (-x) / ((-x - x) ^ 2 * (-x - x ^ 2) ^ 2)
        + p441_h2d x x / ((x - -x) * (x - x ^ 2) ^ 2)
        - p441_h2 x x * (1 / ((x - -x) ^ 2 * (x - x ^ 2) ^ 2) + 2 / ((x - -x) * (x - x ^ 2) ^ 3))
        + p441_h2d x (x ^ 2) / ((x ^ 2 - -x) * (x ^ 2 - x) ^ 2)
        - p441_h2 x (x ^ 2) * (1 / ((x ^ 2 - -x) ^ 2 * (x ^ 2 - x) ^ 2)
            + 2 / ((x ^ 2 - -x) * (x ^ 2 - x) ^ 3)))
    + (p441_h3d x x / (x - x ^ 2) ^ 2 - 2 * p441_h3 x x / (x - x ^ 2) ^ 3
        + p441_h3d x (x ^ 2) / (x ^ 2 - x) ^ 2 - 2 * p441_h3 x (x ^ 2) / (x ^ 2 - x) ^ 3)
    = (x^10 - x^8 - x^7 + 2*x^6 + 2*x^5 + 2*x^4 - x^3 - x^2 + 1) /
        ((1 - x^2)^6 * (1 + x^2)^2 * (1 + x + x^2)^3) := by
  have hx1 : ‖x‖ < 1 := by linarith
  have k1 : 1 - x ≠ 0 := p441_ne1 hx1
  have k2 : 1 + x ≠ 0 := p441_one_add_ne hx1
  have k3 : 1 + x ^ 2 ≠ 0 := p441_one_add_ne (p441_p2 hx1)
  have k4 : 1 + x + x ^ 2 ≠ 0 := by
    have e : 1 + x + x ^ 2 = 1 + x * (1 + x) := by ring
    rw [e]
    refine p441_one_add_ne ?_
    rw [norm_mul]
    have h0 := norm_nonneg x
    have h1 : ‖1 + x‖ ≤ 1 + ‖x‖ := by
      have h2 := norm_add_le (1 : ℂ) x
      rw [norm_one] at h2
      exact h2
    nlinarith
  have k5 : x + 1 ≠ 0 := p441_add_one_ne hx1
  have k6 : x - 1 ≠ 0 := p441_sub_one_ne hx1
  have r1 : 1 - x * x = (1 - x) * (1 + x) := by ring
  have r2 : 1 - x ^ 2 * x ^ 2 = (1 - x) * (1 + x) * (1 + x ^ 2) := by ring
  have r3 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  have r4 : 1 - x * x ^ 2 = (1 - x) * (1 + x + x ^ 2) := by ring
  have r5 : 1 - x ^ 2 * x = (1 - x) * (1 + x + x ^ 2) := by ring
  have r6 : 1 - -x * x = 1 + x ^ 2 := by ring
  have r7 : 1 + -x = 1 - x := by ring
  have r8 : 1 - -x = 1 + x := by ring
  have r9 : -x - x = -(2 * x) := by ring
  have r10 : -x - x ^ 2 = -(x * (1 + x)) := by ring
  have r11 : x - -x = 2 * x := by ring
  have r12 : x - x ^ 2 = x * (1 - x) := by ring
  have r13 : x ^ 2 - -x = x * (1 + x) := by ring
  have r14 : x ^ 2 - x = -(x * (1 - x)) := by ring
  unfold p441_h1d p441_h2 p441_h2d p441_h3 p441_h3d
  simp only [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14]
  field_simp
  ring

/-- The outer integral of the three pieces. -/
theorem p441_outer (x : ℂ) (hx : ‖x‖ < 1 / 10) (hx0 : x ≠ 0) :
    p441_HI (fun b => 2 * Real.pi * Complex.I * (p441_h1 x b / (b - x) ^ 2
        + p441_h2 x b / ((b - x) ^ 2 * (b - x ^ 2) ^ 2 * (b - (-x)))
        + p441_h3 x b / ((b - x) ^ 2 * (b - x ^ 2) ^ 2))) (99 / 100)
      ((2 * Real.pi * Complex.I) ^ 2 *
        (x^10 - x^8 - x^7 + 2*x^6 + 2*x^5 + 2*x^4 - x^3 - x^2 + 1) /
        ((1 - x^2)^6 * (1 + x^2)^2 * (1 + x + x^2)^3)) := by
  have hx1 : ‖x‖ < 1 := by linarith
  have hc : Metric.closedBall (0 : ℂ) (99 / 100) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hpb : x ∈ Metric.ball (0 : ℂ) (99 / 100) := mem_ball_zero_iff.2 (by linarith)
  have hqb : x ^ 2 ∈ Metric.ball (0 : ℂ) (99 / 100) :=
    mem_ball_zero_iff.2 (by rw [norm_pow]; nlinarith [norm_nonneg x])
  have hsb : -x ∈ Metric.ball (0 : ℂ) (99 / 100) :=
    mem_ball_zero_iff.2 (by rw [norm_neg]; linarith)
  have hpq : x - x ^ 2 ≠ 0 := by
    have e : x - x ^ 2 = x * (1 - x) := by ring
    rw [e]
    exact mul_ne_zero hx0 (p441_ne1 hx1)
  have hps : x - -x ≠ 0 := by
    have e : x - -x = 2 * x := by ring
    rw [e]
    exact mul_ne_zero two_ne_zero hx0
  have hqs : x ^ 2 - -x ≠ 0 := by
    have e : x ^ 2 - -x = x * (x + 1) := by ring
    rw [e]
    exact mul_ne_zero hx0 (p441_add_one_ne hx1)
  have H := p441_HI_cmul (2 * Real.pi * Complex.I) (p441_HI_add (p441_HI_add
    (p441_c2 Metric.isOpen_ball hc (p441_h1_diff x hx) hpb)
    (p441_eC Metric.isOpen_ball hc (p441_h2_diff x hx) hpb hqb hsb hpq hps hqs))
    (p441_eD Metric.isOpen_ball hc (p441_h3_diff x hx) hpb hqb hpq))
  refine p441_HI_val H ?_
  rw [(p441_h1_hd x x (p441_h1_ne x x hx hx1)).deriv, (p441_h2_hd x x (p441_h2_ne x x hx hx1)).deriv,
    (p441_h2_hd x (x ^ 2) (p441_h2_ne x (x ^ 2) hx (p441_p2 hx1))).deriv,
    (p441_h3_hd x x (p441_h3_ne x x hx hx1)).deriv,
    (p441_h3_hd x (x ^ 2) (p441_h3_ne x (x ^ 2) hx (p441_p2 hx1))).deriv]
  linear_combination (2 * Real.pi * Complex.I) ^ 2 * p441_final x hx hx0

theorem p441_z1 (c : ℂ) :
    p441_HI (fun a : ℂ => (a⁻¹ - 1) * c) (99 / 100) (2 * Real.pi * Complex.I * c) := by
  have hw : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (99 / 100) := Metric.mem_ball_self (by norm_num)
  have hd : DifferentiableOn ℂ (fun z : ℂ => (1 - z) * c) Set.univ :=
    (by fun_prop : Differentiable ℂ (fun z : ℂ => (1 - z) * c)).differentiableOn
  have H := p441_c1 (Set.subset_univ _) hd hw
  refine p441_HI_val (p441_HI_congr (by norm_num) H ?_) (by ring)
  intro a ha
  have ha0 : a ≠ 0 := p441_norm_ne (by norm_num) (mem_sphere_zero_iff_norm.1 ha)
  rw [sub_zero]
  field_simp

theorem p441_zero : OMA.S_mo_330905.doubleIntegral 0 = (2 * Real.pi * Complex.I) ^ 2 := by
  have e : (fun b : ℂ => circleIntegral (fun a => OMA.S_mo_330905.integrand a b 0) 0 (99 / 100))
      = fun b : ℂ => 2 * Real.pi * Complex.I * ((b⁻¹ - 1) * 1) := by
    funext b
    have e1 : (fun a => OMA.S_mo_330905.integrand a b 0) = fun a : ℂ => (a⁻¹ - 1) * (b⁻¹ - 1) := by
      funext a
      unfold OMA.S_mo_330905.integrand
      simp only [mul_zero, sub_zero, one_pow, mul_one, div_one]
    rw [e1, (p441_z1 (b⁻¹ - 1)).2, mul_one]
  have H := p441_HI_cmul (2 * Real.pi * Complex.I) (p441_z1 1)
  unfold OMA.S_mo_330905.doubleIntegral
  rw [e, H.2]
  ring

end Mo330905Corrected

open OMA.S_mo_330905 Mo330905Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_330905.main := by
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0, p441_zero]
    norm_num
  · exact (p441_HI_congr (f := fun b => circleIntegral (fun a => integrand a b x) 0 (99 / 100))
      (by norm_num) (p441_outer x hx hx0) (fun b hb => p441_inner' x b hx hx0 hb)).2
