import OMAStatements.S_mo_277481

import Mathlib

/-!
# MathOverflow 277481 with a nonempty domain of the metric: a quadratic centre with nonzero curvature

The field P = −y + x² − y², Q = x + 2xy is z′ = iz + z² in the complex coordinate z = x + iy; both polynomials have
total degree exactly 2. With w = 1/z the equation becomes w′ = −iw − 1, so w = i + c·e^(−it): every trajectory near
the origin is closed with period 2π, and the origin is a centre. In real terms the trajectory through (a, b) is
(U, −V)/(U² + V²) with U = c₁ cos t + c₂ sin t, V = 1 + c₂ cos t − c₁ sin t. On the other hand yP − xQ = −2 at
(0, 1), so this point lies in the domain of the metric, and the Brioschi formula with the twelve values
E = 1, F = 0, G = 1, E_x = 0, E_y = −2, E_yy = 6, F_x = 1/2, F_y = 0, F_xy = 19/4, G_x = 0, G_xx = 0, G_y = 2
gives Gaussian curvature 5/4 there. So the centre condition holds and the curvature condition fails.
-/

namespace Mo277481Changed
open OMA.S_mo_277481

noncomputable def p261P : MvPolynomial (Fin 2) ℝ :=
  -MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2

noncomputable def p261Q : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1

theorem p261_evP (p : ℝ × ℝ) : ev p261P p = -p.2 + p.1 ^ 2 - p.2 ^ 2 := by
  simp only [ev, Nat.succ_eq_add_one, Nat.reduceAdd, p261P, Fin.isValue, map_sub, map_add, map_neg,
    MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_pow,
    Matrix.cons_val_zero]

theorem p261_evQ (p : ℝ × ℝ) : ev p261Q p = p.1 + 2 * p.1 * p.2 := by
  simp only [ev, Nat.succ_eq_add_one, Nat.reduceAdd, p261Q, Fin.isValue, map_add,
    MvPolynomial.eval_X, Matrix.cons_val_zero, map_mul, MvPolynomial.eval_C, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

theorem p261_degP : p261P.totalDegree = 2 := by
  apply le_antisymm
  · unfold p261P
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X]; norm_num
      · rw [MvPolynomial.totalDegree_X_pow]
    · rw [MvPolynomial.totalDegree_X_pow]
  · have h : (Finsupp.single (0 : Fin 2) 2) ∈ p261P.support := by
      rw [MvPolynomial.mem_support_iff]
      unfold p261P
      simp only [Fin.isValue, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
        MvPolynomial.coeff_neg, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, one_ne_zero,
        OfNat.one_ne_ofNat, and_self, OfNat.ofNat_ne_zero, or_self, ↓reduceIte, neg_zero,
        MvPolynomial.coeff_X_pow, zero_add, and_true, sub_zero, ne_eq, not_false_eq_true]
    have := MvPolynomial.le_totalDegree h
    simpa only [ge_iff_le, Fin.isValue, Finsupp.sum_single_index] using this

theorem p261_degQ : p261Q.totalDegree = 2 := by
  have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ≠ 0 := MvPolynomial.X_ne_zero 1
  have hC : (MvPolynomial.C 2 : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]; norm_num
  have h2 : (MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) ℝ).totalDegree = 2 := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain (mul_ne_zero hC hX0) hX1,
      MvPolynomial.totalDegree_mul_of_isDomain hC hX0, MvPolynomial.totalDegree_C,
      MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
  unfold p261Q
  rw [MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt, h2]
  rw [h2, MvPolynomial.totalDegree_X]; norm_num

theorem p261_psi (x y : ℝ) (h1 : x ^ 2 + y ^ 2 ≠ 0) : psiV p261P p261Q (x, y) = -(1 + y) := by
  unfold psiV
  rw [p261_evP, p261_evQ, div_eq_iff h1]
  ring

theorem p261_fa (x y : ℝ) (h1 : x ^ 2 + y ^ 2 ≠ 0) (h2 : 1 + y ≠ 0) :
    fa p261P p261Q (x, y) = (y + y ^ 2 - x ^ 2) / (1 + y) := by
  unfold fa
  rw [p261_psi x y h1, p261_evP]
  field_simp
  ring

theorem p261_fc (x y : ℝ) (h1 : x ^ 2 + y ^ 2 ≠ 0) (h2 : 1 + y ≠ 0) :
    fc p261P p261Q (x, y) = -(x * (1 + 2 * y)) / (1 + y) := by
  unfold fc
  rw [p261_psi x y h1, p261_evQ]
  field_simp

theorem p261_fdet (x y : ℝ) (h1 : x ^ 2 + y ^ 2 ≠ 0) (h2 : 1 + y ≠ 0) :
    fdet p261P p261Q (x, y) = 1 := by
  unfold fdet
  rw [p261_fa x y h1 h2, p261_fc x y h1 h2]
  unfold fb fd
  field_simp
  ring

theorem p261_E (x y : ℝ) (h1 : x ^ 2 + y ^ 2 ≠ 0) (h2 : 1 + y ≠ 0) :
    metE p261P p261Q (x, y) = (x * (1 + 2 * y) / (1 + y)) ^ 2 + (y / (x ^ 2 + y ^ 2)) ^ 2 := by
  unfold metE
  rw [p261_fdet x y h1 h2, p261_fc x y h1 h2]
  unfold fd
  simp only [one_pow, div_one, neg_div, neg_sq]

theorem p261_F (x y : ℝ) (h1 : x ^ 2 + y ^ 2 ≠ 0) (h2 : 1 + y ≠ 0) :
    metF p261P p261Q (x, y) = x * (1 + 2 * y) * (y + y ^ 2 - x ^ 2) / (1 + y) ^ 2
      - x * y / (x ^ 2 + y ^ 2) ^ 2 := by
  unfold metF
  rw [p261_fdet x y h1 h2, p261_fc x y h1 h2, p261_fa x y h1 h2]
  unfold fb fd
  field_simp
  ring

theorem p261_G (x y : ℝ) (h1 : x ^ 2 + y ^ 2 ≠ 0) (h2 : 1 + y ≠ 0) :
    metG p261P p261Q (x, y) = ((y + y ^ 2 - x ^ 2) / (1 + y)) ^ 2 + (x / (x ^ 2 + y ^ 2)) ^ 2 := by
  unfold metG
  rw [p261_fdet x y h1 h2, p261_fa x y h1 h2]
  unfold fb
  simp only [one_pow, div_one]

theorem p261_regular (a b : ℝ) (hne : (a, b) ≠ (0 : ℝ × ℝ))
    (hlt : a ^ 2 + b ^ 2 < (1 / 2 : ℝ) ^ 2) :
    (ev p261P (a, b), ev p261Q (a, b)) ≠ 0 := by
  intro h
  rw [Prod.mk_eq_zero, p261_evP, p261_evQ] at h
  obtain ⟨hP, hQ⟩ := h
  dsimp only at hP hQ
  have hb2 : b ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg a]
  have hb := abs_lt_of_sq_lt_sq' hb2 (by norm_num)
  have ha : a = 0 := by
    have h3 : a * (1 + 2 * b) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact h4
    · linarith [hb.1]
  have hb0 : b = 0 := by
    have h3 : b * (1 + b) = 0 := by
      rw [ha] at hP
      nlinarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact h4
    · linarith [hb.1]
  exact hne (Prod.mk_eq_zero.mpr ⟨ha, hb0⟩)

theorem p261_den (c1 c2 : ℝ) (hc : c1 ^ 2 + c2 ^ 2 ≠ 1) (t : ℝ) :
    (c1 * Real.cos t + c2 * Real.sin t) * (c1 * Real.cos t + c2 * Real.sin t) +
      (1 + c2 * Real.cos t - c1 * Real.sin t) * (1 + c2 * Real.cos t - c1 * Real.sin t) ≠ 0 := by
  intro h0
  obtain ⟨hu, hv⟩ := mul_self_add_mul_self_eq_zero.mp h0
  have hs := Real.sin_sq_add_cos_sq t
  apply hc
  linear_combination (-(c1 ^ 2 + c2 ^ 2)) * hs + (c1 * Real.cos t + c2 * Real.sin t) * hu +
    ((1 + c2 * Real.cos t - c1 * Real.sin t) - 2) * hv

theorem p261_traj (c1 c2 : ℝ) (hc : c1 ^ 2 + c2 ^ 2 ≠ 1) :
    IsTrajectory p261P p261Q (fun t : ℝ =>
      ((c1 * Real.cos t + c2 * Real.sin t) /
          ((c1 * Real.cos t + c2 * Real.sin t) * (c1 * Real.cos t + c2 * Real.sin t) +
            (1 + c2 * Real.cos t - c1 * Real.sin t) * (1 + c2 * Real.cos t - c1 * Real.sin t)),
        -(1 + c2 * Real.cos t - c1 * Real.sin t) /
          ((c1 * Real.cos t + c2 * Real.sin t) * (c1 * Real.cos t + c2 * Real.sin t) +
            (1 + c2 * Real.cos t - c1 * Real.sin t) *
              (1 + c2 * Real.cos t - c1 * Real.sin t)))) := by
  intro t
  have hD0 := p261_den c1 c2 hc t
  have hU : HasDerivAt (fun t : ℝ => c1 * Real.cos t + c2 * Real.sin t)
      (c1 * (-Real.sin t) + c2 * Real.cos t) t :=
    ((Real.hasDerivAt_cos t).const_mul c1).fun_add ((Real.hasDerivAt_sin t).const_mul c2)
  have hV : HasDerivAt (fun t : ℝ => 1 + c2 * Real.cos t - c1 * Real.sin t)
      (c2 * (-Real.sin t) - c1 * Real.cos t) t :=
    (((Real.hasDerivAt_cos t).const_mul c2).const_add 1).fun_sub
      ((Real.hasDerivAt_sin t).const_mul c1)
  have hD := (hU.fun_mul hU).fun_add (hV.fun_mul hV)
  have hx := hU.fun_div hD hD0
  have hy := hV.fun_neg.fun_div hD hD0
  rw [p261_evP, p261_evQ]
  dsimp only
  refine (hx.prodMk hy).congr_deriv ?_
  rw [Prod.mk.injEq]
  constructor
  · field_simp
    ring
  · field_simp
    ring

theorem p261_center : IsCenter p261P p261Q := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  rintro ⟨a, b⟩ hne hlt
  dsimp only at hlt
  refine ⟨p261_regular a b hne hlt, ?_⟩
  have hr : 0 < a ^ 2 + b ^ 2 := by
    rcases eq_or_ne a 0 with ha | ha
    · rcases eq_or_ne b 0 with hb | hb
      · exact absurd (Prod.mk_eq_zero.mpr ⟨ha, hb⟩) hne
      · positivity
    · positivity
  have hr0 : a ^ 2 + b ^ 2 ≠ 0 := ne_of_gt hr
  have hb2 : b ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg a]
  have hb := abs_lt_of_sq_lt_sq' hb2 (by norm_num)
  have hc : (a / (a ^ 2 + b ^ 2)) ^ 2 + (-b / (a ^ 2 + b ^ 2) - 1) ^ 2 ≠ 1 := by
    have h1 : (a / (a ^ 2 + b ^ 2)) ^ 2 + (-b / (a ^ 2 + b ^ 2) - 1) ^ 2
        = 1 + (1 + 2 * b) / (a ^ 2 + b ^ 2) := by
      field_simp
      ring
    rw [h1]
    have h2 : 0 < (1 + 2 * b) / (a ^ 2 + b ^ 2) := div_pos (by linarith [hb.1]) hr
    linarith
  refine ⟨_, 2 * Real.pi, by positivity, ?_, ?_,
    p261_traj (a / (a ^ 2 + b ^ 2)) (-b / (a ^ 2 + b ^ 2) - 1) hc⟩
  · have hD0 := p261_den (a / (a ^ 2 + b ^ 2)) (-b / (a ^ 2 + b ^ 2) - 1) hc 0
    have hi := mul_inv_cancel₀ hr0
    simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, sub_zero] at hD0 ⊢
    rw [Prod.mk.injEq]
    constructor
    · rw [div_eq_iff hD0]
      linear_combination (-(a * (a ^ 2 + b ^ 2)⁻¹)) * hi
    · rw [div_eq_iff hD0]
      linear_combination (-(b * (a ^ 2 + b ^ 2)⁻¹)) * hi
  · intro t
    simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem p261_dcongr {f g : ℝ → ℝ} {a g' : ℝ} (h : Filter.EventuallyEq (nhds a) f g)
    (hg : HasDerivAt g g' a) : deriv f a = g' := by
  rw [Filter.EventuallyEq.deriv_eq h]
  exact hg.deriv

theorem p261_sq (t : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * t) t := by
  have h := (hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)
  have hf : (fun y : ℝ => y ^ 2) = fun y => y * y := _root_.funext fun y => pow_two y
  rw [hf]
  exact h.congr_deriv (by ring)

theorem p261_hu (t : ℝ) : HasDerivAt (fun y : ℝ => (y ^ 2 + 1)⁻¹)
    (-(2 * t) * ((t ^ 2 + 1)⁻¹ * (t ^ 2 + 1)⁻¹)) t := by
  have h0 : t ^ 2 + 1 ≠ 0 := by positivity
  refine (((p261_sq t).add_const 1).fun_inv h0).congr_deriv ?_
  rw [div_eq_mul_inv, pow_two (t ^ 2 + 1), mul_inv]

theorem p261_E1 (t : ℝ) : metE p261P p261Q (t, 1)
    = 9 / 4 * t ^ 2 + (t ^ 2 + 1)⁻¹ * (t ^ 2 + 1)⁻¹ := by
  have h0 : t ^ 2 + 1 ≠ 0 := by positivity
  rw [p261_E t 1 (by positivity) (by norm_num)]
  field_simp
  ring

theorem p261_F1 (t : ℝ) : metF p261P p261Q (t, 1)
    = 3 / 4 * (t * (2 - t ^ 2)) - t * ((t ^ 2 + 1)⁻¹ * (t ^ 2 + 1)⁻¹) := by
  have h0 : t ^ 2 + 1 ≠ 0 := by positivity
  rw [p261_F t 1 (by positivity) (by norm_num)]
  field_simp
  ring

theorem p261_G1 (t : ℝ) : metG p261P p261Q (t, 1)
    = 1 / 4 * ((2 - t ^ 2) * (2 - t ^ 2)) + t * (t ^ 2 + 1)⁻¹ * (t * (t ^ 2 + 1)⁻¹) := by
  have h0 : t ^ 2 + 1 ≠ 0 := by positivity
  rw [p261_G t 1 (by positivity) (by norm_num)]
  field_simp
  ring

theorem p261_E0 (s : ℝ) (hs : 0 < s) : metE p261P p261Q (0, s) = s⁻¹ * s⁻¹ := by
  have h0 : s ≠ 0 := ne_of_gt hs
  rw [p261_E 0 s (by positivity) (by positivity)]
  field_simp
  ring

theorem p261_F0 (s : ℝ) (hs : 0 < s) : metF p261P p261Q (0, s) = 0 := by
  rw [p261_F 0 s (by positivity) (by positivity)]
  simp only [zero_mul, zero_div, sub_zero]

theorem p261_G0 (s : ℝ) (hs : 0 < s) : metG p261P p261Q (0, s) = s ^ 2 := by
  have h0 : s ≠ 0 := ne_of_gt hs
  have h1 : 1 + s ≠ 0 := by positivity
  rw [p261_G 0 s (by positivity) h1]
  field_simp
  ring

theorem p261_Fs (x s : ℝ) (hs : 0 < s) : metF p261P p261Q (x, s)
    = x * ((1 + 2 * s) * (s + s ^ 2 - x ^ 2) * ((1 + s)⁻¹ * (1 + s)⁻¹))
      - x * (s * ((x ^ 2 + s ^ 2)⁻¹ * (x ^ 2 + s ^ 2)⁻¹)) := by
  have h1 : x ^ 2 + s ^ 2 ≠ 0 := by positivity
  have h2 : 1 + s ≠ 0 := by positivity
  rw [p261_F x s h1 h2]
  field_simp

theorem p261_dE1 : HasDerivAt
    (fun t : ℝ => 9 / 4 * t ^ 2 + (t ^ 2 + 1)⁻¹ * (t ^ 2 + 1)⁻¹) 0 0 := by
  refine (((p261_sq 0).const_mul (9 / 4)).fun_add
    ((p261_hu 0).fun_mul (p261_hu 0))).congr_deriv ?_
  norm_num

theorem p261_dF1 : HasDerivAt
    (fun t : ℝ => 3 / 4 * (t * (2 - t ^ 2)) - t * ((t ^ 2 + 1)⁻¹ * (t ^ 2 + 1)⁻¹))
    (1 / 2) 0 := by
  have hx := hasDerivAt_id' (0 : ℝ)
  refine (((hx.fun_mul ((p261_sq 0).const_sub 2)).const_mul (3 / 4)).fun_sub
    (hx.fun_mul ((p261_hu 0).fun_mul (p261_hu 0)))).congr_deriv ?_
  norm_num

theorem p261_dG1 (t : ℝ) : HasDerivAt
    (fun t : ℝ => 1 / 4 * ((2 - t ^ 2) * (2 - t ^ 2))
      + t * (t ^ 2 + 1)⁻¹ * (t * (t ^ 2 + 1)⁻¹))
    (2 * (t * ((t ^ 2 + 1)⁻¹ * (t ^ 2 + 1)⁻¹)) - t * (2 - t ^ 2)
      - 4 * (t ^ 2 * t * ((t ^ 2 + 1)⁻¹ * (t ^ 2 + 1)⁻¹ * (t ^ 2 + 1)⁻¹))) t := by
  have hx := hasDerivAt_id' t
  have hq := (p261_sq t).const_sub 2
  have hv := hx.fun_mul (p261_hu t)
  refine (((hq.fun_mul hq).const_mul (1 / 4)).fun_add (hv.fun_mul hv)).congr_deriv ?_
  ring

theorem p261_ddG1 : HasDerivAt
    (fun t : ℝ => 2 * (t * ((t ^ 2 + 1)⁻¹ * (t ^ 2 + 1)⁻¹)) - t * (2 - t ^ 2)
      - 4 * (t ^ 2 * t * ((t ^ 2 + 1)⁻¹ * (t ^ 2 + 1)⁻¹ * (t ^ 2 + 1)⁻¹))) 0 0 := by
  have hx := hasDerivAt_id' (0 : ℝ)
  have hu := p261_hu 0
  refine ((((hx.fun_mul (hu.fun_mul hu)).const_mul 2).fun_sub
    (hx.fun_mul ((p261_sq 0).const_sub 2))).fun_sub
    ((((p261_sq 0).fun_mul hx).fun_mul ((hu.fun_mul hu).fun_mul hu)).const_mul 4)).congr_deriv ?_
  norm_num

theorem p261_dFs (x : ℝ) : HasDerivAt
    (fun s : ℝ => x * ((1 + 2 * s) * (s + s ^ 2 - x ^ 2) * ((1 + s)⁻¹ * (1 + s)⁻¹))
      - x * (s * ((x ^ 2 + s ^ 2)⁻¹ * (x ^ 2 + s ^ 2)⁻¹)))
    (1 / 4 * (x * (7 + x ^ 2)) - x * ((x ^ 2 + 1)⁻¹ * (x ^ 2 + 1)⁻¹)
      + 4 * (x * ((x ^ 2 + 1)⁻¹ * (x ^ 2 + 1)⁻¹ * (x ^ 2 + 1)⁻¹))) 1 := by
  have hs := hasDerivAt_id' (1 : ℝ)
  have h0 : x ^ 2 + 1 ≠ 0 := by positivity
  have h1 : (1 : ℝ) + 1 ≠ 0 := by norm_num
  have h2 : x ^ 2 + (1 : ℝ) ^ 2 ≠ 0 := by positivity
  have hp := ((hs.const_mul 2).const_add 1).fun_mul
    ((hs.fun_add (p261_sq 1)).sub_const (x ^ 2))
  have hi := (hs.const_add 1).fun_inv h1
  have hj := ((p261_sq 1).const_add (x ^ 2)).fun_inv h2
  refine (((hp.fun_mul (hi.fun_mul hi)).const_mul x).fun_sub
    ((hs.fun_mul (hj.fun_mul hj)).const_mul x)).congr_deriv ?_
  field_simp
  ring

theorem p261_dH : HasDerivAt
    (fun x : ℝ => 1 / 4 * (x * (7 + x ^ 2)) - x * ((x ^ 2 + 1)⁻¹ * (x ^ 2 + 1)⁻¹)
      + 4 * (x * ((x ^ 2 + 1)⁻¹ * (x ^ 2 + 1)⁻¹ * (x ^ 2 + 1)⁻¹))) (19 / 4) 0 := by
  have hx := hasDerivAt_id' (0 : ℝ)
  have hu := p261_hu 0
  refine ((((hx.fun_mul ((p261_sq 0).const_add 7)).const_mul (1 / 4)).fun_sub
    (hx.fun_mul (hu.fun_mul hu))).fun_add
    ((hx.fun_mul ((hu.fun_mul hu).fun_mul hu)).const_mul 4)).congr_deriv ?_
  norm_num

theorem p261_dinv2 (s : ℝ) (hs : s ≠ 0) : HasDerivAt (fun y : ℝ => y⁻¹ * y⁻¹)
    (-2 * (s⁻¹ * s⁻¹ * s⁻¹)) s := by
  have hi := (hasDerivAt_id' s).fun_inv hs
  refine (hi.fun_mul hi).congr_deriv ?_
  field_simp
  ring

theorem p261_dinv3 : HasDerivAt (fun y : ℝ => -2 * (y⁻¹ * y⁻¹ * y⁻¹)) 6 1 := by
  have hi := (hasDerivAt_id' (1 : ℝ)).fun_inv one_ne_zero
  refine (((hi.fun_mul hi).fun_mul hi).const_mul (-2)).congr_deriv ?_
  norm_num

theorem p261_Ex : dx (metE p261P p261Q) (0, 1) = 0 := by
  show deriv (fun t : ℝ => metE p261P p261Q (t, 1)) 0 = 0
  refine p261_dcongr ?_ p261_dE1
  exact Filter.Eventually.of_forall p261_E1

theorem p261_Ey_at (t : ℝ) (ht : 0 < t) :
    dy (metE p261P p261Q) (0, t) = -2 * (t⁻¹ * t⁻¹ * t⁻¹) := by
  show deriv (fun s : ℝ => metE p261P p261Q (0, s)) t = -2 * (t⁻¹ * t⁻¹ * t⁻¹)
  refine p261_dcongr ?_ (p261_dinv2 t (ne_of_gt ht))
  exact Filter.eventually_of_mem (Ioi_mem_nhds ht) (fun s hs => p261_E0 s (Set.mem_Ioi.mp hs))

theorem p261_Ey : dy (metE p261P p261Q) (0, 1) = -2 := by
  rw [p261_Ey_at 1 one_pos]
  norm_num

theorem p261_Eyy : dy (dy (metE p261P p261Q)) (0, 1) = 6 := by
  show deriv (fun t : ℝ => dy (metE p261P p261Q) (0, t)) 1 = 6
  refine p261_dcongr ?_ p261_dinv3
  exact Filter.eventually_of_mem (Ioi_mem_nhds one_pos)
    (fun t ht => p261_Ey_at t (Set.mem_Ioi.mp ht))

theorem p261_Fx : dx (metF p261P p261Q) (0, 1) = 1 / 2 := by
  show deriv (fun t : ℝ => metF p261P p261Q (t, 1)) 0 = 1 / 2
  refine p261_dcongr ?_ p261_dF1
  exact Filter.Eventually.of_forall p261_F1

theorem p261_Fy : dy (metF p261P p261Q) (0, 1) = 0 := by
  show deriv (fun s : ℝ => metF p261P p261Q (0, s)) 1 = 0
  refine p261_dcongr ?_ (hasDerivAt_const (1 : ℝ) (0 : ℝ))
  exact Filter.eventually_of_mem (Ioi_mem_nhds one_pos)
    (fun s hs => p261_F0 s (Set.mem_Ioi.mp hs))

theorem p261_Fy_at (x : ℝ) : dy (metF p261P p261Q) (x, 1)
    = 1 / 4 * (x * (7 + x ^ 2)) - x * ((x ^ 2 + 1)⁻¹ * (x ^ 2 + 1)⁻¹)
      + 4 * (x * ((x ^ 2 + 1)⁻¹ * (x ^ 2 + 1)⁻¹ * (x ^ 2 + 1)⁻¹)) := by
  show deriv (fun s : ℝ => metF p261P p261Q (x, s)) 1
    = 1 / 4 * (x * (7 + x ^ 2)) - x * ((x ^ 2 + 1)⁻¹ * (x ^ 2 + 1)⁻¹)
      + 4 * (x * ((x ^ 2 + 1)⁻¹ * (x ^ 2 + 1)⁻¹ * (x ^ 2 + 1)⁻¹))
  refine p261_dcongr ?_ (p261_dFs x)
  exact Filter.eventually_of_mem (Ioi_mem_nhds one_pos)
    (fun s hs => p261_Fs x s (Set.mem_Ioi.mp hs))

theorem p261_Fyx : dx (dy (metF p261P p261Q)) (0, 1) = 19 / 4 := by
  show deriv (fun t : ℝ => dy (metF p261P p261Q) (t, 1)) 0 = 19 / 4
  refine p261_dcongr ?_ p261_dH
  exact Filter.Eventually.of_forall p261_Fy_at

theorem p261_Gx_at (t : ℝ) : dx (metG p261P p261Q) (t, 1)
    = 2 * (t * ((t ^ 2 + 1)⁻¹ * (t ^ 2 + 1)⁻¹)) - t * (2 - t ^ 2)
      - 4 * (t ^ 2 * t * ((t ^ 2 + 1)⁻¹ * (t ^ 2 + 1)⁻¹ * (t ^ 2 + 1)⁻¹)) := by
  show deriv (fun r : ℝ => metG p261P p261Q (r, 1)) t
    = 2 * (t * ((t ^ 2 + 1)⁻¹ * (t ^ 2 + 1)⁻¹)) - t * (2 - t ^ 2)
      - 4 * (t ^ 2 * t * ((t ^ 2 + 1)⁻¹ * (t ^ 2 + 1)⁻¹ * (t ^ 2 + 1)⁻¹))
  refine p261_dcongr ?_ (p261_dG1 t)
  exact Filter.Eventually.of_forall p261_G1

theorem p261_Gx : dx (metG p261P p261Q) (0, 1) = 0 := by
  rw [p261_Gx_at 0]
  norm_num

theorem p261_Gxx : dx (dx (metG p261P p261Q)) (0, 1) = 0 := by
  show deriv (fun t : ℝ => dx (metG p261P p261Q) (t, 1)) 0 = 0
  refine p261_dcongr ?_ p261_ddG1
  exact Filter.Eventually.of_forall p261_Gx_at

theorem p261_Gy : dy (metG p261P p261Q) (0, 1) = 2 := by
  show deriv (fun s : ℝ => metG p261P p261Q (0, s)) 1 = 2
  refine p261_dcongr ?_ ((p261_sq 1).congr_deriv (by norm_num))
  exact Filter.eventually_of_mem (Ioi_mem_nhds one_pos)
    (fun s hs => p261_G0 s (Set.mem_Ioi.mp hs))

theorem p261_E01 : metE p261P p261Q (0, 1) = 1 := by
  rw [p261_E 0 1 (by norm_num) (by norm_num)]
  norm_num

theorem p261_F01 : metF p261P p261Q (0, 1) = 0 := by
  rw [p261_F 0 1 (by norm_num) (by norm_num)]
  norm_num

theorem p261_G01 : metG p261P p261Q (0, 1) = 1 := by
  rw [p261_G 0 1 (by norm_num) (by norm_num)]
  norm_num

theorem p261_det3 (a b c d e f g h i : ℝ) :
    Matrix.det !![a, b, c; d, e, f; g, h, i] =
      a * e * i - a * f * h - b * d * i + b * f * g + c * d * h - c * e * g :=
  Matrix.det_fin_three _

theorem p261_curv :
    gaussCurv (metE p261P p261Q) (metF p261P p261Q) (metG p261P p261Q) (0, 1) = 5 / 4 := by
  unfold gaussCurv
  rw [p261_det3, p261_det3]
  simp only [p261_Eyy, p261_Fyx, p261_Gxx, p261_Ex, p261_Ey, p261_Fx, p261_Fy, p261_Gx, p261_Gy,
    p261_E01, p261_F01, p261_G01]
  norm_num

end Mo277481Changed

open OMA.S_mo_277481 Mo277481Changed in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277481.main) := by
  intro h
  have hne : ((0, 1) : ℝ × ℝ).2 * ev p261P (0, 1)
      - ((0, 1) : ℝ × ℝ).1 * ev p261Q (0, 1) ≠ 0 := by
    rw [p261_evP, p261_evQ]
    norm_num
  have h0P : ev p261P 0 = 0 := by
    rw [p261_evP]
    simp only [Prod.fst_zero, Prod.snd_zero]
    norm_num
  have h0Q : ev p261Q 0 = 0 := by
    rw [p261_evQ]
    simp only [Prod.fst_zero, Prod.snd_zero]
    norm_num
  have hK := (h p261P p261Q p261_degP p261_degQ h0P h0Q ⟨(0, 1), hne⟩).mp p261_center (0, 1) hne
  rw [p261_curv] at hK
  norm_num at hK
