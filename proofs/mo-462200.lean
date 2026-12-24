import OMAStatements.S_mo_462200

import Mathlib

/-!
# MathOverflow 462200 with matched phases: the estimate is still false

Take g = 0, q = 0, h = 1 and f(y) = r/(1 - r) with r = exp(-π y²)/2, i.e. f(y) = Σ_{n ≥ 1} 2^(-n) exp(-π n y²).
f is analytic (`p306_contDiff`) and 0 ≤ f(y) ≤ exp(-π y²) ≤ e·exp(-|y|) (`p306_decay`). With g = 0 the distance
term is `dsq 0 0 p = p²` (`p306_dsq`) and the overlap is `coeff 1` times
J(p) = ∫ exp(-π y²) f(y) exp(-2π i p y) dy (`p306_overlap`). Term by term (dominated convergence for the series,
`p306_hasSum_integral`)
    J(p) = Σ_{n ≥ 0} 2^(-(n+1)) (n+2)^(-1/2) exp(-π p² / (n+2)),
a sum of positive terms, so |J(p)| is at least its N-th term (`p306_lower`). A bound
|overlap| ≤ F(0)·exp(-C₂ p²) for all p would give, with N ≥ 2π/C₂, a constant K > 0 with
K·exp(C₂ p²/2) ≤ F(0) for every p, which is impossible (`p306_final`). So the transform decays only like
exp(-c|p|), not like a Gaussian, although f is analytic and decays faster than any exponential.
Since g = 0, the phase convention plays no role in this counterexample.
-/

namespace Mo462200Corrected
open OMA.S_mo_462200

-- Witness: f(y) = r / (1 - r) with r = exp(-pi y^2) / 2, that is f(y) = sum_{n >= 1} 2^(-n) exp(-pi n y^2).
-- With g = 0, q = 0, h = 1 the overlap is coeff 1 times the Fourier integral of exp(-pi y^2) f(y), which equals
-- sum_{n >= 0} 2^(-(n+1)) (n+2)^(-1/2) exp(-pi p^2 / (n+2)), a series of positive terms; a single term with
-- pi / (n+2) <= C / 2 already contradicts a bound B exp(-C p^2).

noncomputable def p306_f (y : ℝ) : ℝ :=
  (Real.exp (-Real.pi * y ^ 2) / 2) / (1 - Real.exp (-Real.pi * y ^ 2) / 2)

theorem p306_E_le_one (y : ℝ) : Real.exp (-Real.pi * y ^ 2) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have h := mul_nonneg Real.pi_pos.le (sq_nonneg y)
  linarith

theorem p306_contDiff : ContDiff ℝ ⊤ p306_f := by
  have h0 : ContDiff ℝ ⊤ (fun y : ℝ => -Real.pi * y ^ 2) :=
    contDiff_const.mul (contDiff_id.pow 2)
  have h1 : ContDiff ℝ ⊤ (fun y : ℝ => Real.exp (-Real.pi * y ^ 2) / 2) :=
    h0.exp.div_const 2
  have h2 : ContDiff ℝ ⊤ (fun y : ℝ => 1 - Real.exp (-Real.pi * y ^ 2) / 2) :=
    contDiff_const.sub h1
  have h3 : ContDiff ℝ ⊤ (fun y : ℝ => (Real.exp (-Real.pi * y ^ 2) / 2) /
      (1 - Real.exp (-Real.pi * y ^ 2) / 2)) :=
    h1.div h2 (fun y => by
      have hE := p306_E_le_one y
      have hpos : (0 : ℝ) < 1 - Real.exp (-Real.pi * y ^ 2) / 2 := by linarith
      exact hpos.ne')
  exact h3

theorem p306_decay : decay p306_f := by
  unfold decay
  refine ⟨Real.exp 1, 1, Real.exp_pos 1, one_pos, fun x => ?_⟩
  have hE0 : 0 < Real.exp (-Real.pi * x ^ 2) := Real.exp_pos _
  have hE1 := p306_E_le_one x
  have hpos : 0 < 1 - Real.exp (-Real.pi * x ^ 2) / 2 := by linarith
  have hf0 : 0 ≤ p306_f x := by
    unfold p306_f
    exact div_nonneg (by linarith) hpos.le
  have hf1 : p306_f x ≤ Real.exp (-Real.pi * x ^ 2) := by
    unfold p306_f
    rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg hE0.le (sub_nonneg.2 hE1)]
  have hx : -Real.pi * x ^ 2 ≤ 1 + -1 * |x| := by
    have h1 := mul_nonneg (by linarith [Real.pi_gt_three] : (0 : ℝ) ≤ Real.pi - 1) (sq_nonneg x)
    have h2 := sq_nonneg (|x| - 1)
    have h3 := sq_abs x
    have h4 := abs_nonneg x
    nlinarith
  rw [abs_of_nonneg hf0, ← Real.exp_add]
  exact hf1.trans (Real.exp_le_exp.2 hx)

-- the geometric series, pointwise
theorem p306_hasSum_real (y : ℝ) :
    HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * Real.exp (-Real.pi * ((n : ℝ) + 2) * y ^ 2))
      (Real.exp (-Real.pi * y ^ 2) * p306_f y) := by
  have hE0 : 0 < Real.exp (-Real.pi * y ^ 2) := Real.exp_pos _
  have hE1 := p306_E_le_one y
  have hg := (hasSum_geometric_of_lt_one (r := Real.exp (-Real.pi * y ^ 2) / 2)
    (by linarith) (by linarith)).mul_left
      (Real.exp (-Real.pi * y ^ 2) * (Real.exp (-Real.pi * y ^ 2) / 2))
  have hval : Real.exp (-Real.pi * y ^ 2) * (Real.exp (-Real.pi * y ^ 2) / 2) *
      (1 - Real.exp (-Real.pi * y ^ 2) / 2)⁻¹ = Real.exp (-Real.pi * y ^ 2) * p306_f y := by
    unfold p306_f
    ring
  rw [hval] at hg
  have hterm : ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * Real.exp (-Real.pi * ((n : ℝ) + 2) * y ^ 2) =
      Real.exp (-Real.pi * y ^ 2) * (Real.exp (-Real.pi * y ^ 2) / 2) *
        (Real.exp (-Real.pi * y ^ 2) / 2) ^ n := by
    intro n
    have h1 : -Real.pi * ((n : ℝ) + 2) * y ^ 2 = ((n + 2 : ℕ) : ℝ) * (-Real.pi * y ^ 2) := by
      push_cast
      ring
    rw [h1, Real.exp_nat_mul]
    first
      | ring1
      | (rw [one_div_pow, div_pow]; field_simp; ring1)
      | (rw [one_div_pow, div_pow]; field_simp)
  have hfun : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) *
      Real.exp (-Real.pi * ((n : ℝ) + 2) * y ^ 2)) =
      fun n : ℕ => Real.exp (-Real.pi * y ^ 2) * (Real.exp (-Real.pi * y ^ 2) / 2) *
        (Real.exp (-Real.pi * y ^ 2) / 2) ^ n := funext hterm
  rw [hfun]
  exact hg

noncomputable def p306_term (p : ℝ) (n : ℕ) (y : ℝ) : ℂ :=
  (((1 / 2 : ℝ) ^ (n + 1) * Real.exp (-Real.pi * ((n : ℝ) + 2) * y ^ 2) : ℝ) : ℂ) *
    Complex.exp (((-(2 * Real.pi * p * y) : ℝ) : ℂ) * Complex.I)

noncomputable def p306_G (p : ℝ) (y : ℝ) : ℂ :=
  ((Real.exp (-Real.pi * y ^ 2) * p306_f y : ℝ) : ℂ) *
    Complex.exp (((-(2 * Real.pi * p * y) : ℝ) : ℂ) * Complex.I)

theorem p306_hasSum_term (p y : ℝ) : HasSum (fun n : ℕ => p306_term p n y) (p306_G p y) := by
  have h := (Complex.hasSum_ofReal.2 (p306_hasSum_real y)).mul_right
    (Complex.exp (((-(2 * Real.pi * p * y) : ℝ) : ℂ) * Complex.I))
  exact h

theorem p306_norm_term (p : ℝ) (n : ℕ) (y : ℝ) :
    ‖p306_term p n y‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * Real.exp (-Real.pi * y ^ 2) := by
  have ha : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) * Real.exp (-Real.pi * ((n : ℝ) + 2) * y ^ 2) :=
    mul_nonneg (pow_nonneg (by norm_num) _) (Real.exp_pos _).le
  unfold p306_term
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg ha]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg (by norm_num) _)
  have h := mul_nonneg (mul_nonneg Real.pi_pos.le
    (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)) (sq_nonneg y)
  nlinarith

-- the Gaussian Fourier integral with real parameters
theorem p306_gauss (B c : ℝ) (hB : 0 < B) :
    ∫ y : ℝ, Complex.exp (-(B : ℂ) * (y : ℂ) ^ 2 + ((c : ℂ) * Complex.I) * (y : ℂ) + 0) =
      (((Real.pi / B) ^ (1 / 2 : ℝ) * Real.exp (-(c ^ 2 / (4 * B))) : ℝ) : ℂ) := by
  have hb : (-(B : ℂ)).re < 0 := by
    rw [Complex.neg_re, Complex.ofReal_re]
    linarith
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    first | norm_num | simp | (push_cast; rfl)
  have h3 : (0 : ℂ) - ((c : ℂ) * Complex.I) ^ 2 / (4 * -(B : ℂ)) =
      ((-(c ^ 2 / (4 * B)) : ℝ) : ℂ) := by
    push_cast
    linear_combination ((c : ℂ) ^ 2 / (4 * (B : ℂ))) * Complex.I_sq
  rw [integral_cexp_quadratic hb ((c : ℂ) * Complex.I) 0, neg_neg, ← Complex.ofReal_div, h12,
    ← Complex.ofReal_cpow (div_pos Real.pi_pos hB).le, h3, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul]

theorem p306_integral_term (p : ℝ) (n : ℕ) :
    ∫ y : ℝ, p306_term p n y =
      (((1 / 2 : ℝ) ^ (n + 1) * ((Real.pi / (Real.pi * ((n : ℝ) + 2))) ^ (1 / 2 : ℝ) *
        Real.exp (-((-(2 * Real.pi * p)) ^ 2 / (4 * (Real.pi * ((n : ℝ) + 2)))))) : ℝ) : ℂ) := by
  have hβ : 0 < Real.pi * ((n : ℝ) + 2) := mul_pos Real.pi_pos (by positivity)
  have hpt : ∀ y : ℝ, p306_term p n y = (((1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) *
      Complex.exp (-((Real.pi * ((n : ℝ) + 2) : ℝ) : ℂ) * (y : ℂ) ^ 2 +
        (((-(2 * Real.pi * p) : ℝ) : ℂ) * Complex.I) * (y : ℂ) + 0) := by
    intro y
    have hX : ((-Real.pi * ((n : ℝ) + 2) * y ^ 2 : ℝ) : ℂ) +
        ((-(2 * Real.pi * p * y) : ℝ) : ℂ) * Complex.I =
        -((Real.pi * ((n : ℝ) + 2) : ℝ) : ℂ) * (y : ℂ) ^ 2 +
          (((-(2 * Real.pi * p) : ℝ) : ℂ) * Complex.I) * (y : ℂ) + 0 := by
      push_cast
      ring
    unfold p306_term
    rw [Complex.ofReal_mul ((1 / 2 : ℝ) ^ (n + 1))
      (Real.exp (-Real.pi * ((n : ℝ) + 2) * y ^ 2)), Complex.ofReal_exp, mul_assoc,
      ← Complex.exp_add, hX]
  have h1 : ∫ y : ℝ, p306_term p n y = ∫ y : ℝ, (((1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) *
      Complex.exp (-((Real.pi * ((n : ℝ) + 2) : ℝ) : ℂ) * (y : ℂ) ^ 2 +
        (((-(2 * Real.pi * p) : ℝ) : ℂ) * Complex.I) * (y : ℂ) + 0) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [h1, MeasureTheory.integral_const_mul, p306_gauss _ _ hβ, ← Complex.ofReal_mul]

-- dominated convergence: the integral of the sum is the sum of the integrals
theorem p306_hasSum_integral (p : ℝ) :
    HasSum (fun n : ℕ => ∫ y : ℝ, p306_term p n y) (∫ y : ℝ, p306_G p y) := by
  refine MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun (n : ℕ) (y : ℝ) => (1 / 2 : ℝ) ^ (n + 1) * Real.exp (-Real.pi * y ^ 2)) ?_ ?_ ?_ ?_ ?_
  · intro n
    refine Continuous.aestronglyMeasurable ?_
    show Continuous (fun y : ℝ =>
      (((1 / 2 : ℝ) ^ (n + 1) * Real.exp (-Real.pi * ((n : ℝ) + 2) * y ^ 2) : ℝ) : ℂ) *
        Complex.exp (((-(2 * Real.pi * p * y) : ℝ) : ℂ) * Complex.I))
    first | fun_prop | continuity
  · intro n
    exact Filter.Eventually.of_forall (fun y => p306_norm_term p n y)
  · refine Filter.Eventually.of_forall (fun y => ?_)
    exact ((_root_.summable_nat_add_iff 1).2 summable_geometric_two).mul_right _
  · have hb : ∀ a : ℝ, (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * Real.exp (-Real.pi * a ^ 2)) =
        (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) * Real.exp (-Real.pi * a ^ 2) :=
      fun a => tsum_mul_right
    simp only [hb]
    exact (integrable_exp_neg_mul_sq Real.pi_pos).const_mul _
  · exact Filter.Eventually.of_forall (fun y => p306_hasSum_term p y)

-- every term is a nonnegative real, so one term bounds the norm of the integral from below
theorem p306_lower (p : ℝ) (N : ℕ) :
    (1 / 2 : ℝ) ^ (N + 1) * ((Real.pi / (Real.pi * ((N : ℝ) + 2))) ^ (1 / 2 : ℝ) *
        Real.exp (-((-(2 * Real.pi * p)) ^ 2 / (4 * (Real.pi * ((N : ℝ) + 2))))))
      ≤ ‖∫ y : ℝ, p306_G p y‖ := by
  have h := p306_hasSum_integral p
  simp only [p306_integral_term] at h
  have hre := Complex.hasSum_re h
  simp only [Complex.ofReal_re] at hre
  refine (le_hasSum hre N (fun j _ => ?_)).trans (Complex.re_le_norm _)
  exact mul_nonneg (pow_nonneg (by norm_num) _)
    (mul_nonneg (Real.rpow_nonneg (div_nonneg Real.pi_pos.le
      (mul_nonneg Real.pi_pos.le (by positivity))) _) (Real.exp_pos _).le)

theorem p306_coeff_pos : 0 < coeff 1 := by
  unfold coeff
  exact Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))

theorem p306_packet (p y : ℝ) :
    star (packet 0 p 1 y) = ((coeff 1 * Real.exp (-Real.pi * y ^ 2) : ℝ) : ℂ) *
      Complex.exp (((-(2 * Real.pi * p * y) : ℝ) : ℂ) * Complex.I) := by
  have h1 : packet 0 p 1 y = ((coeff 1 * Real.exp (-Real.pi * y ^ 2) : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * p * y : ℝ) : ℂ) * Complex.I) := by
    have hA : (2 * Complex.I * (Real.pi : ℂ) * (p : ℂ) * (y : ℂ)) =
        ((2 * Real.pi * p * y : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    unfold packet
    simp only [sub_zero, div_one, Complex.ofReal_one]
    rw [Complex.ofReal_mul (coeff 1) (Real.exp (-Real.pi * y ^ 2)), Complex.ofReal_exp, hA]
    ring
  have hs : star (packet 0 p 1 y) = (starRingEnd ℂ) (packet 0 p 1 y) := rfl
  have hB : ((2 * Real.pi * p * y : ℝ) : ℂ) * -Complex.I =
      ((-(2 * Real.pi * p * y) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hs, h1, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, hB]

theorem p306_state (y : ℝ) : state p306_f 0 1 y = ((p306_f y : ℝ) : ℂ) := by
  unfold state
  simp only [Polynomial.eval_zero, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero,
    mul_one]

theorem p306_overlap (p : ℝ) :
    ‖overlap p306_f 0 0 p 1‖ = coeff 1 * ‖∫ y : ℝ, p306_G p y‖ := by
  have hpt : ∀ y : ℝ, star (packet 0 p 1 y) * state p306_f 0 1 y =
      ((coeff 1 : ℝ) : ℂ) * p306_G p y := by
    intro y
    rw [p306_packet, p306_state]
    unfold p306_G
    push_cast
    ring
  have h1 : overlap p306_f 0 0 p 1 = ∫ y : ℝ, ((coeff 1 : ℝ) : ℂ) * p306_G p y := by
    unfold overlap
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [h1, MeasureTheory.integral_const_mul, norm_mul, Complex.norm_of_nonneg p306_coeff_pos.le]

theorem p306_dsq (p : ℝ) : dsq 0 0 p = p ^ 2 := by
  unfold dsq
  have hval : ∀ x : ℝ, (0 - x) ^ 2 +
      (p - (Polynomial.derivative (0 : Polynomial ℝ)).eval x) ^ 2 = x ^ 2 + p ^ 2 := by
    intro x
    rw [Polynomial.derivative_zero, Polynomial.eval_zero]
    ring
  simp only [hval]
  apply le_antisymm
  · refine csInf_le ⟨0, ?_⟩ ⟨0, ?_⟩
    · rintro _ ⟨x, rfl⟩
      show (0 : ℝ) ≤ x ^ 2 + p ^ 2
      positivity
    · show (0 : ℝ) ^ 2 + p ^ 2 = p ^ 2
      ring
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    show p ^ 2 ≤ x ^ 2 + p ^ 2
    nlinarith [sq_nonneg x]

theorem p306_alg (c K R ea eb J : ℝ) (hc : 0 ≤ c) (hKR : 0 ≤ K * R) (hab : ea ≤ eb)
    (hJ : K * (R * eb) ≤ J) : c * (K * R) * ea ≤ c * J := by
  have h5 : K * R * ea ≤ K * R * eb := mul_le_mul_of_nonneg_left hab hKR
  have h6 : K * R * eb ≤ J := by
    rw [mul_assoc]
    exact hJ
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h5.trans h6) hc

theorem p306_lower2 (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ p : ℝ,
      K * Real.exp (-(C * p ^ 2 / 2)) ≤ coeff 1 * ‖∫ y : ℝ, p306_G p y‖ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * Real.pi / C)
  have hN2 : 2 * Real.pi ≤ C * ((N : ℝ) + 2) := by
    rw [div_le_iff₀ hC] at hN
    nlinarith
  have hN0 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hβ : 0 < Real.pi * ((N : ℝ) + 2) := mul_pos Real.pi_pos hN0
  have hR : 0 < (Real.pi / (Real.pi * ((N : ℝ) + 2))) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos Real.pi_pos hβ) _
  have hP : (0 : ℝ) < (1 / 2 : ℝ) ^ (N + 1) := pow_pos (by norm_num) _
  refine ⟨coeff 1 * ((1 / 2 : ℝ) ^ (N + 1) *
    (Real.pi / (Real.pi * ((N : ℝ) + 2))) ^ (1 / 2 : ℝ)),
    mul_pos p306_coeff_pos (mul_pos hP hR), fun p => ?_⟩
  have h1 := p306_lower p N
  have h2 : -(C * p ^ 2 / 2) ≤
      -((-(2 * Real.pi * p)) ^ 2 / (4 * (Real.pi * ((N : ℝ) + 2)))) := by
    rw [neg_le_neg_iff, div_le_iff₀ (mul_pos (by norm_num) hβ)]
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg p)) (sub_nonneg.2 hN2)]
  exact p306_alg _ _ _ _ _ _ p306_coeff_pos.le (mul_pos hP hR).le (Real.exp_le_exp.2 h2) h1

theorem p306_final (B C : ℝ) (hC : 0 < C)
    (h : ∀ p : ℝ, coeff 1 * ‖∫ y : ℝ, p306_G p y‖ ≤ B * Real.exp (-C * p ^ 2)) : False := by
  obtain ⟨K, hK, hKle⟩ := p306_lower2 C hC
  have key : ∀ p : ℝ, K * (C * p ^ 2 / 2 + 1) ≤ B := by
    intro p
    have h1 := (hKle p).trans (h p)
    have h2 := Real.add_one_le_exp (C * p ^ 2 / 2)
    have h3 : Real.exp (-C * p ^ 2) =
        Real.exp (-(C * p ^ 2 / 2)) * Real.exp (-(C * p ^ 2 / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 : Real.exp (-(C * p ^ 2 / 2)) * Real.exp (C * p ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show -(C * p ^ 2 / 2) + C * p ^ 2 / 2 = 0 by ring, Real.exp_zero]
    have hu : 0 < Real.exp (-(C * p ^ 2 / 2)) := Real.exp_pos _
    rw [h3, ← mul_assoc] at h1
    have h5 : K ≤ B * Real.exp (-(C * p ^ 2 / 2)) := le_of_mul_le_mul_right h1 hu
    calc K * (C * p ^ 2 / 2 + 1) ≤ K * Real.exp (C * p ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h2 hK.le
      _ ≤ B * Real.exp (-(C * p ^ 2 / 2)) * Real.exp (C * p ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ = B := by rw [mul_assoc, h4, mul_one]
  have hCK : 0 < K * C := mul_pos hK hC
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ, 1 ≤ t ∧ 2 * B / (K * C) ≤ t :=
    ⟨max 1 (2 * B / (K * C)), le_max_left _ _, le_max_right _ _⟩
  have h0 := key t
  rw [div_le_iff₀ hCK] at ht2
  nlinarith [mul_nonneg (mul_nonneg hCK.le (by linarith : (0 : ℝ) ≤ t)) (sub_nonneg.2 ht1)]

end Mo462200Corrected

open OMA.S_mo_462200 Mo462200Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462200.main) := by
  intro H
  obtain ⟨F, C₁, C₂, -, -, hC₂, hb⟩ := H p306_f 0 p306_contDiff p306_decay
  refine p306_final (F 0) C₂ hC₂ (fun p => ?_)
  have h := hb 0 p 1 one_pos le_rfl
  simp only [p306_overlap, p306_dsq, Real.one_rpow, div_one] at h
  exact h
