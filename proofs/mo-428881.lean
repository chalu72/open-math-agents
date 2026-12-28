import OMAStatements.S_mo_428881

import Mathlib

/-!
# MO 428881: Fourier transform of a product of Hermite functions

Λ(P) = ∫ e^(−x²) P(x) e^(−ikx) dx is linear on polynomials, Λ(1) = √π e^(−k²/4), and one integration by parts gives
Λ(2X·P − c·P) = Λ(P′) with c = −ik. From this alone: Λ(X^j) = Λ(1) (i/2)^j H_j(−k/2) (two-step recurrence), which gives the
coefficient-sum form; and Λ(H_n H_m) = Λ(1)·S(n,m) with S(n,m) = Σ_i C(n,i) C(m,i) i! 2^i c^(n+m−2i) (induction, using
H′_(n+1) = 2(n+1) H_n), which for m ≤ n equals 2^m m! c^(n−m) L_m^(n−m)(−c²/2). The normalisation gives the stated constants.
-/

namespace Mo428881Corrected
open OMA.S_mo_428881 MeasureTheory Complex

-- MODULE 1: algebra (Hermite derivative rule, abstract functional, binomial sum, Laguerre form, moments)
theorem p503_H0 : H 0 = 1 := by rw [H]

theorem p503_Hs (n : ℕ) :
    H (n + 1) = Polynomial.C 2 * Polynomial.X * H n - Polynomial.derivative (H n) := by
  rw [map_ofNat, H]

theorem p503_Hder (n : ℕ) :
    Polynomial.derivative (H (n + 1)) = Polynomial.C (2 * ((n : ℂ) + 1)) * H n := by
  induction n with
  | zero =>
    rw [p503_Hs 0, p503_H0, Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_zero,
      mul_one, Polynomial.derivative_C_mul, Polynomial.derivative_X, Nat.cast_zero, zero_add, mul_one, sub_zero]
    simp only [mul_one]
  | succ n ih =>
    have hC : Polynomial.C (2 * (((n + 1 : ℕ) : ℂ) + 1))
        = Polynomial.C 2 + Polynomial.C (2 * ((n : ℂ) + 1)) := by
      rw [← Polynomial.C_add]; congr 1; push_cast; ring
    rw [hC]
    conv_lhs => rw [p503_Hs (n + 1)]
    rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X, ih, Polynomial.derivative_C_mul, p503_Hs n]
    ring

theorem p503_step (L : Polynomial ℂ →ₗ[ℂ] ℂ) (c : ℂ)
    (hL : ∀ P : Polynomial ℂ,
      L (Polynomial.C 2 * Polynomial.X * P - Polynomial.C c * P) = L (Polynomial.derivative P))
    (n : ℕ) (Q : Polynomial ℂ) :
    L (H (n + 1) * Q) = c * L (H n * Q) + L (H n * Polynomial.derivative Q) := by
  have h1 := hL (H n * Q)
  have e1 : H (n + 1) * Q = (Polynomial.C 2 * Polynomial.X * (H n * Q) - Polynomial.C c * (H n * Q))
      + c • (H n * Q) - Polynomial.derivative (H n) * Q := by
    rw [p503_Hs n, Polynomial.smul_eq_C_mul]; ring
  have e2 : Polynomial.derivative (H n * Q)
      = Polynomial.derivative (H n) * Q + H n * Polynomial.derivative Q := Polynomial.derivative_mul
  rw [e2, map_add] at h1
  rw [e1, map_sub, map_add, h1, map_smul, smul_eq_mul]
  ring

theorem p503_LH (L : Polynomial ℂ →ₗ[ℂ] ℂ) (c : ℂ)
    (hL : ∀ P : Polynomial ℂ,
      L (Polynomial.C 2 * Polynomial.X * P - Polynomial.C c * P) = L (Polynomial.derivative P))
    (m : ℕ) : L (H m) = c ^ m * L 1 := by
  induction m with
  | zero => rw [p503_H0, pow_zero, one_mul]
  | succ m ih =>
    have h := p503_step L c hL m 1
    simp only [mul_one, Polynomial.derivative_one, mul_zero, map_zero, add_zero] at h
    rw [h, ih]; ring

noncomputable def p503_S (c : ℂ) (n m : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (m + 1),
    (n.choose i : ℂ) * (m.choose i : ℂ) * (i.factorial : ℂ) * 2 ^ i * c ^ (n - i) * c ^ (m - i)

theorem p503_S_zero (c : ℂ) (m : ℕ) : p503_S c 0 m = c ^ m := by
  unfold p503_S
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one, pow_zero, one_mul, mul_one, Nat.sub_zero]
  · intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
    simp only [Nat.cast_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h

theorem p503_S_succ_zero (c : ℂ) (n : ℕ) : p503_S c (n + 1) 0 = c * p503_S c n 0 := by
  unfold p503_S
  simp only [zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one, pow_zero,
    one_mul, mul_one, Nat.sub_zero]
  ring

theorem p503_S_rec (c : ℂ) (n m : ℕ) :
    p503_S c (n + 1) (m + 1) = c * p503_S c n (m + 1) + 2 * ((m : ℂ) + 1) * p503_S c n m := by
  unfold p503_S
  rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ (m + 1), mul_add, Finset.mul_sum,
    Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    simp only [Nat.add_sub_add_right]
    have hP : ((n + 1).choose (j + 1) : ℂ) = (n.choose j : ℂ) + (n.choose (j + 1) : ℂ) := by
      exact_mod_cast Nat.choose_succ_succ' n j
    have hQ : ((m : ℂ) + 1) * (m.choose j : ℂ) = ((m + 1).choose (j + 1) : ℂ) * ((j : ℂ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m j
    have hF : ((j + 1).factorial : ℂ) = ((j : ℂ) + 1) * (j.factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ j
    have hc : (n.choose (j + 1) : ℂ) * c ^ (n - j) = c * ((n.choose (j + 1) : ℂ) * c ^ (n - (j + 1))) := by
      by_cases hj : j + 1 ≤ n
      · have e : n - j = n - (j + 1) + 1 := by omega
        rw [e, pow_succ]; ring
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp only [Nat.cast_zero, zero_mul, mul_zero]
    rw [hP, hF]
    linear_combination (((m + 1).choose (j + 1) : ℂ) * (((j : ℂ) + 1) * (j.factorial : ℂ)) * 2 ^ (j + 1)
        * c ^ (m - j)) * hc
      - ((n.choose j : ℂ) * c ^ (n - j) * (j.factorial : ℂ) * 2 ^ (j + 1) * c ^ (m - j)) * hQ
  · simp only [Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one, pow_zero, one_mul, mul_one, Nat.sub_zero]
    ring

theorem p503_A (L : Polynomial ℂ →ₗ[ℂ] ℂ) (c : ℂ)
    (hL : ∀ P : Polynomial ℂ,
      L (Polynomial.C 2 * Polynomial.X * P - Polynomial.C c * P) = L (Polynomial.derivative P))
    (n m : ℕ) : L (H n * H m) = L 1 * p503_S c n m := by
  induction n generalizing m with
  | zero => rw [p503_H0, one_mul, p503_LH L c hL, p503_S_zero]; ring
  | succ n ih =>
    rw [p503_step L c hL]
    cases m with
    | zero =>
      have hd : Polynomial.derivative (H 0) = 0 := by rw [p503_H0, Polynomial.derivative_one]
      rw [hd, mul_zero, map_zero, add_zero, ih, p503_S_succ_zero]; ring
    | succ m =>
      rw [p503_Hder, mul_left_comm (H n), ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, ih, ih,
        p503_S_rec]
      ring

theorem p503_Slag (c : ℂ) (n m : ℕ) (h : m ≤ n) :
    p503_S c n m = 2 ^ m * (m.factorial : ℂ) * c ^ (n - m) * lag m (n - m) (-(c ^ 2) / 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold p503_S lag
  rw [Nat.add_sub_cancel_left, Finset.mul_sum, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ m := by rw [Finset.mem_range] at hi; omega
  obtain ⟨e, rfl⟩ : ∃ e, m = i + e := ⟨m - i, by omega⟩
  have h1 : i + e + 1 - 1 - i = e := by omega
  have h2 : i + e - i = e := by omega
  have h3 : i + e + d - e = i + d := by omega
  have h4 : i + e - e = i := by omega
  rw [h1, h2, h3, h4]
  have hk : ((i + e).choose e : ℂ) * (i.factorial : ℂ) * (e.factorial : ℂ) = ((i + e).factorial : ℂ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i e
  have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have h20 : ((2 : ℂ)) ^ i ≠ 0 := pow_ne_zero i two_ne_zero
  have hx : (-1 : ℂ) ^ i * (-(c ^ 2) / 2) ^ i = c ^ (2 * i) / 2 ^ i := by
    rw [← mul_pow, show (-1 : ℂ) * (-(c ^ 2) / 2) = c ^ 2 / 2 by ring, div_pow, ← pow_mul]
  have e1 : (-1 : ℂ) ^ i * ((i + e + d).choose e : ℂ) * (-(c ^ 2) / 2) ^ i / (i.factorial : ℂ)
      = ((i + e + d).choose e : ℂ) * (c ^ (2 * i) / 2 ^ i) / (i.factorial : ℂ) := by
    rw [← hx]; ring
  have hu : (2 : ℂ) ^ i * ((2 : ℂ) ^ i)⁻¹ = 1 := mul_inv_cancel₀ h20
  have hv : (i.factorial : ℂ) * ((i.factorial : ℂ))⁻¹ = 1 := mul_inv_cancel₀ hi0
  rw [e1, ← hk]
  linear_combination
    (-(((i + e + d).choose e : ℂ) * ((i + e).choose e : ℂ) * (e.factorial : ℂ) * 2 ^ e * c ^ (d + 2 * i))) * hu
    - (((i + e + d).choose e : ℂ) * ((i + e).choose e : ℂ) * (e.factorial : ℂ) * 2 ^ e * c ^ (d + 2 * i)
      * ((2 : ℂ) ^ i * ((2 : ℂ) ^ i)⁻¹)) * hv

theorem p503_Xrec (L : Polynomial ℂ →ₗ[ℂ] ℂ) (c : ℂ)
    (hL : ∀ P : Polynomial ℂ,
      L (Polynomial.C 2 * Polynomial.X * P - Polynomial.C c * P) = L (Polynomial.derivative P))
    (j : ℕ) : 2 * L (Polynomial.X ^ (j + 1)) = c * L (Polynomial.X ^ j) + (j : ℂ) * L (Polynomial.X ^ (j - 1)) := by
  have h := hL (Polynomial.X ^ j)
  have e : Polynomial.C 2 * Polynomial.X * Polynomial.X ^ j - Polynomial.C c * Polynomial.X ^ j
      = (2 : ℂ) • (Polynomial.X ^ (j + 1) : Polynomial ℂ) - c • (Polynomial.X ^ j : Polynomial ℂ) := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, pow_succ]; ring
  rw [e, map_sub, map_smul, map_smul, Polynomial.derivative_X_pow, ← Polynomial.smul_eq_C_mul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  linear_combination h

theorem p503_Hev (j : ℕ) (z : ℂ) :
    (H (j + 2)).eval z = 2 * z * (H (j + 1)).eval z - 2 * ((j : ℂ) + 1) * (H j).eval z := by
  rw [p503_Hs (j + 1), p503_Hder]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

theorem p503_mom2 (L : Polynomial ℂ →ₗ[ℂ] ℂ) (c : ℂ)
    (hL : ∀ P : Polynomial ℂ,
      L (Polynomial.C 2 * Polynomial.X * P - Polynomial.C c * P) = L (Polynomial.derivative P))
    (z : ℂ) (hc : c = 2 * Complex.I * z) (j : ℕ) :
    L (Polynomial.X ^ j) = L 1 * ((Complex.I / 2) ^ j * (H j).eval z) ∧
    L (Polynomial.X ^ (j + 1)) = L 1 * ((Complex.I / 2) ^ (j + 1) * (H (j + 1)).eval z) := by
  induction j with
  | zero =>
    have h := p503_Xrec L c hL 0
    rw [pow_zero, Nat.cast_zero, zero_mul, add_zero] at h
    have e1 : (H 1).eval z = 2 * z := by
      rw [p503_Hs 0, p503_H0]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.derivative_one, mul_one, sub_zero]
    refine ⟨?_, ?_⟩
    · rw [pow_zero, pow_zero, p503_H0, Polynomial.eval_one]; ring
    · rw [e1]
      linear_combination (1 / 2 : ℂ) * h + (L 1 / 2) * hc
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨ih2, ?_⟩
    have h := p503_Xrec L c hL (j + 1)
    rw [Nat.add_sub_cancel] at h
    push_cast at h
    rw [p503_Hev]
    subst hc
    linear_combination (1 / 2 : ℂ) * h + (2 * Complex.I * z / 2) * ih2 + (((j : ℂ) + 1) / 2) * ih1
      + (L 1 * (Complex.I / 2) ^ j * ((j : ℂ) + 1) * Polynomial.eval z (H j) / 2) * Complex.I_sq

theorem p503_sum (L : Polynomial ℂ →ₗ[ℂ] ℂ) (P : Polynomial ℂ) :
    L P = P.sum (fun j a => a * L (Polynomial.X ^ j)) := by
  have h := congrArg L (Polynomial.sum_monomial_eq P)
  rw [Polynomial.sum_def, map_sum] at h
  rw [← h, Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

-- MODULE 2: analysis (integrability, the linear functional, Gaussian base integral, integration by parts)
noncomputable def p503_f (k : ℝ) (P : Polynomial ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-((x : ℂ) ^ 2)) * Polynomial.eval (x : ℂ) P * Complex.exp (-(Complex.I * (k : ℂ)) * (x : ℂ))

theorem p503_f_add (k : ℝ) (P Q : Polynomial ℂ) :
    p503_f k (P + Q) = fun x => p503_f k P x + p503_f k Q x := by
  funext x; unfold p503_f; rw [Polynomial.eval_add]; ring

theorem p503_f_smul (k : ℝ) (a : ℂ) (P : Polynomial ℂ) :
    p503_f k (a • P) = fun x => a * p503_f k P x := by
  funext x; unfold p503_f; rw [Polynomial.eval_smul, smul_eq_mul]; ring

theorem p503_int (k : ℝ) (P : Polynomial ℂ) : MeasureTheory.Integrable (p503_f k P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [p503_f_add]
    exact MeasureTheory.Integrable.add hP hQ
  | monomial n a =>
    have hr : MeasureTheory.Integrable (fun x : ℝ => x ^ (n : ℝ) * Real.exp (-1 * x ^ 2)) :=
      integrable_rpow_mul_exp_neg_mul_sq one_pos
        (by have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
    have hr2 : MeasureTheory.Integrable
        (fun x : ℝ => a * ((x ^ (n : ℝ) * Real.exp (-1 * x ^ 2) : ℝ) : ℂ)) := hr.ofReal.const_mul a
    have hf : p503_f k (Polynomial.monomial n a) = fun x : ℝ =>
        Complex.exp (-((x : ℂ) ^ 2)) * (a * (x : ℂ) ^ n) * Complex.exp (-(Complex.I * (k : ℂ)) * (x : ℂ)) := by
      funext x; unfold p503_f; rw [Polynomial.eval_monomial]
    rw [hf]
    refine hr2.mono (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun x => ?_)
    have h1 : Complex.exp (-((x : ℂ) ^ 2)) = ((Real.exp (-1 * x ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_pow]
      congr 1; ring
    have h2 : -(Complex.I * (k : ℂ)) * (x : ℂ) = ((-(k * x) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_neg, Complex.ofReal_mul]; ring
    rw [h1, h2]
    simp only [norm_mul, norm_pow, Complex.ofReal_mul, Complex.ofReal_pow, Complex.norm_exp_ofReal_mul_I,
      mul_one, Real.rpow_natCast]
    exact le_of_eq (by ring)

noncomputable def p503_Lam (k : ℝ) : Polynomial ℂ →ₗ[ℂ] ℂ where
  toFun P := ∫ x : ℝ, p503_f k P x
  map_add' P Q := by
    rw [p503_f_add]
    exact MeasureTheory.integral_add (p503_int k P) (p503_int k Q)
  map_smul' a P := by
    show (∫ x : ℝ, p503_f k (a • P) x) = a * ∫ x : ℝ, p503_f k P x
    rw [p503_f_smul, MeasureTheory.integral_const_mul]

theorem p503_Lam_apply (k : ℝ) (P : Polynomial ℂ) : p503_Lam k P = ∫ x : ℝ, p503_f k P x := rfl

theorem p503_Lam_one (k : ℝ) :
    p503_Lam k 1 = (Real.sqrt Real.pi : ℂ) * Complex.exp (-((k : ℂ) ^ 2) / 4) := by
  have h := integral_cexp_quadratic (b := -1) (by norm_num : (-1 : ℂ).re < 0) (-(Complex.I * (k : ℂ))) 0
  have e : ∀ x : ℝ, p503_f k 1 x
      = Complex.exp (-1 * (x : ℂ) ^ 2 + -(Complex.I * (k : ℂ)) * (x : ℂ) + 0) := by
    intro x; unfold p503_f; rw [Polynomial.eval_one, mul_one, ← Complex.exp_add]; congr 1; ring
  have hs : ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; norm_num
  rw [p503_Lam_apply]
  refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall e)).trans ?_
  rw [h, hs, neg_neg, div_one]
  congr 2
  rw [neg_sq, mul_pow, Complex.I_sq]; ring

theorem p503_Lam_ibp (k : ℝ) (P : Polynomial ℂ) :
    p503_Lam k (Polynomial.C 2 * Polynomial.X * P - Polynomial.C (-(Complex.I * (k : ℂ))) * P)
      = p503_Lam k (Polynomial.derivative P) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (p503_f k P)
      (p503_f k (Polynomial.derivative P
        - (Polynomial.C 2 * Polynomial.X * P - Polynomial.C (-(Complex.I * (k : ℂ))) * P)) x) x := by
    intro x
    have h1 : HasDerivAt (fun z : ℂ => Complex.exp (-(z ^ 2)))
        (Complex.exp (-((x : ℂ) ^ 2)) * (-(2 * (x : ℂ)))) (x : ℂ) :=
      ((hasDerivAt_pow 2 (x : ℂ)).neg.cexp).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun z : ℂ => Polynomial.eval z P)
        (Polynomial.eval (x : ℂ) (Polynomial.derivative P)) (x : ℂ) := Polynomial.hasDerivAt P (x : ℂ)
    have h3 : HasDerivAt (fun z : ℂ => Complex.exp (-(Complex.I * (k : ℂ)) * z))
        (Complex.exp (-(Complex.I * (k : ℂ)) * (x : ℂ)) * (-(Complex.I * (k : ℂ)) * 1)) (x : ℂ) :=
      ((hasDerivAt_id' (x : ℂ)).const_mul (-(Complex.I * (k : ℂ)))).cexp
    have hG := ((h1.mul h2).mul h3).comp_ofReal
    refine HasDerivAt.congr_deriv (f := p503_f k P) hG ?_
    unfold p503_f
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.mul_apply]
    ring
  have h0 := MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv (p503_int k _) (p503_int k P)
  have h4 : p503_Lam k (Polynomial.derivative P
      - (Polynomial.C 2 * Polynomial.X * P - Polynomial.C (-(Complex.I * (k : ℂ))) * P)) = 0 := h0
  rw [map_sub] at h4
  exact (sub_eq_zero.mp h4).symm

-- MODULE 3: normalisation and the two conjuncts
theorem p503_psi (n m : ℕ) (k : ℝ) (x : ℝ) :
    psi n x * psi m x * Complex.exp (-(Complex.I * (k : ℂ)) * x)
      = 1 / (D n * D m) * p503_f k (H n * H m) x := by
  unfold psi p503_f
  have he : ((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) * ((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ)
      = Complex.exp (-((x : ℂ) ^ 2)) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [Polynomial.eval_mul, ← he]
  ring

theorem p503_integral (n m : ℕ) (k : ℝ) :
    (∫ x : ℝ, psi n x * psi m x * Complex.exp (-(Complex.I * (k : ℂ)) * x))
      = 1 / (D n * D m) * p503_Lam k (H n * H m) := by
  rw [p503_Lam_apply, ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (p503_psi n m k))

theorem p503_c1 (n m : ℕ) (k : ℝ) :
    (∫ x : ℝ, psi n x * psi m x * Complex.exp (-(Complex.I * (k : ℂ)) * x)) =
      (Real.sqrt Real.pi : ℂ) / (D n * D m) *
      ((H n * H m).sum (fun j a => a * ((Complex.I / 2) ^ j * (H j).eval (-(k : ℂ) / 2) *
        Complex.exp (-((k : ℂ) ^ 2) / 4)))) := by
  rw [p503_integral, p503_sum (p503_Lam k) (H n * H m), Polynomial.sum_def, Polynomial.sum_def,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [(p503_mom2 (p503_Lam k) _ (p503_Lam_ibp k) (-(k : ℂ) / 2) (by ring) j).1, p503_Lam_one]
  ring

theorem p503_normR (m d : ℕ) :
    Real.sqrt ((m.factorial : ℝ) / ((m + d).factorial : ℝ))
        * (Real.sqrt ((2 : ℝ) ^ (m + d) * ((m + d).factorial : ℝ)) * Real.sqrt ((2 : ℝ) ^ m * (m.factorial : ℝ)))
      = 2 ^ m * (m.factorial : ℝ) * Real.sqrt 2 ^ d := by
  have hn : (0 : ℝ) < ((m + d).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hm : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2d : (Real.sqrt 2 ^ d) ^ 2 = 2 ^ d := by rw [← pow_mul, mul_comm, pow_mul, h2]
  have hB : (0 : ℝ) ≤ (2 : ℝ) ^ (m + d) * ((m + d).factorial : ℝ) := by positivity
  have hA : (0 : ℝ) ≤ (m.factorial : ℝ) / ((m + d).factorial : ℝ) := by positivity
  have hX : (0 : ℝ) ≤ 2 ^ m * (m.factorial : ℝ) * Real.sqrt 2 ^ d := by positivity
  rw [← Real.sqrt_mul hB, ← Real.sqrt_mul hA, ← Real.sqrt_sq hX]
  congr 1
  rw [mul_pow, h2d, pow_add, div_mul_eq_mul_div, div_eq_iff hn.ne']
  ring

theorem p503_normC (m d : ℕ) :
    1 / (D (m + d) * D m) * (2 ^ m * (m.factorial : ℂ))
      = ((Real.sqrt ((m.factorial : ℝ) / ((m + d).factorial : ℝ)) : ℝ) : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) ^ d := by
  unfold D
  have hD1 : ((Real.sqrt ((2 : ℝ) ^ (m + d) * ((m + d).factorial : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hD2 : ((Real.sqrt ((2 : ℝ) ^ m * (m.factorial : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ d ≠ 0 :=
    pow_ne_zero d (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (mul_ne_zero hD1 hD2) hs2]
  exact_mod_cast (p503_normR m d).symm

theorem p503_c2 (n m : ℕ) (k : ℝ) (h : m ≤ n) :
    (∫ x : ℝ, psi n x * psi m x * Complex.exp (-(Complex.I * (k : ℂ)) * x)) =
      (Real.sqrt Real.pi : ℂ) * (Real.sqrt ((m.factorial : ℝ) / n.factorial) : ℂ) *
      (-(Complex.I * (k : ℂ)) / (Real.sqrt 2 : ℂ)) ^ (n - m) * Complex.exp (-((k : ℂ) ^ 2) / 4) *
      lag m (n - m) ((k : ℂ) ^ 2 / 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hx : -((-(Complex.I * (k : ℂ))) ^ 2) / 2 = (k : ℂ) ^ 2 / 2 := by
    rw [neg_sq, mul_pow, Complex.I_sq]; ring
  rw [p503_integral, p503_A (p503_Lam k) _ (p503_Lam_ibp k), p503_Slag _ (m + d) m h, p503_Lam_one, hx,
    Nat.add_sub_cancel_left, div_pow]
  linear_combination ((Real.sqrt Real.pi : ℂ) * Complex.exp (-((k : ℂ) ^ 2) / 4) * (-(Complex.I * (k : ℂ))) ^ d
    * lag m d ((k : ℂ) ^ 2 / 2)) * p503_normC m d

end Mo428881Corrected

open OMA.S_mo_428881 Mo428881Corrected MeasureTheory Complex in
theorem OMA.solution : type_of% @OMA.S_mo_428881.main := by
  refine ⟨?_, ?_⟩
  · intro n m k
    exact p503_c1 n m k
  · intro n m k h
    exact p503_c2 n m k h
