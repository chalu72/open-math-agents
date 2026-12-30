import OMAStatements.S_mo_80625

import Mathlib

/-!
# mo-80625: harmonic oscillator: ladder identities and the L² normalization of A^n ψ₀

`A^[n] ψ₀ = he_n · ψ₀` with `he_{n+1} = X he_n − he_n'`; then `he_{n+1}' = (n+1) he_n`. For `w = exp(−x²/2)`
and a polynomial `p`, `∫ (p' − X p) w = 0` (integral of a derivative of an integrable function), which gives
`∫ he_{n+1} q w = ∫ he_n q' w` and by induction `∫ he_n² w = n! √(2π)`. The three earlier identities are proved
again from `H(p ψ₀) = (−p'' + X p' + p/2) ψ₀`.
-/

namespace Mo80625Corrected
open OMA.S_mo_80625

noncomputable def p556_he : ℕ → Polynomial ℝ
  | 0 => 1
  | (n + 1) => Polynomial.X * p556_he n - Polynomial.derivative (p556_he n)

theorem p556_he_zero : p556_he 0 = 1 := rfl

theorem p556_he_succ (n : ℕ) :
    p556_he (n + 1) = Polynomial.X * p556_he n - Polynomial.derivative (p556_he n) := rfl

theorem p556_sq_hasDerivAt (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x :=
  (hasDerivAt_pow 2 x).congr_deriv (by norm_num)

theorem p556_psi0_hasDerivAt (x : ℝ) : HasDerivAt psi0 (-(x / 2) * psi0 x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 4) (-(2 * x) / 4) x :=
    ((p556_sq_hasDerivAt x).neg).div_const 4
  have h2 : HasDerivAt psi0 (Real.exp (-x ^ 2 / 4) * (-(2 * x) / 4)) x := h1.exp
  exact h2.congr_deriv (by unfold psi0; ring)

theorem p556_polpsi_hasDerivAt (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Polynomial.eval y p * psi0 y)
      (Polynomial.eval x (Polynomial.derivative p - Polynomial.C (1 / 2) * Polynomial.X * p) * psi0 x) x := by
  have h : HasDerivAt (fun y : ℝ => Polynomial.eval y p * psi0 y)
      (Polynomial.eval x (Polynomial.derivative p) * psi0 x + Polynomial.eval x p * (-(x / 2) * psi0 x)) x :=
    (Polynomial.hasDerivAt p x).mul (p556_psi0_hasDerivAt x)
  refine h.congr_deriv ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

theorem p556_deriv_polpsi (p : Polynomial ℝ) :
    deriv (fun y : ℝ => Polynomial.eval y p * psi0 y) =
      fun x : ℝ => Polynomial.eval x (Polynomial.derivative p - Polynomial.C (1 / 2) * Polynomial.X * p) * psi0 x :=
  funext fun x => (p556_polpsi_hasDerivAt p x).deriv

theorem p556_A_polpsi (p : Polynomial ℝ) :
    A (fun y : ℝ => Polynomial.eval y p * psi0 y) =
      fun x : ℝ => Polynomial.eval x (Polynomial.X * p - Polynomial.derivative p) * psi0 x := by
  funext x
  unfold A
  rw [p556_deriv_polpsi]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

theorem p556_psi0_eq : psi0 = fun y : ℝ => Polynomial.eval y (1 : Polynomial ℝ) * psi0 y := by
  funext y
  rw [Polynomial.eval_one, one_mul]

theorem p556_iter (n : ℕ) :
    A^[n] psi0 = fun x : ℝ => Polynomial.eval x (p556_he n) * psi0 x := by
  induction n with
  | zero =>
    rw [Function.iterate_zero, id, p556_he_zero]
    exact p556_psi0_eq
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, p556_A_polpsi, p556_he_succ]

theorem p556_he_deriv (n : ℕ) :
    Polynomial.derivative (p556_he (n + 1)) = Polynomial.C ((n : ℝ) + 1) * p556_he n := by
  induction n with
  | zero =>
    rw [p556_he_succ, p556_he_zero, Polynomial.derivative_one, sub_zero, mul_one,
      Polynomial.derivative_X, Nat.cast_zero, zero_add, Polynomial.C_1, mul_one]
  | succ n ih =>
    rw [p556_he_succ (n + 1), Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, ih, Polynomial.derivative_C_mul, p556_he_succ n, Nat.cast_succ,
      Polynomial.C_add (a := (n : ℝ) + 1) (b := 1), Polynomial.C_1]
    ring

theorem p556_he_ode (n : ℕ) :
    -Polynomial.derivative (Polynomial.derivative (p556_he n)) +
      Polynomial.X * Polynomial.derivative (p556_he n) = Polynomial.C (n : ℝ) * p556_he n := by
  cases n with
  | zero =>
    rw [p556_he_zero, Polynomial.derivative_one, Polynomial.derivative_zero, Nat.cast_zero,
      Polynomial.C_0]
    ring
  | succ m =>
    rw [p556_he_deriv, Polynomial.derivative_C_mul, p556_he_succ, Nat.cast_succ]
    ring

theorem p556_H_polpsi (p : Polynomial ℝ) (x : ℝ) :
    H (fun y : ℝ => Polynomial.eval y p * psi0 y) x =
      Polynomial.eval x (-Polynomial.derivative (Polynomial.derivative p) +
        Polynomial.X * Polynomial.derivative p + Polynomial.C (1 / 2) * p) * psi0 x := by
  unfold H
  rw [p556_deriv_polpsi, p556_deriv_polpsi]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_neg,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero,
    Polynomial.eval_one]
  ring

theorem p556_ground (x : ℝ) : H psi0 x = (1 / 2) * psi0 x := by
  have h := p556_H_polpsi 1 x
  rw [← p556_psi0_eq] at h
  rw [h, Polynomial.derivative_one, Polynomial.derivative_zero, neg_zero, mul_zero, zero_add,
    zero_add, mul_one, Polynomial.eval_C]

theorem p556_eigen (n : ℕ) (x : ℝ) :
    H (A^[n] psi0) x = ((n : ℝ) + 1 / 2) * (A^[n] psi0) x := by
  rw [p556_iter, p556_H_polpsi, p556_he_ode, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C]
  ring

theorem p556_comm (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f) (x : ℝ) :
    H (A f) x - A (H f) x = A f x := by
  have d0 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have c1 : ContDiff ℝ 2 (deriv f) := ContDiff.deriv' (n := 2) hf
  have d1 : Differentiable ℝ (deriv f) := c1.differentiable (by norm_num)
  have d2 : Differentiable ℝ (deriv (deriv f)) := c1.differentiable_deriv_two
  have e1 : deriv (A f) = fun y : ℝ => 1 / 2 * f y + y / 2 * deriv f y - deriv (deriv f) y := by
    funext y
    have h : HasDerivAt (fun z : ℝ => z / 2 * f z - deriv f z)
        (1 / 2 * f y + y / 2 * deriv f y - deriv (deriv f) y) y :=
      (((hasDerivAt_id' y).div_const 2).mul (d0 y).hasDerivAt).sub (d1 y).hasDerivAt
    exact h.deriv
  have e2 : deriv (deriv (A f)) = fun y : ℝ => 1 / 2 * deriv f y +
      (1 / 2 * deriv f y + y / 2 * deriv (deriv f) y) - deriv (deriv (deriv f)) y := by
    rw [e1]
    funext y
    have h : HasDerivAt (fun z : ℝ => 1 / 2 * f z + z / 2 * deriv f z - deriv (deriv f) z)
        (1 / 2 * deriv f y + (1 / 2 * deriv f y + y / 2 * deriv (deriv f) y) -
          deriv (deriv (deriv f)) y) y :=
      (((d0 y).hasDerivAt.const_mul (1 / 2)).add
        (((hasDerivAt_id' y).div_const 2).mul (d1 y).hasDerivAt)).sub (d2 y).hasDerivAt
    exact h.deriv
  have e3 : deriv (H f) = fun y : ℝ => -deriv (deriv (deriv f)) y +
      (2 * y / 4 * f y + y ^ 2 / 4 * deriv f y) := by
    funext y
    have h : HasDerivAt (fun z : ℝ => -deriv (deriv f) z + z ^ 2 / 4 * f z)
        (-deriv (deriv (deriv f)) y + (2 * y / 4 * f y + y ^ 2 / 4 * deriv f y)) y :=
      ((d2 y).hasDerivAt.neg).add
        (((p556_sq_hasDerivAt y).div_const 4).mul (d0 y).hasDerivAt)
    exact h.deriv
  have e4 : H (A f) x - A (H f) x = -deriv (deriv (A f)) x + x ^ 2 / 4 * A f x -
      (x / 2 * H f x - deriv (H f) x) := rfl
  rw [e4, e2, e3]
  unfold A H
  ring

theorem p556_int_mono (k : ℕ) :
    MeasureTheory.Integrable (fun x : ℝ => x ^ k * Real.exp (-(1 / 2) * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (k : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  simp only [Real.rpow_natCast] at h
  exact h

theorem p556_int_pol (p : Polynomial ℝ) :
    MeasureTheory.Integrable (fun x : ℝ => Polynomial.eval x p * Real.exp (-(1 / 2) * x ^ 2)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, add_mul]
    exact hp.add hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial, mul_assoc]
    exact (p556_int_mono n).const_mul a

theorem p556_polw_hasDerivAt (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Polynomial.eval y p * Real.exp (-(1 / 2) * y ^ 2))
      (Polynomial.eval x (Polynomial.derivative p - Polynomial.X * p) *
        Real.exp (-(1 / 2) * x ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp (-(1 / 2) * y ^ 2))
      (Real.exp (-(1 / 2) * x ^ 2) * (-(1 / 2) * (2 * x))) x :=
    ((p556_sq_hasDerivAt x).const_mul (-(1 / 2))).exp
  have h : HasDerivAt (fun y : ℝ => Polynomial.eval y p * Real.exp (-(1 / 2) * y ^ 2))
      (Polynomial.eval x (Polynomial.derivative p) * Real.exp (-(1 / 2) * x ^ 2) +
        Polynomial.eval x p * (Real.exp (-(1 / 2) * x ^ 2) * (-(1 / 2) * (2 * x)))) x :=
    (Polynomial.hasDerivAt p x).mul h1
  refine h.congr_deriv ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
  ring

theorem p556_ibp (p : Polynomial ℝ) :
    ∫ x : ℝ, Polynomial.eval x (Polynomial.derivative p - Polynomial.X * p) *
      Real.exp (-(1 / 2) * x ^ 2) = 0 :=
  MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun y : ℝ => Polynomial.eval y p * Real.exp (-(1 / 2) * y ^ 2))
    (fun x => p556_polw_hasDerivAt p x) (p556_int_pol _) (p556_int_pol p)

theorem p556_shift (n : ℕ) (q : Polynomial ℝ) :
    ∫ x : ℝ, Polynomial.eval x (p556_he (n + 1) * q) * Real.exp (-(1 / 2) * x ^ 2) =
      ∫ x : ℝ, Polynomial.eval x (p556_he n * Polynomial.derivative q) *
        Real.exp (-(1 / 2) * x ^ 2) := by
  have h := p556_ibp (p556_he n * q)
  have e : Polynomial.derivative (p556_he n * q) - Polynomial.X * (p556_he n * q) =
      p556_he n * Polynomial.derivative q - p556_he (n + 1) * q := by
    rw [Polynomial.derivative_mul, p556_he_succ]
    ring
  rw [e] at h
  simp only [Polynomial.eval_sub, sub_mul] at h
  rw [MeasureTheory.integral_sub (p556_int_pol _) (p556_int_pol _)] at h
  linarith

theorem p556_J (n : ℕ) :
    ∫ x : ℝ, Polynomial.eval x (p556_he n * p556_he n) * Real.exp (-(1 / 2) * x ^ 2) =
      (n.factorial : ℝ) * Real.sqrt (2 * Real.pi) := by
  induction n with
  | zero =>
    simp only [p556_he_zero, mul_one, Polynomial.eval_one, one_mul]
    rw [integral_gaussian, Nat.factorial_zero, Nat.cast_one, one_mul]
    congr 1
    ring
  | succ n ih =>
    rw [p556_shift, p556_he_deriv]
    have e : p556_he n * (Polynomial.C ((n : ℝ) + 1) * p556_he n) =
        Polynomial.C ((n : ℝ) + 1) * (p556_he n * p556_he n) := by ring
    rw [e]
    simp only [Polynomial.eval_C_mul, mul_assoc]
    rw [MeasureTheory.integral_const_mul, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring

theorem p556_rpow_half (a : ℝ) (ha : 0 < a) : (a ^ (-(1 : ℝ) / 2)) ^ 2 * a = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
  have e : -(1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = -1 := by norm_num
  rw [e, Real.rpow_neg_one]
  exact inv_mul_cancel₀ ha.ne'

theorem p556_rpow_quarter (a : ℝ) (ha : 0 < a) : (a ^ (-(1 : ℝ) / 4)) ^ 2 * Real.sqrt a = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, Real.sqrt_eq_rpow, ← Real.rpow_add ha]
  have e : -(1 : ℝ) / 4 * ((2 : ℕ) : ℝ) + 1 / 2 = 0 := by norm_num
  rw [e, Real.rpow_zero]

theorem p556_psi0_sq (x : ℝ) : psi0 x * psi0 x = Real.exp (-(1 / 2) * x ^ 2) := by
  unfold psi0
  rw [← Real.exp_add]
  congr 1
  ring

theorem p556_norm (n : ℕ) :
    ∫ x : ℝ, ((2 * Real.pi) ^ (-(1 : ℝ) / 4) * (n.factorial : ℝ) ^ (-(1 : ℝ) / 2) * A^[n] psi0 x) ^ 2
      = 1 := by
  have e : (fun x : ℝ =>
      ((2 * Real.pi) ^ (-(1 : ℝ) / 4) * (n.factorial : ℝ) ^ (-(1 : ℝ) / 2) * A^[n] psi0 x) ^ 2) =
      fun x : ℝ => (((2 * Real.pi) ^ (-(1 : ℝ) / 4)) ^ 2 * ((n.factorial : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2) *
        (Polynomial.eval x (p556_he n * p556_he n) * Real.exp (-(1 / 2) * x ^ 2)) := by
    funext x
    rw [p556_iter, ← p556_psi0_sq, Polynomial.eval_mul]
    ring
  rw [e, MeasureTheory.integral_const_mul, p556_J]
  have h1 := p556_rpow_half (n.factorial : ℝ) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have h2 := p556_rpow_quarter (2 * Real.pi) (by positivity)
  calc ((2 * Real.pi) ^ (-(1 : ℝ) / 4)) ^ 2 * ((n.factorial : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 *
        ((n.factorial : ℝ) * Real.sqrt (2 * Real.pi))
      = (((2 * Real.pi) ^ (-(1 : ℝ) / 4)) ^ 2 * Real.sqrt (2 * Real.pi)) *
        (((n.factorial : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 * (n.factorial : ℝ)) := by ring
    _ = 1 := by rw [h1, h2, mul_one]

end Mo80625Corrected

open OMA.S_mo_80625 Mo80625Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_80625.main := by
  exact ⟨⟨p556_ground, p556_comm, p556_eigen⟩, p556_norm⟩
