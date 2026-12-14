import OMAStatements.S_mo_257399

import Mathlib

/-!
# MathOverflow 257399: e(exp(iπ/4), -i) = 3/8

-i / exp(iπ/4) = exp(-(3π/4) i), so the argument is -3π/4 and |arg| / (2π) = 3/8.
-/

namespace MO257399Corrected
open OMA.S_mo_257399 Complex

-- -i / exp(i pi/4) = exp(-(3 pi/4) i), and -pi < -(3 pi/4) <= pi, so the argument is -(3 pi/4).
theorem p74_quot : -Complex.I / Complex.exp (Real.pi / 4 * Complex.I) =
    Complex.exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
  rw [div_eq_iff (Complex.exp_ne_zero _), ← Complex.exp_add]
  have h : ((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I + Real.pi / 4 * Complex.I =
      -(Real.pi / 2 * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

theorem p74_arg : Complex.arg (-Complex.I / Complex.exp (Real.pi / 4 * Complex.I)) =
    -(3 * Real.pi / 4) := by
  rw [p74_quot, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

end MO257399Corrected

open OMA.S_mo_257399 MO257399Corrected Complex in
theorem OMA.solution : type_of% @OMA.S_mo_257399.main := by
  unfold e
  rw [p74_arg, abs_of_neg (by linarith [Real.pi_pos])]
  have := Real.pi_pos
  field_simp
  ring
