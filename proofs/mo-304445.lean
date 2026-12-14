import OMAStatements.S_mo_304445

import Mathlib

/-!
# MathOverflow 304445: exp(-ζ_{S¹}'(0)) = (2π)² for ζ_{S¹}(s) = 2ζ(2s)

By the chain rule the derivative of s ↦ 2ζ(2s) at 0 is 4ζ'(0), and ζ'(0) = -log(2π)/2.
-/

namespace MO304445Corrected
open OMA.S_mo_304445

theorem p91_hasDerivAt_zeta2 :
    HasDerivAt (fun s : ℂ => 2 * riemannZeta (2 * s))
      (2 * (deriv riemannZeta (2 * 0) * (2 * 1))) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => 2 * s) (2 * 1) 0 := (hasDerivAt_id (0 : ℂ)).const_mul 2
  have h2 : HasDerivAt riemannZeta (deriv riemannZeta (2 * 0)) (2 * 0) :=
    (differentiableAt_riemannZeta (by norm_num)).hasDerivAt
  exact (h2.comp (0 : ℂ) h1).const_mul 2

end MO304445Corrected

open OMA.S_mo_304445 MO304445Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_304445.main := by
  rw [p91_hasDerivAt_zeta2.deriv, mul_zero, deriv_riemannZeta_zero]
  have hne : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr this.ne')
  have e : -(2 * (-Complex.log (2 * (Real.pi : ℂ)) / 2 * (2 * 1))) =
      Complex.log (2 * (Real.pi : ℂ)) + Complex.log (2 * (Real.pi : ℂ)) := by ring
  rw [e, Complex.exp_add, Complex.exp_log hne, sq]
