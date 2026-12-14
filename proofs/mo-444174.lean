import OMAStatements.S_mo_444174

import Mathlib

/-!
# MathOverflow 444174: ∫ₐᵇ −f′ = f(a) − f(b)

The fundamental theorem of calculus.
-/

namespace MO444174Corrected
open OMA.S_mo_444174
open scoped ContDiff



end MO444174Corrected

open scoped ContDiff in
open OMA.S_mo_444174 MO444174Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_444174.main := by
  intro a b _ f hf
  have hd : Differentiable ℝ f := ContDiff.differentiable hf (by simp only [ne_eq, WithTop.coe_ne_zero, ENat.top_ne_zero, not_false_eq_true])
  have hc : Continuous (deriv f) := ContDiff.continuous_deriv hf (by exact_mod_cast le_top)
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x) (hc.intervalIntegrable a b)]
  ring
