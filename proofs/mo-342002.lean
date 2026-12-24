import OMAStatements.S_mo_342002

import Mathlib

/-!
# MathOverflow 342002: the bound of the first clause for every bound C of the derivative on the segment

First clause (`p217_bound`): if ‖Df(w)‖ ≤ C on the segment from y to x, then C ≥ 0 (y is on the segment),
‖f x − f y‖ ≤ C‖x − y‖ by the mean value inequality on the convex segment, ‖Df(z)(x − y)‖ ≤ ‖Df(z)‖‖x − y‖, and the
Cauchy–Schwarz inequality gives |⟪f x − f y, Df(z)(x − y)⟫| ≤ C‖Df(z)‖‖x − y‖². The hypothesis p ≤ n is not used.

Second clause (`p217_example`): f(t) = t², f′(1/2) = 1, and for x = (r + 1)/2, y = (r − 1)/2 the expression is
x + y = r.
-/

namespace Mo342002Corrected
open OMA.S_mo_342002

/-- Mean value inequality on the segment, Cauchy-Schwarz and the operator norm bound. -/
theorem p217_bound {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : E → F) (hf : Differentiable ℝ f)
    (x y z : E) (C : ℝ) (hC : ∀ w ∈ segment ℝ y x, ‖fderiv ℝ f w‖ ≤ C) :
    abs (inner ℝ (f x - f y) (fderiv ℝ f z (x - y))) ≤ C * ‖fderiv ℝ f z‖ * ‖x - y‖ ^ 2 := by
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC y (left_mem_segment ℝ y x))
  have h1 : ‖f x - f y‖ ≤ C * ‖x - y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (s := segment ℝ y x)
      (fun w _ => hf.differentiableAt) hC (convex_segment y x)
      (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  have h2 : ‖fderiv ℝ f z (x - y)‖ ≤ ‖fderiv ℝ f z‖ * ‖x - y‖ :=
    ContinuousLinearMap.le_opNorm (fderiv ℝ f z) (x - y)
  calc abs (inner ℝ (f x - f y) (fderiv ℝ f z (x - y)))
      ≤ ‖f x - f y‖ * ‖fderiv ℝ f z (x - y)‖ := abs_real_inner_le_norm _ _
    _ ≤ (C * ‖x - y‖) * (‖fderiv ℝ f z‖ * ‖x - y‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))
    _ = C * ‖fderiv ℝ f z‖ * ‖x - y‖ ^ 2 := by ring

/-- The square function has derivative one at one half. -/
theorem p217_deriv_sq : deriv (fun t : ℝ => t ^ 2) (1 / 2) = 1 := by
  have h := (hasDerivAt_pow 2 (1 / 2 : ℝ)).deriv
  rw [h]
  norm_num

/-- The square function realizes every real value. -/
theorem p217_example : ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ deriv f (1 / 2) = 1 ∧
    ∀ r : ℝ, ∃ x y : ℝ, x - y = 1 ∧
      (f x - f y) * (deriv f (1 / 2) * (x - y)) = r := by
  refine ⟨fun t : ℝ => t ^ 2, contDiff_id.pow 2, p217_deriv_sq, ?_⟩
  intro r
  refine ⟨(r + 1) / 2, (r - 1) / 2, by ring, ?_⟩
  rw [p217_deriv_sq]
  ring

end Mo342002Corrected

open OMA.S_mo_342002 Mo342002Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_342002.main := by
  refine ⟨?_, p217_example⟩
  intro n p _ f hf x y z C hC
  exact p217_bound f (hf.differentiable one_ne_zero) x y z C hC
