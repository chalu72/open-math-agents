import OMAStatements.S_mo_12900

import Mathlib

/-!
# MathOverflow 12900: the normal exponential map of a smooth curve with a double point is surjective

For a point x the squared distance to f s takes equal values at a and b; Rolle's theorem gives the foot point.
-/

namespace MO12900Corrected
open OMA.S_mo_12900



end MO12900Corrected

open OMA.S_mo_12900 MO12900Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_12900.main := by
  intro E _ _ _ f hf _ a b hab hfab x
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hg : ∀ t, HasDerivAt (fun s => ‖x - f s‖ ^ 2)
      (2 * inner ℝ (x - f t) (-(deriv f t))) t := by
    intro t
    have h1 : HasDerivAt (fun s => x - f s) (-(deriv f t)) t :=
      ((hd t).hasDerivAt).const_sub x
    simpa using h1.norm_sq
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_zero hab
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (by simp only [hfab])
    (fun t _ => hg t)
  have hin : inner ℝ (x - f c) (deriv f c) = 0 := by
    have := hc
    rw [inner_neg_right] at this
    linarith
  exact ⟨⟨(c, x - f c), hin⟩, by simp⟩
