import Mathlib

/-!
# Bounds on a derivative pairing at three points

Source: https://mathoverflow.net/questions/342002
Credit: @marcusbuffett

For a C¹ map from ℝⁿ to ℝᵖ with p ≤ n, the question asks for bounds on
⟪f(x) - f(y), Df(z)(x - y)⟫, and asks whether it always equals ‖Df(z)(x - y)‖².

The first clause gives two-sided bounds from a bound on the derivative norm
along the segment joining the two endpoints. The second shows why segment
information is needed: in one dimension a single smooth function realizes
every real value even with the displacement and the derivative at the third
point both fixed to one. This also refutes the proposed upper bound and equality,
whose right-hand side is then one.

Corrected statement: in the first clause `∃ C : ℝ, (…) ∧` becomes `∀ C : ℝ, (…) →`, so that the clause is the bound
described above (every bound C of the derivative norm on the segment gives the estimate). With `∃ C` chosen after
x, y, z the clause held for any large C and said nothing about `f x - f y` (see issue 348837). The second clause and
everything else are unchanged.
-/

namespace OMA.S_mo_342002

theorem main : (∀ (n p : ℕ), p ≤ n →
    ∀ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)), ContDiff ℝ 1 f →
    ∀ (x y z : EuclideanSpace ℝ (Fin n)), ∀ C : ℝ,
      (∀ w ∈ segment ℝ y x, ‖fderiv ℝ f w‖ ≤ C) →
      abs (inner ℝ (f x - f y) (fderiv ℝ f z (x - y))) ≤ C * ‖fderiv ℝ f z‖ * ‖x - y‖ ^ 2) ∧
  (∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ deriv f (1 / 2) = 1 ∧
    ∀ r : ℝ, ∃ x y : ℝ, x - y = 1 ∧
      (f x - f y) * (deriv f (1 / 2) * (x - y)) = r) := by
  sorry

end OMA.S_mo_342002
