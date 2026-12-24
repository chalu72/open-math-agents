import Mathlib

open scoped Gradient Laplacian ContDiff

namespace OMA.S_mo_332826

/-- Source: https://mathoverflow.net/questions/332826
With the Lie expression interpreted as the Lie bracket of the gradient vector
fields, a suitable constant choice g ≠ f satisfies both requested conditions for
every f, harmonic or not: its gradient and the bracket both vanish. This is
a degenerate solution; no nonconstant g is claimed.

Changed statement (see issue 190176): f is smooth and harmonic (`ContDiff ℝ ∞ f`, `Δ f = 0`), and g is differentiable and
not constant (`Differentiable ℝ g ∧ ∃ x y, g x ≠ g y`). The text above describes the statement before this change. The
changed statement is false: for f = x₀² + x₁² − 2x₂² every such g is constant.
-/
theorem main : ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ f → (∀ x, Δ f x = 0) →
    ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ,
      g ≠ f ∧ Differentiable ℝ g ∧ (∃ x y, g x ≠ g y) ∧ ∀ x, inner ℝ (∇ f x) (∇ g x) = 0 ∧
        VectorField.lieBracket ℝ (∇ f) (∇ g) x = 0 := by
  sorry

end OMA.S_mo_332826