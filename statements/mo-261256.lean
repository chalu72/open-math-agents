import Mathlib

/-! # Chern Character Number Belongs to integer
https://mathoverflow.net/questions/261256

For the closed manifold S¹, represented by the period-one coordinate, the
rank-one loop g(x)=exp(2πix) is a GL₁(ℂ)-valued representative. In dimension
one the displayed odd Chern character has only its k=0 term, whose pairing is
the integral of g⁻¹ dg.

Corrected statement: with the normalisation `1/(2πi)` the pairing is an integer, that is,
`oddPairing g` is an integer multiple of `2πi` (the winding number of `g`).
-/
namespace OMA.S_mo_261256

open scoped ContDiff

noncomputable def oddPairing (g : ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, (g x)⁻¹ * deriv g x

theorem main : ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → Function.Periodic g 1 →
    (∀ x, g x ≠ 0) → ∃ z : ℤ, oddPairing g = 2 * Real.pi * Complex.I * (z : ℂ) := by sorry

end OMA.S_mo_261256
