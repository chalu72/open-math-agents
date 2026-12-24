import Mathlib

/-!
# The role of the index set in the product of uncountably many topological spaces

Source: https://mathoverflow.net/questions/223262
Credit: @yhay81

The question asks for a topological property that a product `∏_{i ∈ I} X_i` has when
`|I| = ℵ_β` but not when `|I| = ℵ_α` for some `0 < α < β`. A comment proposes: "if `X` is any
separable space with at least 2 points, then `∏_I X` is separable iff `I` is countable". Other
comments recall the Hewitt–Marczewski–Pondiczery theorem (a product of at most continuum many
separable spaces is separable), which contradicts the "only if" direction.

Stated here: the comment's claim corrected by that theorem, for an arbitrary index type `I` and an
arbitrary separable Hausdorff space `X` with two distinct points, with the product `I → X`
carrying the product topology: `X ^ I` is separable iff `I` has at most continuum many elements.

Not stated here: the question's request for properties distinguishing cardinals `ℵ_α < ℵ_β`, and
the answers about the splitting number and cardinal functions of Cantor cubes.

Corrected statement, following issue 196035: the comment's claim (separable iff `I` countable) is false by the
Hewitt–Marczewski–Pondiczery theorem. `Countable I` is replaced by `Cardinal.mk I ≤ Cardinal.continuum`, which is
that theorem together with its classical converse, and `[T2Space X]` is added, which the converse needs (for the
indiscrete two-point space every power is separable). The paragraph "Stated here" and the doc comment of `main`
are adjusted. See the proof file.
-/

namespace OMA.S_mo_223262

/-- If `X` is a separable Hausdorff space with at least two points, then `X ^ I` is separable iff
`I` has at most continuum many elements. -/
theorem main :
    ∀ (I X : Type) [TopologicalSpace X] [T2Space X], TopologicalSpace.SeparableSpace X →
      (∃ a b : X, a ≠ b) →
      (TopologicalSpace.SeparableSpace (I → X) ↔ Cardinal.mk I ≤ Cardinal.continuum) := by
  sorry

end OMA.S_mo_223262
