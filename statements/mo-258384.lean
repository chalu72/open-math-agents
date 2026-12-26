import Mathlib

/-!
# Existence and uniqueness for a strongly monotone variational inequality

Let `K ⊆ ℝⁿ` be closed and convex and `F : K → ℝⁿ` continuous and strongly monotone,
`(x - y)ᵀ (F x - F y) ≥ α ‖x - y‖²` with `α > 0`. The question asks to show that there is a unique
`x*` in `K` with `F(x*)ᵀ (x - x*) ≥ 0` for all `x ∈ K`.

This statement formalizes the whole claim, existence and uniqueness, for nonempty `K`.

Source: https://mathoverflow.net/questions/258384

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Corrected statement, following issue 122095: the conclusion is existence and uniqueness (the question asks
about existence), and the hypothesis that `K` is nonempty is added (without it no solution exists). The
corrected statement is true; see the proof file.
-/

namespace OMA.S_mo_258384

theorem main : ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ),
    K.Nonempty → IsClosed K → Convex ℝ K → ContinuousOn F K → 0 < α →
    (∀ x ∈ K, ∀ y ∈ K, α * ‖x - y‖ ^ 2 ≤ @inner ℝ _ _ (x - y) (F x - F y)) →
    ∃! x₁, x₁ ∈ K ∧ ∀ x ∈ K, 0 ≤ @inner ℝ _ _ (F x₁) (x - x₁) := by sorry

end OMA.S_mo_258384
