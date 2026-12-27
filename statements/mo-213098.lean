import Mathlib

/-! # Poisson algebra automorphisms of a symplectic manifold
https://mathoverflow.net/questions/213098

The standard symplectic plane. An operator on functions that restricts to a real-linear, multiplicative Poisson automorphism on smooth functions and is not a pullback.

Corrected statement, following issue 200499: the question is about algebra isomorphisms that preserve the
bracket, so multiplicativity on smooth functions is added to the conditions on T; the conjunct `T 1 ≠ 1`, which
contradicts multiplicativity, is removed. With this correction the statement is false: every such T is a
pullback. See the proof file.
-/
namespace OMA.S_mo_213098
open scoped ContDiff
abbrev P := ℝ × ℝ
abbrev F := P → ℝ
noncomputable def bracket (f g : F) (p : P) : ℝ :=
  fderiv ℝ f p (1,0) * fderiv ℝ g p (0,1) - fderiv ℝ f p (0,1) * fderiv ℝ g p (1,0)
theorem main : ∃ T : F → F,
    (∀ f, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (T f)) ∧
    (∀ f, T (T f) = f) ∧ (∀ f g, T (f+g) = T f + T g) ∧
    (∀ (a : ℝ) f, T (a • f) = a • T f) ∧
    (∀ f g, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → T (f * g) = T f * T g) ∧
    (∀ f g, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → T (bracket f g) = bracket (T f) (T g)) ∧
    ¬ ∃ h : P → P, ∀ f, ContDiff ℝ ∞ f → T f = f ∘ h := by sorry
end OMA.S_mo_213098
