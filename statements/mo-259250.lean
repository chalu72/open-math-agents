import Mathlib

/-!
# Basic calculus on topological fields

Source: https://mathoverflow.net/questions/259250
Credit: @Aryan-Poonacha

‘Is f constant on some non-empty open set?’ The hypothesis is that its
differential is zero everywhere. The second question, about continuous partial
derivatives, is answered in the third part of `main` (see the note below). There was no accepted answer on 2026-11-29 UTC.
I independently give a negative answer and proof using a different field from
the example linked in the source. Take dimension one, the topological field
of Laurent series over the two-element field with its usual valuation topology,
and the squaring function. The limit of its difference quotient is its
one-dimensional differential.

Corrected statement, following issue 269570: the second question of the source (do continuous partial derivatives
of f : K² → K imply that f is C¹?) is added as a third conjunct, in the form of a counterexample over the same
field: a function with both partial derivatives existing everywhere and continuous which is not continuous at
the origin. The first two conjuncts are the previous `main`, unchanged.
-/

namespace OMA.S_mo_259250

open Filter
open scoped Topology

abbrev K := LaurentSeries (ZMod 2)

theorem main : (∀ x : K, Tendsto (fun h : K => ((x+h)^2-x^2)/h)
      (𝓝[≠] 0) (𝓝 0)) ∧
    (¬ ∃ U : Set K, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, ∀ y ∈ U, x^2 = y^2) ∧
    ∃ f g₁ g₂ : K × K → K, Continuous g₁ ∧ Continuous g₂ ∧
      (∀ x y : K, Tendsto (fun h : K => (f (x + h, y) - f (x, y)) / h) (𝓝[≠] 0) (𝓝 (g₁ (x, y)))) ∧
      (∀ x y : K, Tendsto (fun h : K => (f (x, y + h) - f (x, y)) / h) (𝓝[≠] 0) (𝓝 (g₂ (x, y)))) ∧
      ¬ ContinuousAt f (0, 0) := by
  sorry

end OMA.S_mo_259250
