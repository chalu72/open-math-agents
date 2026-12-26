import Mathlib
/-!
# Which local homeos to numerical space are bijective?
Source: https://mathoverflow.net/questions/13479
Credit: @Aryan-Poonacha
So I am wondering if a surjective local homeomorphism $f$ from some connected space $X$ to $\mathbb{R}^n$ is necessarily a covering?
The differentiable case is left out. The question had no accepted answer when read on
2026-11-29 UTC. The answer and proof here are this submission's own.
Reading: X is an arbitrary connected topological space (no separation axiom assumed, as in the question),
R^n is EuclideanSpace; the ask is whether every surjective local homeomorphism X to R^n is a covering map.
Answer: no, so the universal claim is refuted.

Corrected statement, following issue 378391: the differentiable case, which the problem asks as well ("the same
question in the differentiable case (X a connected smooth manifold, f a surjective local diffeomorphism)"), is
added as a second conjunct; the first conjunct is the original `main`. A smooth manifold is taken to be Hausdorff
and second countable, modelled on ℝⁿ without boundary, and smooth means C^∞. The second conjunct is also true
(the answer is no in the differentiable case as well); see the proof file.
-/
namespace OMA.S_mo_13479
theorem main : (¬ ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [ConnectedSpace X]
    (f : X → EuclideanSpace ℝ (Fin n)), IsLocalHomeomorph f → Function.Surjective f →
      IsCoveringMap f) ∧
    (¬ ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
      [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) ((⊤ : ℕ∞) : WithTop ℕ∞) X]
      [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
      (f : X → EuclideanSpace ℝ (Fin n)),
      IsLocalDiffeomorph (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      Function.Surjective f → IsCoveringMap f) := by
  sorry
end OMA.S_mo_13479
