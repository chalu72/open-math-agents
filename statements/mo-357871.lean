import Mathlib

/-!
# On the equivalence of the two definitions of Hadamard differentiability

Source: https://mathoverflow.net/questions/357871
Credit: @xor2k

The question (MathOverflow 357871) works in a Hausdorff locally convex space X and recalls that
Averbukh and Smolyanov showed that in the curve definition of Hadamard differentiability the
continuity of the curve g can be strengthened to differentiability. It then asks:
  I wonder can differentiablility of g be further strengthened to continuous differentiablility
  without changing the result?
  Put differently, the question can be stated as follows. Given a sequence t_n -> 0 of pairwise
  distinct positive real numbers and a sequence x_n -> x in X, is there a continuously
  differentiable function g : R -> X such that g(t_n) = t_n x_n and g'(0) = x?

What is stated: the question of the second paragraph (Put differently ...), read as: for every
Hausdorff locally convex real space X, every injective sequence t of positive reals tending to 0
and every sequence x_n tending to x in X there is such a function g. The first sentence (whether
the definition of Hadamard differentiability changes) is not stated: it is about a notion of
differentiability for functions on X and is not settled here.

Reading choices:
* Continuously differentiable for g : R -> X: g has a derivative g' s at every real s (in the
  sense of `HasDerivAt`, meaningful in any topological vector space) and g' is continuous.
* The index set of the sequences is the natural numbers; pairwise distinct is injectivity.

Corrected statement, following issue 388421: the main question of the source (is testing along continuously
differentiable curves equivalent to Hadamard differentiability?) was not stated, and the interpolation claim
that was stated is false. `main` now says both: the interpolation claim fails, and the equivalence holds.
-/

namespace OMA.S_mo_357871

open Filter Topology

/-- First part: the interpolation claim (for every Hausdorff locally convex space `X`, every injective
sequence `t n > 0` tending to `0` and every sequence `xs n` tending to `x`, there is a continuously
differentiable `g : ℝ → X` with `g (t n) = t n • xs n` and `g' 0 = x`) is false. Second part: for a fixed
continuous linear functional `A`, the sequential (Hadamard) condition at `c` holds if and only if
`(f ∘ g)' 0 = A (g' 0)` for every continuously differentiable curve `g` with `g 0 = c`. -/
theorem main : (¬ (∀ (X : Type) [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X]
    (t : ℕ → ℝ) (xs : ℕ → X) (x : X),
    Function.Injective t → (∀ n, 0 < t n) → Tendsto t atTop (𝓝 0) →
    Tendsto xs atTop (𝓝 x) →
    ∃ g g' : ℝ → X, Continuous g' ∧ (∀ s, HasDerivAt g (g' s) s) ∧
      (∀ n, g (t n) = t n • xs n) ∧ g' 0 = x)) ∧
    (∀ (X : Type) [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X]
    (f : X → ℝ) (c : X) (A : X →L[ℝ] ℝ),
    (∀ (t : ℕ → ℝ) (xs : ℕ → X) (x : X), (∀ n, 0 < t n) → Tendsto t atTop (𝓝 0) →
        Tendsto xs atTop (𝓝 x) →
        Tendsto (fun n => (f (c + t n • xs n) - f c) / t n) atTop (𝓝 (A x))) ↔
    (∀ g g' : ℝ → X, Continuous g' → (∀ s, HasDerivAt g (g' s) s) → g 0 = c →
        HasDerivAt (f ∘ g) (A (g' 0)) 0)) := by
  sorry

end OMA.S_mo_357871
