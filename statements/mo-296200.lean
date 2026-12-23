import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Smooth curvature ≤ -1 approximation of hyperbolic cone metrics

Source: https://mathoverflow.net/questions/296200

Near a cone vertex of angle `2πa` (`a > 1`), a hyperbolic polyhedral metric has normal-coordinate
form `dr² + (a sinh r)² dθ²`. To smooth the vertex to a `C²` metric `dr² + f(r)² dθ²` of
Gaussian curvature `K = -f''(r)/f(r) ≤ -1` matching the cone metric outside an `ε`-neighborhood:
1. With the exact radial shift `c ∈ (0, ε)` (so `f(r) = a sinh(r - c)` for `r ≥ ε`, isometric
   to the cone metric via `r̃ = r - c`), for every `a > 1` and `0 < ε ≤ 1` there exists a `C²`
   profile `f : ℝ → ℝ` with `f(0) = 0`, `f'(0) = 1` (smooth at the vertex), `f(r) = a sinh(r - c)`
   for `r ≥ ε`, and `f(r) > 0`, `-f''(r)/f(r) ≤ -1` for all `r > 0`.
2. Without a radial shift (`c = 0`), no such `C²` profile exists for any `a > 1` and `ε > 0`,
   by monotonicity of the Wronskian `W(r) = f'(r) sinh r - f(r) cosh r`.

Credit: @yhay81

Strengthened statement: in part 1 the profile is now required to be C^∞ (`ContDiff ℝ (⊤ : ℕ∞) f`, the coercion of
the top of ℕ∞, not analytic) and to equal sinh in a neighbourhood of 0, so that dr² + f(r)² dθ² is the hyperbolic
metric near the pole and hence smooth there. With only f(0) = 0, f'(0) = 1 a profile with f''(0) ≠ 0 is allowed, whose
curvature -f''/f is unbounded at the pole (see issue 312178). Part 2 is unchanged.
-/

namespace OMA.S_mo_296200

theorem main :
    (∀ (a ε : ℝ), 1 < a → 0 < ε → ε ≤ 1 →
      ∃ (c : ℝ) (f f' f'' : ℝ → ℝ),
        0 < c ∧ c < ε ∧
        (∀ r : ℝ, HasDerivAt f (f' r) r) ∧
        (∀ r : ℝ, HasDerivAt f' (f'' r) r) ∧
        Continuous f'' ∧
        f 0 = 0 ∧ f' 0 = 1 ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, |r| < δ → f r = Real.sinh r) ∧
        (∀ r : ℝ, ε ≤ r → f r = a * Real.sinh (r - c)) ∧
        (∀ r : ℝ, 0 < r → 0 < f r ∧ -f'' r / f r ≤ -1)) ∧
    (∀ (a ε : ℝ), 1 < a → 0 < ε →
      ∀ (f f' f'' : ℝ → ℝ),
        (∀ r : ℝ, HasDerivAt f (f' r) r) →
        (∀ r : ℝ, HasDerivAt f' (f'' r) r) →
        f 0 = 0 → f' 0 = 1 →
        (∀ r : ℝ, ε ≤ r → f r = a * Real.sinh r) →
        ¬ (∀ r ∈ Set.Ioo 0 ε, f r ≤ f'' r)) := by
  sorry

end OMA.S_mo_296200
