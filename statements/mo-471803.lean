import Mathlib

/-!
# Smooth characteristics of an Itô diffusion?
Source: https://mathoverflow.net/questions/471803

A negative answer via the necessary generator identity, avoiding any assumption
that the characteristics are absolutely continuous in general. For zero drift
and no killing the Itô second-order coefficient is σ²/2. If smooth speed and
scale densities m and p existed, the expression (d/dm)(d/ds) would require
m p σ² = 2. There is a uniformly positive Lipschitz volatility for which no
smooth functions can satisfy even this necessary identity.

Corrected statement: the excluded functions m, p are smooth, `ContDiff ℝ (⊤ : ℕ∞)`. In the original the exponent is the
bare `⊤` of `WithTop ℕ∞`, which means real-analytic, so only analytic pairs were excluded although the text above speaks
of smooth functions. The corrected statement implies the original one. Everything else is unchanged.
-/
namespace OMA.S_mo_471803

theorem main : ∃ σ : ℝ → ℝ, LipschitzWith 1 σ ∧ (∀ x, 1 ≤ σ x) ∧
    ¬ ∃ m p : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) m ∧ ContDiff ℝ (⊤ : ℕ∞) p ∧
      ∀ x, m x * p x * σ x ^ 2 = 2 := by
  sorry

end OMA.S_mo_471803
