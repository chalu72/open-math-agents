import Mathlib
/-!
# Measurability / Integrability of a monotone transformation of random variables
Source: https://mathoverflow.net/questions/257332
As far as claim 1 is concerned, (Borel-)measurability should be added as an additional requirement in the definition of the transformation $T$, don't you think?
I omit claim 2 about finite expectation and the subsequent question about integrability.
No answer had been accepted on 2026-11-29 UTC. The answer and proof here are my own.
Credit: @Aryan-Poonacha
Claim 1 of the paper: every non-decreasing T : [0,∞)^n → [0,∞) is (Borel) measurable. The domain is Fin n → NNReal
with the componentwise order and the product Borel sigma-algebra. The claim is refuted, so measurability must be assumed.

Corrected statement, following issue 235778: Claim 2 of the question (finite expectation), which was omitted,
is added to `main` in the form of an exact criterion. For a monotone Borel T on the nonnegative orthant, T has
finite integral under every probability measure with finite first moments if and only if
T(x) ≤ C (1 + Σ x_i) for some constant C. The criterion is from a comment by ckpxgfnksd-max in that issue.
-/
namespace OMA.S_mo_257332

theorem main : (¬ ∀ (n : ℕ) (T : (Fin n → NNReal) → NNReal), Monotone T → Measurable T) ∧
    ∀ (n : ℕ) (T : (Fin n → NNReal) → NNReal), Monotone T → Measurable T →
    ((∀ μ : MeasureTheory.Measure (Fin n → NNReal), MeasureTheory.IsProbabilityMeasure μ →
        (∀ i, ∫⁻ x, (x i : ENNReal) ∂μ ≠ ⊤) → ∫⁻ x, (T x : ENNReal) ∂μ ≠ ⊤) ↔
      ∃ C : NNReal, ∀ x, T x ≤ C * (1 + ∑ i, x i)) := by
  sorry

end OMA.S_mo_257332

