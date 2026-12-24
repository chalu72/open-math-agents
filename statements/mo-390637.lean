import Mathlib

open MeasureTheory
open scoped FourierTransform ENNReal

namespace OMA.S_mo_390637

/-- Claim from Muscalu and Schlag discussed in MathOverflow 390637:
for every dimension d >= 1, every Schwartz function f on R^d, every measurable set E
containing the support of the Fourier transform of f, and all 1 <= p <= q <= infty,
||f||_{L^q} <= |E|^{1/p - 1/q} ||f||_{L^p}.

Corrected statement, following issue 175796: the hypothesis `p ≤ 2` is added (the answer on the source
page, quoted in that issue, says the inequality holds for p ≤ 2 and fails for p > 2, and that the assumption
is probably missing by a typo). Nothing else is changed. The corrected statement is true; see the proof file.
-/
theorem main :
    ∀ (d : ℕ), 0 < d →
      ∀ (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
        (E : Set (EuclideanSpace ℝ (Fin d))),
        MeasurableSet E →
        tsupport (𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ)) ⊆ E →
        ∀ (p q : ℝ≥0∞), 1 ≤ p → p ≤ 2 → p ≤ q →
          eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) q volume ≤
            (volume E) ^ (1 / p.toReal - 1 / q.toReal) *
              eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) p volume := by
  sorry

end OMA.S_mo_390637
