import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers

namespace OMA.S_mo_69592

open MeasureTheory

/-- Two p-adic integrals over ℤ_p compared with their Archimedean averages (MathOverflow 69592,
https://mathoverflow.net/questions/69592).

Strengthened statement: in the first conjunct R must now be one rational function P/Q with integer coefficients and
Q(1) ≠ 0. In the original, R is an arbitrary function constrained only at the primes, so its limit at 1 could be
prescribed freely (see issue 311569). Everything else is unchanged.
-/
theorem main :
    (∀ f : Polynomial ℤ,
      ∃ R : ℝ → ℝ,
        (∃ P Q : Polynomial ℤ, Polynomial.aeval (1 : ℝ) Q ≠ 0 ∧
          R = fun t : ℝ => Polynomial.aeval t P / Polynomial.aeval t Q) ∧
        (∀ (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
          (μ : Measure ℤ_[p]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ],
          ∫ x : ℤ_[p], Polynomial.aeval ‖x‖ f ∂μ = R (p : ℝ)) ∧
        Filter.Tendsto R (nhds 1)
          (nhds ((1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..(1 : ℝ), Polynomial.aeval |x| f))) ∧
    ((∀ (p : ℕ) [Fact p.Prime] (_hp2 : p ≠ 2) [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
        (μ : Measure ℤ_[p]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ],
        ∫ x : ℤ_[p], ‖x ^ 2 - 1‖ ∂μ = ((p : ℝ) - 1) / ((p : ℝ) + 1)) ∧
      Filter.Tendsto (fun t : ℝ => (t - 1) / (t + 1)) (nhds 1) (nhds 0) ∧
      (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..(1 : ℝ), |x ^ 2 - 1| = 2 / 3 ∧
      (0 : ℝ) ≠ 2 / 3) := by
  sorry

end OMA.S_mo_69592
