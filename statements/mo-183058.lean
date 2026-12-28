import Mathlib

/-!
# Summability of ratios of moments of a weight

Source: https://mathoverflow.net/questions/183058
Credit: @jaredwilder

READING CHOICES:
- The source explicitly asks for sufficient conditions if a full characterization is unknown.
- We give a sufficient condition: the probability density w is pointwise bounded
  above by C and below by a fixed positive c on the entire unit interval.
- Such weights form a nontrivial class, not only a specific example.
- Second part of `main`: the weaker condition named in issue 199178 (from the answer on the source
  page): c (1 - t)^α ≤ w(t) ≤ C (1 - t)^β for t in [1 - δ, 1), with α > -1 and α - β < 1; nothing is
  assumed about w on [0, 1 - δ) beyond integrability. This covers the weights c_α (1 - t)^α of the question.
- The source's moments use Lebesgue interval integrals over [0,1].
- Integrability and normalization express that w is a probability density.
- The target is summability of the precise original moment-ratio sequence.

Corrected statement, following issue 199178: `main` covered only weights bounded between two positive constants
on the whole interval. It keeps that part and adds the power-law condition near t = 1 named in that issue:
c (1 - t)^α ≤ w(t) ≤ C (1 - t)^β on [1 - δ, 1), α > -1, α - β < 1.
-/

namespace OMA.S_mo_183058

noncomputable def moment (w : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ k * w x

theorem main : (∀ (w : ℝ → ℝ) (c C : ℝ), 0 < c →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, c ≤ w x ∧ w x ≤ C) →
      IntervalIntegrable w MeasureTheory.volume 0 1 →
      (∫ x in (0 : ℝ)..1, w x) = 1 →
      Summable (fun k : ℕ =>
        (moment w (2*k) - 2 * moment w (2*k+1) + moment w (2*k+2)) /
          moment w (2*k+1))) ∧
    ∀ (w : ℝ → ℝ) (c C α β δ : ℝ), 0 < c → 0 < δ → δ ≤ 1 → -1 < α → α - β < 1 →
      (∀ x ∈ Set.Ico (1 - δ) 1, c * (1 - x) ^ α ≤ w x ∧ w x ≤ C * (1 - x) ^ β) →
      IntervalIntegrable w MeasureTheory.volume 0 1 →
      (∫ x in (0 : ℝ)..1, w x) = 1 →
      Summable (fun k : ℕ =>
        (moment w (2*k) - 2 * moment w (2*k+1) + moment w (2*k+2)) /
          moment w (2*k+1)) := by
  sorry

end OMA.S_mo_183058
