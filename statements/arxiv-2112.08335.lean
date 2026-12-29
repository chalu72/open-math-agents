import Mathlib

/-!
# Covering lemma for Lebesgue measure of neighborhoods of connected compact sets

Source: https://arxiv.org/abs/2112.08335, Lemma `lem:covering_lemma` (in `cle_tightness_final.tex`,
Section 3, before Proposition `prop:boundary_distance_tail_bounds`)
Credit: @yhay81

Claim: There exists c₀ > 0 such that for all ε > 0, all δ ∈ (0, 1/2), and every connected compact
set K ⊆ ℂ of diameter at least ε, the Lebesgue measure of the (δ ε)-neighborhood of K is at least c₀ δ times the
Lebesgue measure of the ε-neighborhood of K.

Conventions:
- `ℂ` carries its standard two-dimensional Lebesgue measure `MeasureTheory.volume`.
- The ε-neighborhood of `K ⊆ ℂ` is `Metric.thickening ε K`.
- The lower bound on the diameter, `ε ≤ Metric.diam K`, is not in the printed lemma; without it the claim
  is false (K a single point).
- `IsConnected K` matches connected (and nonempty); `IsCompact K` matches compact.

Not stated here: the sharp constant, and the remainder of the paper (tightness of chemical distance approximations for
CLE_κ carpets).

Corrected statement, following issue 401629: the printed lemma is false without a lower bound on the diameter of K
(K a single point). `main` adds the hypothesis ε ≤ diam K.
-/

namespace OMA.S_arxiv_2112_08335

open MeasureTheory

/-- Lemma `lem:covering_lemma` with the diameter condition: there exists `c₀ > 0` such that for all `ε > 0`,
`δ ∈ (0, 1/2)`, and connected compact `K ⊆ ℂ` with `ε ≤ diam K`,
`c₀ * δ * volume (Metric.thickening ε K) ≤ volume (Metric.thickening (δ * ε) K)`. -/
theorem main :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ ε : ℝ, 0 < ε →
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ∀ K : Set ℂ, IsConnected K → IsCompact K → ε ≤ Metric.diam K →
        ENNReal.ofReal (c₀ * δ) * volume (Metric.thickening ε K) ≤
          volume (Metric.thickening (δ * ε) K) := by
  sorry

end OMA.S_arxiv_2112_08335
