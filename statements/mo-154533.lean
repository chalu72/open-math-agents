import Mathlib

/-!
# MathOverflow 154533: Question concerning Mellin transforms

Source: https://mathoverflow.net/questions/154533
Credit: @YevhenDiachenko0

The asker considers φ with |φ(σ + iy)| < C e^{π|y|/2} in a strip a < σ < b and
g(x) = (1/2πi) ∫_{σ-i∞}^{σ+i∞} Γ(s) φ(s) x^{-s} ds (σ in the strip), proved lim_{x→0+} g(x) = φ(0)
when the strip reaches -∞ or φ has similar bounds further left, and asks whether this holds for
any strip, given that φ(0) is known. Convention: φ is holomorphic on a connected open set U
containing the strip and the point 0 (so φ(0) is the value of the same analytic function);
the contour integral is written as (1/2π) ∫_ℝ (...)(σ + iy) dy, with the principal power x^{-s}
for real x > 0. The statement is the asker's claim for every σ in the strip.

Changed statement: φ is required to be holomorphic on the whole half-plane to the left of the right edge of the strip
(`{s | s.re < b} ⊆ U`, so there is no singularity between 0 and the strip; see issue 345651), and the strip is required to
lie to the right of 0 (`0 ≤ a`). Everything else is unchanged.
-/

namespace OMA.S_mo_154533
open Complex Filter Topology

theorem main : ∀ (φ : ℂ → ℂ) (U : Set ℂ) (a b C : ℝ), IsOpen U → IsConnected U →
    DifferentiableOn ℂ φ U → (0 : ℂ) ∈ U → {s : ℂ | s.re < b} ⊆ U → 0 ≤ a → a < b →
    (∀ s : ℂ, a < s.re → s.re < b → ‖φ s‖ < C * Real.exp (Real.pi / 2 * |s.im|)) →
    ∀ σ : ℝ, a < σ → σ < b →
      Tendsto (fun x : ℝ => (1 / (2 * Real.pi) : ℂ) *
          ∫ y : ℝ, Gamma (σ + y * I) * φ (σ + y * I) * (x : ℂ) ^ (-((σ : ℂ) + y * I)))
        (𝓝[>] 0) (𝓝 (φ 0)) := by
  sorry

end OMA.S_mo_154533
