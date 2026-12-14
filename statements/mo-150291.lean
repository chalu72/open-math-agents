import Mathlib
/-! # About large z behavior of the hypergeometric function ₂F₁(1/2,1/2;1;z)
Source: https://mathoverflow.net/questions/150291

On the real branch z < 1 we use Euler's integral for the Gauss function.
Test the proposed asymptotic equivalent along the positive real ray.

Corrected statement: the comparison function is taken with the positive sign, `Λ/π · √(2/u) · log(u/Λ²)`. With the
minus sign the quotient is negative for u > Λ² (the integral is positive) and tends to -1.
-/
namespace OMA.S_mo_150291
open Filter MeasureTheory
open scoped Topology
noncomputable def gaussHalf (z : ℝ) : ℝ :=
  ∫ t in Set.Ioo (0:ℝ) 1, 1 / (Real.pi * Real.sqrt (t * (1-t) * (1-z*t)))

theorem main : ∀ Λ : ℝ, 0 < Λ → Tendsto
    (fun u : ℝ => gaussHalf ((1-u/Λ^2)/2) /
      (Λ / Real.pi * Real.sqrt (2/u) * Real.log (u/Λ^2))) atTop (𝓝 1) := by sorry
end OMA.S_mo_150291
