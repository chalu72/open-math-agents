import Mathlib
/-! # Normalisation in fractional integration and Brownian motion
Source: https://mathoverflow.net/questions/293429
The Type I kernel as printed (with a plus sign) is not square integrable,
so it does not define a deterministic-kernel Wiener integral.

Corrected statement, following issue 269785: the kernel is taken with the minus sign, (t − s)^α − (−s)₊^α, as the same
post writes it a few lines below the misprinted display (the Mandelbrot–Van Ness kernel). With the minus sign the kernel
is square integrable on (−∞, t) exactly for α < 1/2 (given α > −1/2), so the statement is now this equivalence.
-/
namespace OMA.S_mo_293429
 theorem main : ∀ α t : ℝ, -(1 / 2 : ℝ) < α → 0 < t →
    (MeasureTheory.IntegrableOn
      (fun s : ℝ => ((t - s) ^ α - (max (-s) 0) ^ α) ^ (2 : ℕ))
      (Set.Iio t) ↔ α < 1 / 2) := by sorry
end OMA.S_mo_293429
