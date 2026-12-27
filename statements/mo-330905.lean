import Mathlib

/-!
# Ehud Meir's double contour integral

Source: https://mathoverflow.net/questions/330905
Credit: @saphitv

We formalize the explicit integral in the question's edit. Both circles
are positively oriented, centered at zero, and have radius 0.99.

Corrected statement, following issue 235857: instead of saying only that the double integral is some rational
function of x, `main` gives its value for ‖x‖ < 1/10. The closed formula is the one posted in that issue by
ckpxgfnksd-max.
-/

namespace OMA.S_mo_330905

noncomputable def integrand (a b x : ℂ) : ℂ :=
  ((a⁻¹ - 1) * (b⁻¹ - 1)) /
    ((1 - a*b*x) * (1 - a*b⁻¹*x) * (1 - a⁻¹*b*x) * (1 - a⁻¹*b⁻¹*x) *
      (1 - a*x)^2 * (1 - a⁻¹*x)^2 * (1 - b*x)^2 * (1 - b⁻¹*x)^2)

noncomputable def doubleIntegral (x : ℂ) : ℂ :=
  ∮ b in C(0, (99 / 100 : ℝ)), ∮ a in C(0, (99 / 100 : ℝ)), integrand a b x

theorem main : ∀ x : ℂ, ‖x‖ < 1 / 10 →
    doubleIntegral x = (2 * Real.pi * Complex.I) ^ 2 *
      (x^10 - x^8 - x^7 + 2*x^6 + 2*x^5 + 2*x^4 - x^3 - x^2 + 1) /
      ((1 - x^2)^6 * (1 + x^2)^2 * (1 + x + x^2)^3) := by
  sorry

end OMA.S_mo_330905
