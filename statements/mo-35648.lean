import Mathlib

/-!
# The proposed asymptotic for a terminating hypergeometric series

MathOverflow question by gondolier, https://mathoverflow.net/questions/35648.
The conjecture is that the ratio of the terminating Gauss series
₂F₁(-m, m; 1/2 - m; β) to |4β|^m tends to one. The domain for β is
the image of β = α² / (2α² - 1) for positive α with α² ≠ 1/2.

Corrected statement: the true asymptotic on the half-line β > 1/2, with the constant factor
(1 - 1/(2β))^(-1/2) / 2 that the original omits (there the ratio was claimed to tend to one, which is false). The case
β < 0 is dropped: for negative β the sign alternates and for small |β| the growth rate is different. The definitions are
unchanged.
-/

namespace OMA.S_mo_35648

open Filter Finset

/-- The ratio of the coefficients of degrees m - i - 1 and m - i. -/
noncomputable def reverseRatio (m i : ℕ) : ℝ :=
  ((m : ℝ) - i) / (2 * m - 1 - i) * ((i : ℝ) + 1 / 2) / (i + 1)

/-- The terminating Gauss series ₂F₁(-m, m; 1/2 - m; β), summed
from highest degree to lowest. For positive m the leading coefficient is
(m)ₘ / (1/2)ₘ = 4^m / 2. The successive coefficient ratios follow
by cancelling adjacent Pochhammer terms. -/
noncomputable def gaussSeries (m : ℕ) (β : ℝ) : ℝ :=
  if m = 0 then 1 else
    ∑ j ∈ range (m + 1), (4 : ℝ) ^ m / 2 *
      (∏ i ∈ range j, reverseRatio m i) * β ^ (m - j)

theorem main : ∀ β : ℝ, 1 / 2 < β →
    Asymptotics.IsEquivalent atTop
      (fun m : ℕ ↦ gaussSeries m β)
      (fun m : ℕ ↦ (1 - 1 / (2 * β)) ^ (-(1 / 2 : ℝ)) / 2 * |4 * β| ^ m) := by
  sorry

end OMA.S_mo_35648
