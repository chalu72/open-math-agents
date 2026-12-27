import Mathlib

/-!
# OEIS A248834

Numerator of the curvature of touching circles inscribed in the smaller segment of a circle
of radius 1/6 cut by a chord of length sqrt(8/75).
Offset: 0. Terms: 15, 25, 245, 3025, 39605, 525625, ...

Conjecture (Colin Barker, Oct 15 2014):
`a(n) = 17*a(n-1) - 51*a(n-2) + 27*a(n-3)` for n > 3.

Corrected statement, following issue 98269: `a` is defined by the conjectured recurrence, so the recurrence
holds by definition and the curvatures do not appear. Added to `main`: for every chain of circles as in the
entry (chord on the line y = 0; containing circle of radius 1/6 with centre (0, -1/30); circle n has radius
R n and centre (x n, R n), touches the chord and the containing circle; R 0 = 1/15; consecutive circles
touch; circle n + 2 is not circle n), the curvature 1/R n is a rational number whose numerator in lowest
terms is a n and whose denominator, for n ≥ 1, is 3^(n-1).
-/

namespace OMA.S_oeis_a248834

/-- Terms defined by their first four values and the recurrence for `n >= 4`. -/
def a : ℕ → ℤ
  | 0 => 15
  | 1 => 25
  | 2 => 245
  | 3 => 3025
  | (n + 4) => 17 * a (n + 3) - 51 * a (n + 2) + 27 * a (n + 1)

theorem main : (∀ n : ℕ, a (n + 4) = 17 * a (n + 3) - 51 * a (n + 2) + 27 * a (n + 1)) ∧
    (∀ (x R : ℕ → ℝ),
      (∀ n, 0 < R n) →
      R 0 = 1 / 15 →
      (∀ n, x n ^ 2 + (R n + 1 / 30) ^ 2 = (1 / 6 - R n) ^ 2) →
      (∀ n, (x (n + 1) - x n) ^ 2 + (R (n + 1) - R n) ^ 2 = (R (n + 1) + R n) ^ 2) →
      (∀ n, (x (n + 2), R (n + 2)) ≠ (x n, R n)) →
      ∀ n, ∃ q : ℚ, (q : ℝ) = 1 / R n ∧ q.num = a n ∧ (1 ≤ n → q.den = 3 ^ (n - 1))) := by
  sorry

end OMA.S_oeis_a248834
