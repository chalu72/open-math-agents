import Mathlib

/-!
# OEIS A186740: column and row generating functions

Source: https://oeis.org/A186740

Credit: @max-otc

The array is T(n,q) = 2^(2n) * sum_{j=1..q} cos(j*Pi/(2q+1))^(2n), with n ≥ 0 and q ≥ 1.
Claim (conjunction of two conjectures):
(1) For each q ≥ 1, the g.f. of column q (in x^n) equals
  (sum_{r=0..q-1} (q-r)(-1)^r C(2q-r,r) x^r) / (sum_{s=0..q} (-1)^s C(2q-s,s) x^s),
stated as: column series times the denominator equals the numerator, as formal power series over ℝ.
(2) For each n ≥ 0, the row series times (1-x)^2 is a polynomial.
The row series is taken as sum_{q≥1} T(n,q) x^(q-1) (the shift by x does not affect the polynomial claim).

Corrected statement (review report #119536): the sum in `T` runs over j = 1..q, not j = 1..n+1.
The name of the entry prints "Sum_{j=1..n+1}", but only the sum over j = 1..q gives the array
printed in the entry (1, 2, 3, ...; 1, 3, 5, ...; 1, 7, 13, ...; first column constantly 1) and
its DATA; with n+1 one gets T(1,1) = 2 instead of 1.
-/

namespace OMA.S_oeis_a186740

open PowerSeries

/-- The array entry T(n,q), as a real number. -/
noncomputable def T (n q : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * n) *
    ∑ j ∈ Finset.Icc 1 q, Real.cos ((j : ℝ) * Real.pi / (2 * (q : ℝ) + 1)) ^ (2 * n)

/-- Numerator series of the conjectured column g.f. -/
noncomputable def num (q : ℕ) : PowerSeries ℝ :=
  ∑ r ∈ Finset.range q,
    algebraMap ℝ (PowerSeries ℝ)
      (((q : ℝ) - r) * (-1) ^ r * ((Nat.choose (2 * q - r) r : ℕ) : ℝ)) * X ^ r

/-- Denominator series of the conjectured column g.f. -/
noncomputable def den (q : ℕ) : PowerSeries ℝ :=
  ∑ s ∈ Finset.range (q + 1),
    algebraMap ℝ (PowerSeries ℝ)
      ((-1) ^ s * ((Nat.choose (2 * q - s) s : ℕ) : ℝ)) * X ^ s

theorem main :
    (∀ q : ℕ, 1 ≤ q →
      PowerSeries.mk (fun n => T n q) * den q = num q) ∧
    (∀ n : ℕ, ∃ H : Polynomial ℝ,
      PowerSeries.mk (fun k => T n (k + 1)) * (1 - X) ^ 2 = (H : PowerSeries ℝ)) := by
  sorry

end OMA.S_oeis_a186740
