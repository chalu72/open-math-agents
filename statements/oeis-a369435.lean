import Mathlib

/-!
# A369435: Square array A(n, k) = n! * [t^n] (exp(t)/(1+k-k*exp(t))) for n >= 0 and k >= 0, read by antidiagonals upwards.

Source: https://oeis.org/A369435
Credit: @xor2k

Formula section of A369435 (the bracketed remark is by Peter Luschny, Apr 26 2024):
  Conjecture: A(n, n) = (n + 1) * A321189(n) for n >= 0. [This is true. - Peter Luschny, Apr 26 2024]

Scope: the catalogue row also carries the heading of the comment section of the entry (The following
formulae are conjectures:), which there introduces four other items (1)-(4) (a determinant, two
recurrences, a Stirling number expansion). Those items are separate comments and are not part of the
row text. They are added here as further parts of `main`, after the formula item quoted above:
  (1) det(A(0..n, k..k+n)) = (Product_{i=1..n} i!)^2 for k >= 0 and n >= 0.
  (2) A(n, k) = 1 + k * (Sum_{i=0..n-1} binomial(n, i) * A(i, k)) for n > 0, A(0, k) = 1.
  (3) A(n, k) = (k+1)^n + k * (Sum_{i=0..n-2} binomial(n, i) * A(i, k) * ((k+1)^(n-i) - (k+1) * k^(n-1-i)))
      for n > 1, A(n, k) = (k+1)^n for n < 2.
  (4) With B(n, k) = (k!) * (Sum_{i=k..n} (i!) * S2(i, k) * S2(n+1, i+1)), S2 the Stirling numbers of the
      second kind (`Nat.stirlingSecond`): (a) B(n, k) = Sum_{i=0..k} (-1)^(k-i) * binomial(k, i) * A(n, i)
      for 0 <= k <= n; (b) e.g.f. of row n: exp(x) * (Sum_{k=0..n} B(n, k) * x^k / (k!)).

Conventions:
* `A n k` is n! times the coefficient of t^n in exp(t)/(1+k-k*exp(t)), a formal power series over ℚ
  (the denominator has constant term 1, so the quotient is the product with the power series
  inverse). n is the exponent, k the parameter, as in the name and the PARI program of the entry;
  column k has the e.g.f. exp(t)/(1+k-k*exp(t)).
* `a n` is A321189(n) (offset 0) by the name of that entry: a(n) = n! * [x^n] 1 - 1/(n - 1/(exp(x) - 1)).
  Since 1/(exp(x) - 1) has a pole at 0, the expression is evaluated literally in the field of formal
  Laurent series over ℚ, and the coefficient of x^n is taken there.
* Both are rational numbers by definition (they are in fact nonnegative integers); the identity is
  stated in ℚ for every n ≥ 0.

Numerical check: a Python copy of the definitions (exact rational series arithmetic, the Laurent
series handled with its pole) gives
  A(n-k, k), antidiagonals: 1, 1, 1, 1, 2, 1, 1, 6, 3, 1, 1, 26, 15, 4, 1, 1, 150, 111, 28, 5, 1, ...
    compared with DATA of A369435: identical for all 66 terms;
  a(n): 1, 1, 5, 73, 2169, 108901, 8288293, 890380177, 128364028145, 23918924529901, ...
    compared with DATA of A321189: identical for all 17 terms;
  A(n, n): 1, 2, 15, 292, 10845, 653406, 58018051, 7123041416, 1155276253305, 239189245299010, ...
    equal to (n+1)*a(n) for n < 20.

Supplemented statement: the earlier docstring said that items (1)-(4) of the entry's comment section (the
following formulae are conjectures) are not stated. `main` keeps the earlier claim and adds them.
-/

namespace OMA.S_oeis_a369435

/-- A369435: A(n, k) = n! * [t^n] exp(t)/(1+k-k*exp(t)). -/
noncomputable def A (n k : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n
    (PowerSeries.exp ℚ * (1 + (k : PowerSeries ℚ) - (k : PowerSeries ℚ) * PowerSeries.exp ℚ)⁻¹)

/-- A321189 (offset 0): a(n) = n! * [x^n] (1 - 1/(n - 1/(exp(x) - 1))), in Laurent series. -/
noncomputable def a (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * HahnSeries.coeff
    (1 - 1 / ((n : LaurentSeries ℚ) - 1 / ((PowerSeries.exp ℚ - 1 : PowerSeries ℚ) : LaurentSeries ℚ)))
    (n : ℤ)

/-- B(n, k) = k! * Sum_{i=k..n} i! * S2(i, k) * S2(n+1, i+1) of item (4) of the comment section
(zero for k > n, where the sum is empty). -/
noncomputable def B (n k : ℕ) : ℚ :=
  (k.factorial : ℚ) * ∑ i ∈ Finset.Icc k n,
    (i.factorial : ℚ) * (Nat.stirlingSecond i k : ℚ) * (Nat.stirlingSecond (n + 1) (i + 1) : ℚ)

/-- The conjecture A(n, n) = (n + 1) * A321189(n) for n >= 0 (first part), and items (1)-(4) of the
comment section: the determinant, the two recurrences with their initial values, (4a) for 0 <= k <= n and
(4b) as an identity of formal power series (the e.g.f. of row n is the series with coefficients A(n, k)/k!). -/
theorem main :
    (∀ n : ℕ, A n n = ((n : ℚ) + 1) * a n) ∧
    (∀ k n : ℕ, (Matrix.of fun i j : Fin (n + 1) => A (i : ℕ) (k + (j : ℕ))).det
        = (∏ i ∈ Finset.Icc 1 n, (i.factorial : ℚ)) ^ 2) ∧
    (∀ k : ℕ, A 0 k = 1 ∧ ∀ n : ℕ, 0 < n →
        A n k = 1 + (k : ℚ) * ∑ i ∈ Finset.range n, (n.choose i : ℚ) * A i k) ∧
    (∀ k n : ℕ, (n < 2 → A n k = ((k : ℚ) + 1) ^ n) ∧ (1 < n →
        A n k = ((k : ℚ) + 1) ^ n + (k : ℚ) * ∑ i ∈ Finset.range (n - 1),
          (n.choose i : ℚ) * A i k *
            (((k : ℚ) + 1) ^ (n - i) - ((k : ℚ) + 1) * (k : ℚ) ^ (n - 1 - i)))) ∧
    (∀ n k : ℕ, k ≤ n →
        B n k = ∑ i ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - i) * (k.choose i : ℚ) * A n i) ∧
    (∀ n : ℕ, PowerSeries.mk (fun k => A n k / (k.factorial : ℚ)) =
        PowerSeries.exp ℚ * ∑ k ∈ Finset.range (n + 1),
          PowerSeries.C (B n k / (k.factorial : ℚ)) * PowerSeries.X ^ k) := by
  sorry

end OMA.S_oeis_a369435
