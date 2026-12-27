import Mathlib

/-!
# OEIS A123725

Numerators of fractional partial quotients appearing in a continued fraction
for `∑_{n ≥ 0} x^(2^n - 1) / (n + 1)^s`.

Conjecture (comments of the entry): the continued fraction pattern continues for all s.

Corrected statement, following issues 164054 and 115160: the original `main` was the tautology `a n = a n`. The
entry's content is the conjecture that the continued fraction
[1; f(1)^s/x, -f(2)^s/x, ..., f(n)^s (-1)^e(n)/x, ...], f(n) = |a(n)| / A123726(n), has as its convergent of index
2^n - 1 the partial sum Sum_{k=0..n} x^(2^k-1)/(k+1)^s, for all s. The sequence `a` is now defined for all n by
the formula of the entry (the proof file shows that it has the 20 values listed before), and `main` states the
conjecture. The statement is true; see the proof file.
-/

namespace OMA.S_oeis_a123725

/-- `b n` is A007814(n): the exponent of the highest power of 2 dividing `n`. -/
def b (n : ℕ) : ℕ := padicValNat 2 n

/-- `e n` is A073089(n + 1) for `n ≥ 1`, after the PARI program quoted in the entry: with
`v = 2 ^ b n` the value is 1 exactly when the truth values of `bitand(n, 2 * v) = 0` and of
`v` being odd differ, that is, when the binary digit of `n` just above its lowest nonzero
digit equals the last binary digit of `n`. -/
def e (n : ℕ) : ℕ := if n / 2 ^ (b n + 1) % 2 = n % 2 then 1 else 0

/-- The sequence A123725, by the formula of the entry:
`a(n) = (A007814(n) + 2) * (-1)^A073089(n+1)` for `n ≥ 1`, and `a(0) = 1`. -/
def a (n : ℕ) : ℤ := if n = 0 then 1 else ((b n : ℤ) + 2) * (-1) ^ e n

/-- The denominators A123726(n) = (A007814(n) + 1)^2. -/
def d (n : ℕ) : ℕ := (b n + 1) ^ 2

/-- The `n`-th partial quotient (`n ≥ 1`) of the continued fraction of the entry,
`f(n)^s * (-1)^e(n) / x` with `f(n) = |a(n)| / A123726(n) = (b(n) + 2) / (b(n) + 1)^2`. -/
noncomputable def pq (s x : ℝ) (n : ℕ) : ℝ := (-1) ^ e n * (|(a n : ℝ)| / (d n : ℝ)) ^ s / x

/-- Numerator of the `m`-th convergent of the continued fraction `[1; q 1, q 2, q 3, ...]`
(the usual recurrence `p_m = q_m * p_(m-1) + p_(m-2)` with `p_0 = 1`, `p_(-1) = 1`). -/
noncomputable def num (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => q 1 + 1
  | m + 2 => q (m + 2) * num q (m + 1) + num q m

/-- Denominator of the `m`-th convergent of the continued fraction `[1; q 1, q 2, q 3, ...]`
(the usual recurrence `q_m * r_(m-1) + r_(m-2)` with `r_0 = 1`, `r_(-1) = 0`). -/
noncomputable def den (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => q 1
  | m + 2 => q (m + 2) * den q (m + 1) + den q m

/-- The conjecture of the entry: for every real `s` and every nonzero real `x`, the convergent of index
`2 ^ n - 1` of the continued fraction `[1; pq s x 1, pq s x 2, ...]` has nonzero denominator and equals
`∑_{k ≤ n} x ^ (2 ^ k - 1) / (k + 1) ^ s`. -/
theorem main : ∀ (s x : ℝ), x ≠ 0 → ∀ n : ℕ,
    den (pq s x) (2 ^ n - 1) ≠ 0 ∧
    num (pq s x) (2 ^ n - 1) / den (pq s x) (2 ^ n - 1) =
      ∑ k ∈ Finset.range (n + 1), x ^ (2 ^ k - 1) / ((k : ℝ) + 1) ^ s := by
  sorry

end OMA.S_oeis_a123725
