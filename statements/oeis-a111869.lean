import Mathlib

/-!
# OEIS A111869: least k with n² ∣ C(2k, k)

Source: https://oeis.org/A111869
`a n` is the least `k` such that `binom(2k, k)` is divisible by `n²`. Conjecture 1:
`a(n) = (n² - 1)/2 + 1` for odd primes `n`.
Conjecture 2: with `q` the largest prime factor of `n` and `e` its multiplicity, `a(n) ≥ (q^(2e) - 1)/2 + 1`
for `n ≠ 2` (stated without division as `q^(2e) + 1 ≤ 2 a(n)`). Conjecture 3: `a(2^k) = 4^k - 1` for `k ≥ 1`.

-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

Corrected statement, following issue 338419: Conjectures 2 and 3 of the entry were not part of the statement.
`main` keeps Conjecture 1 and adds Conjectures 2 and 3.
-/

namespace OMA.S_oeis_a111869

/-- A111869. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k | 1 ≤ k ∧ n ^ 2 ∣ (2 * k).choose k}

theorem main :
    (∀ p : ℕ, p.Prime → p ≠ 2 → a p = (p ^ 2 - 1) / 2 + 1) ∧
    (∀ n q : ℕ, n ≠ 0 → n ≠ 2 → q.Prime → q ∣ n → (∀ r : ℕ, r.Prime → r ∣ n → r ≤ q) →
      q ^ (2 * n.factorization q) + 1 ≤ 2 * a n) ∧
    (∀ k : ℕ, 1 ≤ k → a (2 ^ k) = 4 ^ k - 1) := by
  sorry

end OMA.S_oeis_a111869
