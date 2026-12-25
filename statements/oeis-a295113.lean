import Mathlib

/-!
# OEIS A295113: integrality and a congruence at primes

Source: https://oeis.org/A295113

Credit: @max-otc

Claim: a(n) = (1/n) * Sum_{k=0..n-1} (8k+9) * A295112(k)^2 is an integer for all n ≥ 1.
Moreover, for every odd prime p, a(p) ≡ 24 + 10*Leg(-1,p) - 18*Leg(3,p) - 9*Leg(p,3) (mod p).
Conventions: offset 1, computed in ℚ. A295112(n) = Sum_{k=0..n} C(n,2k)*C(2k,k)/(2k-1).
Legendre symbols are written as jacobiSym, which agrees with them for odd prime bottoms (p and 3).
Not stated here: the observation Sum_{k<p} A295112(k)^2 ≡ 2 (mod p) for primes p > 3.

Corrected statement, following issue 115223: the congruence is modulo p, not modulo p^2 (the entry's
"(mod p^2)" is a misprint; modulo p^2 the congruence already fails at p = 3, where a(3) = 17 against 14).
Everything else is unchanged. The corrected statement is true; see the proof file.
-/

namespace OMA.S_oeis_a295113

/-- A295112(n) = Sum_{k=0..n} binomial(n,2k)*binomial(2k,k)/(2k-1), in ℚ. -/
def A295112 (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    (Nat.choose n (2 * k) : ℚ) * (Nat.choose (2 * k) k : ℚ) / (2 * (k : ℚ) - 1)

/-- A295113(n) = (1/n) * Sum_{k=0..n-1} (8k+9) * A295112(k)^2, in ℚ. -/
def a (n : ℕ) : ℚ :=
  (1 / (n : ℚ)) * ∑ k ∈ Finset.range n, (8 * (k : ℚ) + 9) * (A295112 k) ^ 2

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, a n = (z : ℚ)) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ z : ℤ, a p = (z : ℚ) ∧
        z ≡ 24 + 10 * jacobiSym (-1) p - 18 * jacobiSym 3 p - 9 * jacobiSym (p : ℤ) 3
          [ZMOD (p : ℤ)]) := by
  sorry

end OMA.S_oeis_a295113
