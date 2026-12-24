import Mathlib

/-!
# OEIS A329354: a(n) = Sum_{d|n} d*omega(d)

Source: https://oeis.org/A329354
Credit: @max-otc

Conjecture (Kotesovec): Sum_{k=1..n} a(k) ~ Pi^2*n^2*(log(log(n)) + M)/12, where M is Mertens's constant (A077761).
Conventions: offset 1, omega(d) is the number of distinct prime factors. M is characterized as the limit of
(Sum_{i<=k} 1/prime(i)) - log(log(prime(k))), with prime(i) = Nat.nth Nat.Prime (i-1); the statement is for every M with that limit property.

Corrected statement, following issue 293920: the conclusion is the second-order form
Sum_{k=1..n} a(k) - Pi^2*n^2*(log(log(n)) + M)/12 = o(n^2), in place of the asymptotic equivalence, which does not
depend on the constant M at all (log(log(n)) + C ~ log(log(n)) for every C). Nothing else is changed. In this form
the statement is true, and it is false for every other constant in place of M; see the proof file.
-/

namespace OMA.S_oeis_a329354

/-- a(n) = Sum_{d|n} d * omega(d). -/
def a (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d * d.primeFactors.card

theorem main : ∀ M : ℝ,
    Filter.Tendsto (fun k : ℕ => (∑ i ∈ Finset.range (k + 1), (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ))
        - Real.log (Real.log (Nat.nth Nat.Prime k : ℝ))) Filter.atTop (nhds M) →
    Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (a k : ℝ))
        - Real.pi ^ 2 * (n : ℝ) ^ 2 * (Real.log (Real.log (n : ℝ)) + M) / 12)
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

end OMA.S_oeis_a329354
