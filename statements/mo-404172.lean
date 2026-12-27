import Mathlib

/-!
# What does this exponential sum evaluate to?

Source: https://mathoverflow.net/questions/404172
Credit: @marcusbuffett

Corrected statement, following issue 208101: `main` now gives what the question asks for, the condition for the
sum S to be nonzero and its value: with g = (k', q), S = 0 unless (k'/g, q) = 1, and then
S = μ(k'/g) e(h l' a₀ / k') for a₀ ≡ 0 mod k'/g, a₀ ≡ b mod g. The sum runs over the residues a mod k' coprime to
k' with a ≡ b mod g, and the hypothesis is (h l', k') = 1. The definitions `root`, `exponents`, `phasePolynomial`
and `phaseRemainder` are no longer used by `main`.
-/

namespace OMA.S_mo_404172

open scoped BigOperators

open Polynomial

noncomputable def root (k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))

def exponents (k q b : ℕ) : Finset ℕ :=
  (Finset.Icc 1 k).filter fun a => a.Coprime k ∧ a % q = b % q

noncomputable def phasePolynomial (h l k q b : ℕ) : ℚ[X] :=
  ∑ a ∈ exponents k q b, X ^ (h * l * a)

noncomputable def phaseRemainder (h l k q b : ℕ) : ℚ[X] :=
  (phasePolynomial h l k q b) %ₘ (cyclotomic k ℚ)

theorem main : ∀ (h k l q b : ℕ), 0 < k → 0 < l → 0 < q → b.Coprime q →
    let k' := k / k.gcd l
    let l' := l / k.gcd l
    (h * l').Coprime k' →
    let g := k'.gcd q
    let S := ∑ a ∈ (Finset.Icc 1 k').filter (fun a => a.Coprime k' ∧ a % g = b % g),
      Complex.exp (2 * Real.pi * Complex.I * (h * l' * a : ℕ) / (k' : ℂ))
    ((k' / g).gcd q ≠ 1 → S = 0) ∧
    ((k' / g).gcd q = 1 → ∀ a₀ : ℕ, a₀ % (k' / g) = 0 → a₀ % g = b % g →
      S = (ArithmeticFunction.moebius (k' / g) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (h * l' * a₀ : ℕ) / (k' : ℂ))) := by
  sorry

end OMA.S_mo_404172
