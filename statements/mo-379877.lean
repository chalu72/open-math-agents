import Mathlib

/-!
# Ratios of primes in a root set

For primes p and q, the nonzero polynomial qX²-pX has coefficients in
±primes or zero and vanishes at p/q. Thus the set P in the question contains
every ratio of two primes. The polynomial is explicitly nonzero, so this
observation remains valid even if the zero polynomial is excluded.

Source: https://mathoverflow.net/questions/379877
Formalization: AI-generated with Codex, submitted by @Genbox.

Corrected statement, following issue 381538: the root set is defined with nonzero polynomials (`InP`), and
`main` also says that it is closed neither under multiplication nor under addition, which is what the question
asks. The first conjunct is the previous `main`, unchanged.
-/

namespace OMA.S_mo_379877

def allowed (a : ℤ) : Prop := a = 0 ∨ ∃ p : ℕ, p.Prime ∧ (a = p ∨ a = -(p : ℤ))

/-- The root set of the question: roots of nonzero polynomials whose coefficients are 0 or ± a prime. -/
def InP (z : ℂ) : Prop :=
  ∃ f : Polynomial ℤ, f ≠ 0 ∧ (∀ i, allowed (f.coeff i)) ∧ Polynomial.aeval z f = 0

theorem main : (∀ p q : ℕ, p.Prime → q.Prime → ∃ a b : ℤ,
    allowed a ∧ allowed b ∧ b ≠ 0 ∧
    (a : ℂ) * ((p : ℂ) / q) + (b : ℂ) * ((p : ℂ) / q) ^ 2 = 0) ∧
    (∃ x y : ℂ, InP x ∧ InP y ∧ ¬ InP (x * y)) ∧ (∃ x y : ℂ, InP x ∧ InP y ∧ ¬ InP (x + y)) := by sorry

end OMA.S_mo_379877