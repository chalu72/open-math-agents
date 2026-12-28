import Mathlib

/-!
# Runs of three equal quadratic characters in finite fields

For the quadratic character `χ` of a finite field `F` of odd characteristic the question asks for
a result of the form: if `|F| > N` (explicit small `N`) then there is `x ∈ F` with
`χ(x - 1) = χ(x) = χ(x + 1)`.

This statement has three parts. For prime fields `F = ℤ/p`, `p ≥ 3`: a point `x` with
`χ(x-1) = χ(x) = χ(x+1)` exists exactly when `p ≥ 11` (so `N = 7` works for prime fields and is
sharp). For every finite field of odd characteristic with more than 9 elements such a point exists
(with Mathlib's `quadraticChar`). And `N = 9` is sharp: some field with 9 elements has no such point. Here `chi p a` is the quadratic character of `ℤ/p` computed
directly from the definition (`0` if `p ∣ a`, `1` if `a` is a nonzero square mod `p`, `-1`
otherwise).

Source: https://mathoverflow.net/questions/406597

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Corrected statement, following issue 122105: `main` covered only primes up to 150. It now covers every prime
field, every finite field of odd characteristic with more than 9 elements, and the sharpness of 9.
-/

namespace OMA.S_mo_406597

/-- The quadratic character of `ℤ/p` evaluated at the residue of `a`. -/
def chi (p a : ℕ) : ℤ :=
  if a % p = 0 then 0 else if ∃ x ∈ Finset.range p, x * x % p = a % p then 1 else -1

theorem main :
    (∀ p : ℕ, p.Prime → 3 ≤ p →
      ((∃ x : ℕ, x < p ∧ chi p (x + p - 1) = chi p x ∧ chi p x = chi p (x + 1)) ↔ 11 ≤ p)) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 → 9 < Fintype.card F →
      ∃ x : F, quadraticChar F (x - 1) = quadraticChar F x ∧
        quadraticChar F x = quadraticChar F (x + 1)) ∧
    (∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F), ringChar F ≠ 2 ∧
      Fintype.card F = 9 ∧ ¬ ∃ x : F, quadraticChar F (x - 1) = quadraticChar F x ∧
        quadraticChar F x = quadraticChar F (x + 1)) := by sorry

end OMA.S_mo_406597
