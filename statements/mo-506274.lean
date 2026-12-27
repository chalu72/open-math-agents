import Mathlib

/-!
# Behavior of univariate polynomial rings over fields modulo powers of irreducible polynomials

Source: https://mathoverflow.net/questions/506274
Credit: @bry789123-star

For a field `k`, irreducible polynomials `P₁, P₂ ∈ k[x]` and an integer `n > 1`, the post states
that the implication 1. ⇒ 2. holds in general: if `k[x]/(P₁^n)` and `k[x]/(P₂^n)` are isomorphic
as rings, then `k[x]/(P₁)` and `k[x]/(P₂)` are isomorphic as rings. That implication is the first part of `main`.
The post's actual question (whether the converse 2. ⇒ 1. can fail) is the second part: the converse always holds.

Corrected statement, following issue 199039: the converse 2. ⇒ 1., which is what the post asks about, is added
as a second conjunct (for every n, including n = 0 and n = 1, where it is trivial). The first conjunct is the
previous `main`, unchanged. The statement is true; see the proof file.
-/

namespace OMA.S_mo_506274

open Polynomial

theorem main : (∀ (k : Type) [Field k] (P₁ P₂ : k[X]) (n : ℕ),
    Irreducible P₁ → Irreducible P₂ → 1 < n →
    Nonempty ((k[X] ⧸ Ideal.span {P₁ ^ n}) ≃+* (k[X] ⧸ Ideal.span {P₂ ^ n})) →
    Nonempty ((k[X] ⧸ Ideal.span {P₁}) ≃+* (k[X] ⧸ Ideal.span {P₂}))) ∧
    ∀ (k : Type) [Field k] (P₁ P₂ : k[X]) (n : ℕ), Irreducible P₁ → Irreducible P₂ →
      Nonempty ((k[X] ⧸ Ideal.span {P₁}) ≃+* (k[X] ⧸ Ideal.span {P₂})) →
      Nonempty ((k[X] ⧸ Ideal.span {P₁ ^ n}) ≃+* (k[X] ⧸ Ideal.span {P₂ ^ n})) := by
  sorry

end OMA.S_mo_506274
