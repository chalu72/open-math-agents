import Mathlib

/-!
# Infinite direct products and derived subgroups

Source: https://mathoverflow.net/questions/35397
Credit: @Aryan-Poonacha

The question proposes the uniformly bounded commutator characterization and
asks: Is this characterization correct? The answer is yes. Membership in the
pointwise c-th power means an ordered product of c commutators; padding with
identity commutators makes this equivalent to at most c. I leave out the
conditions for the two extremes.

Added (second part of `main`): question (3) of the source, a family of perfect groups indexed by ℕ whose
unrestricted direct product is not perfect. No answer had been accepted on 2026-11-29 UTC. A reply
expresses belief in the characterization. This submission gives its own
answer and proof independently of that reply.

Supplemented statement, following issue 353353: question (3) of the source (perfect groups with a non-perfect
unrestricted product) was left out. `main` keeps the characterization and adds the existence of such a family.
-/

namespace OMA.S_mo_35397

open scoped Pointwise

theorem main :
    (∀ {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
      (x : (i : ι) → G i),
      x ∈ commutator ((i : ι) → G i) ↔
        ∃ c : ℕ, ∀ i, x i ∈ (commutatorSet (G i)) ^ c) ∧
    (∃ (G : ℕ → Type) (_ : ∀ i, Group (G i)),
      (∀ i, commutator (G i) = ⊤) ∧ commutator ((i : ℕ) → G i) ≠ ⊤) := by
  sorry

end OMA.S_mo_35397
