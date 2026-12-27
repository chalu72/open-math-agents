import Mathlib

/-!
# Trivial Tate modules

Source: https://mathoverflow.net/questions/292341
Credit: @yhay81

For an abelian group `A` and a prime `p`, the question sets
`T_p(A) := Hom_ℤ(ℚ_p / ℤ_p, A)` and remarks: if `A` is finite, then `T_p(A)` is trivial, but the
converse is not true. It then asks for which abelian groups `T_p(A) = 0`.

The remark is stated here. `ℚ_p / ℤ_p` is the quotient of the additive group of `ℚ_[p]` by the
`p`-adic integers `PadicInt.subring p`, and `T_p(A)` is trivial when every additive group
homomorphism `ℚ_p / ℤ_p →+ A` is zero:

1. for every finite abelian group `A`, every homomorphism `ℚ_p / ℤ_p →+ A` is zero;
2. the converse fails: some infinite abelian group `A` has only the zero homomorphism
   `ℚ_p / ℤ_p →+ A`.

The question itself is stated as well, in two readings of the asker's guess ("the subgroup of
`p`-divisible elements is `p`-torsion free"):

3. `T_p(A) = 0` if and only if no `p`-divisible subgroup `H` of `A` (`pH = H`) has an element of
   order `p` (that is, the largest `p`-divisible subgroup is `p`-torsion-free);
4. the reading with "elements divisible by every power of `p`" is not a characterization: for some
   `A` with `T_p(A) = 0` a nonzero element of order `p` is divisible by every power of `p`.

Not stated here: the question about complexes, which the source also asks (a comment answers it
with derived completions).

Corrected statement, following issue 196368: the question of the source (for which abelian groups is
`T_p(A) = 0`?) and the asker's guess were not stated. `main` keeps the remark and adds the characterization
and the failure of the literal reading of the guess.
-/

namespace OMA.S_mo_292341

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      ((∀ (A : Type) [AddCommGroup A] [Finite A],
        ∀ f : (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) →+ A, f = 0) ∧
      ∃ (A : Type) (_ : AddCommGroup A), Infinite A ∧
        ∀ f : (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) →+ A, f = 0) ∧
      (∀ (A : Type) [AddCommGroup A],
        (∀ f : (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) →+ A, f = 0) ↔
          ∀ H : AddSubgroup A, (∀ h ∈ H, ∃ h' ∈ H, p • h' = h) →
            ∀ x ∈ H, p • x = 0 → x = 0) ∧
      ¬ (∀ (A : Type) [AddCommGroup A],
        (∀ f : (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) →+ A, f = 0) ↔
          ∀ x : A, (∀ n : ℕ, ∃ y : A, p ^ n • y = x) → p • x = 0 → x = 0) := by
  sorry

end OMA.S_mo_292341
