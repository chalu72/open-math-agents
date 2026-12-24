import Mathlib

/-! Catalog of integral symmetric matrices.
Source: https://mathoverflow.net/questions/478245
The asserted finiteness of a catalog at every fixed size and determinant,
even when restricted to matrices with even diagonal.

Corrected statement, following issue 223400: the hypothesis `d ≠ 0` is added (the question is about Gram
matrices of lattices; for d = 0 finiteness fails trivially). Positive-definiteness is not added. Nothing else
is changed. The corrected statement is true; see the proof file.
-/
namespace OMA.S_mo_478245

def Congruent {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℤ) : Prop :=
  ∃ U : (Matrix (Fin k) (Fin k) ℤ)ˣ,
    A = (U : Matrix (Fin k) (Fin k) ℤ) * B * (U : Matrix (Fin k) (Fin k) ℤ).transpose

/-- Finiteness assertion from Catalog of integral symmetric matrices,
https://mathoverflow.net/questions/478245. -/
theorem main : ∀ (k : ℕ) (d : ℤ), d ≠ 0 →
    ∃ C : Finset (Matrix (Fin k) (Fin k) ℤ),
      ∀ A : Matrix (Fin k) (Fin k) ℤ,
        A.IsSymm → (∀ i, Even (A i i)) → A.det = d →
        ∃ B ∈ C, Congruent A B := by
  sorry
end OMA.S_mo_478245
