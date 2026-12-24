import Mathlib

/-! MathOverflow 503465. The second summand is the posted I ⊗ ρ(G ∖ H);
the dual representation in the last summand is inverse transpose. For a
complex representation of a finite group the standard character
inner-product criterion for irreducibility is ⟨χ,χ⟩ = 1.

Corrected statement, following issue 185564: the second summand of `total` is now I ⊗ ρ*(G ∖ H), with the
dual representation ρ*(g) = ρ(g⁻¹)ᵀ as in the last summand, instead of the posted I ⊗ ρ(G ∖ H), which is not
basis-invariant; so the first sentence above no longer applies. `characterNorm` and `main` are unchanged as
text. The corrected statement is true; see the proof file.
-/
namespace OMA.S_mo_503465

def total {G ι R : Type} [Fintype ι] [DecidableEq ι] [Semiring R] [Group G]
    (S : Finset G) (r : G → Matrix ι ι R) : Matrix (ι × ι) (ι × ι) R :=
  let A := ∑ g ∈ S, r g
  Matrix.kronecker A (1 : Matrix ι ι R) +
    Matrix.kronecker (1 : Matrix ι ι R) (∑ g ∈ S, (r g⁻¹).transpose) +
    ∑ g ∈ S, Matrix.kronecker (r g) (r g⁻¹).transpose

def characterNorm {G ι R : Type} [Fintype G] [Group G] [Fintype ι] [Semiring R]
    (r : G → Matrix ι ι R) : R :=
  ∑ g, (r g).trace * (r g⁻¹).trace

theorem main : ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G)
    [DecidablePred (fun g => g ∈ H)] (d : ℕ) (r : G →* Matrix (Fin d) (Fin d) ℂ),
    (∃ u v : G, u*v ≠ v*u) → ¬ H.Normal → 1 < d →
    (∀ g i j, r g⁻¹ j i = star (r g i j)) →
    characterNorm r = (Fintype.card G : ℂ) →
    let S := Finset.univ.filter fun g => g ∉ H
    (∀ z : ℂ, (∑ g ∈ S, r g) ≠ z • (1 : Matrix (Fin d) (Fin d) ℂ)) →
    ∃ (eigenvalue : ℂ) (v : Fin d × Fin d → ℂ), v ≠ 0 ∧ (total S r).mulVec v = eigenvalue • v ∧
      ∀ q : ℚ, eigenvalue ≠ (q : ℂ) := by sorry

end OMA.S_mo_503465

