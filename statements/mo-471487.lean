import Mathlib

open scoped BigOperators
open Matrix

namespace OMA.S_mo_471487

/-- The contribution associated to one of the positive semidefinite matrices.

Supplemented statement, following issue 238608: the statement gave neither the supremum nor a maximizer. `main` keeps
the earlier claim and adds the existence of a maximizer and the value of the maximum as the minimum of a dual
objective, the formula given in a comment there (with the square roots removed by a substitution).
-/
noncomputable def term {n : ℕ} (z : Matrix (Fin n) Unit ℝ)
    (P X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (zᴴ * (X * (P * X + 1)⁻¹) * z) () ()

/-- An affine semidefinite constraint on the matrix variable and one auxiliary variable. -/
noncomputable def constraint {n : ℕ} (z : Matrix (Fin n) Unit ℝ)
    (B X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks (B * X * Bᴴ + 1) (B * X * z) ((B * X * z)ᴴ)
    (zᴴ * X * z - Matrix.diagonal (fun _ : Unit => t))

/-- The original feasible set consists of trace-one positive semidefinite matrices. -/
def domain {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧ X.trace = 1

/-- Dual objective: `∑ wᵢᵀ Pᵢ wᵢ + λ_max (∑ (z - Pᵢ wᵢ)(z - Pᵢ wᵢ)ᵀ)`, the top eigenvalue written as the
supremum of the quadratic form over unit vectors. With `yᵢ = Pᵢ^{1/2} wᵢ` this is
`∑ ‖yᵢ‖² + λ_max (∑ rᵢ rᵢᵀ)`, `rᵢ = z - Pᵢ^{1/2} yᵢ`. -/
noncomputable def dualVal {n N : ℕ} (z : Matrix (Fin n) Unit ℝ)
    (P : Fin N → Matrix (Fin n) (Fin n) ℝ) (w : Fin N → Matrix (Fin n) Unit ℝ) : ℝ :=
  (∑ i, ((w i)ᴴ * P i * w i) () ()) +
    sSup {s : ℝ | ∃ u : Matrix (Fin n) Unit ℝ, (uᴴ * u) () () = 1 ∧
      s = ∑ i, (((z - P i * w i)ᴴ * u) () ()) ^ 2}

/-- The semidefinite program preserves the objective hypograph and the entire set of maximizers.

Added (second part of `main`): the value of the maximum. For `n ≥ 1` a maximizer `X` over the trace-one
positive semidefinite matrices exists, and the maximum equals the minimum of the dual objective `dualVal`
over all `w` (strong duality, the minimum is attained). -/
theorem main : (∀ (n N : ℕ) (z : Matrix (Fin n) Unit ℝ)
    (P : Fin N → Matrix (Fin n) (Fin n) ℝ), (∀ i, (P i).PosSemidef) →
    ∃ B : Fin N → Matrix (Fin n) (Fin n) ℝ,
      (∀ i, P i = (B i)ᴴ * B i) ∧
      (∀ X, X.PosSemidef → ∀ i, IsUnit (P i * X + 1)) ∧
      (∀ X (t : Fin N → ℝ), X.PosSemidef →
        ((∀ i, (constraint z (B i) X (t i)).PosSemidef) ↔
        (∀ i, t i ≤ term z (P i) X))) ∧
      (∀ X, domain X → ∀ v : ℝ,
        (∃ t : Fin N → ℝ,
          (∀ i, (constraint z (B i) X (t i)).PosSemidef) ∧ v ≤ ∑ i, t i) ↔
        v ≤ ∑ i, term z (P i) X) ∧
      (∀ X,
        (domain X ∧ ∀ Y, domain Y → (∑ i, term z (P i) Y) ≤ ∑ i, term z (P i) X) ↔
        (∃ t : Fin N → ℝ, domain X ∧
          (∀ i, (constraint z (B i) X (t i)).PosSemidef) ∧
          ∀ Y (s : Fin N → ℝ), domain Y → (∀ i, (constraint z (B i) Y (s i)).PosSemidef) →
            (∑ i, s i) ≤ ∑ i, t i))) ∧
    (∀ (n N : ℕ) (z : Matrix (Fin n) Unit ℝ) (P : Fin N → Matrix (Fin n) (Fin n) ℝ),
      1 ≤ n → (∀ i, (P i).PosSemidef) →
      ∃ X, domain X ∧ (∀ Y, domain Y → (∑ i, term z (P i) Y) ≤ ∑ i, term z (P i) X) ∧
        IsLeast (Set.range (dualVal z P)) (∑ i, term z (P i) X)) := by
  sorry

end OMA.S_mo_471487
