import OMAStatements.S_mo_406611

import Mathlib.Tactic

/-!
# MathOverflow 406611: not triangular even up to a simultaneous permutation

Counterexample to the corrected statement: A = adjacency matrix of the 5-cycle. With T the adjacency matrix of the
complementary 5-cycle one has A * T = A + T, so (1 - A) * (1 - T) = 1; the inverse 1 - T vanishes on the edges of the
5-cycle, and the 2-cycle 0 -> 1 -> 0 of A excludes triangularity after any simultaneous permutation.
-/

namespace MO406611Corrected
open Matrix

-- Adjacency matrix of the 5-cycle 0 - 1 - 2 - 3 - 4 - 0.
def p19A : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 1, 0, 0, 1; 1, 0, 1, 0, 0; 0, 1, 0, 1, 0; 0, 0, 1, 0, 1; 1, 0, 0, 1, 0]

-- The inverse of 1 - p19A: the identity minus the adjacency matrix of the complementary 5-cycle (the pentagram).
def p19B : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, -1, -1, 0; 0, 1, 0, -1, -1; -1, 0, 1, 0, -1; -1, -1, 0, 1, 0; 0, -1, -1, 0, 1]

theorem p19_mul : (1 - p19A) * p19B = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [p19A, p19B, Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply]

theorem p19_nonneg : ∀ i j, 0 ≤ p19A i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [p19A]

theorem p19_diag : ∀ i, p19A i i = 0 := by
  intro i
  fin_cases i <;> simp [p19A]

theorem p19_det : (1 - p19A).det ≠ 0 := fun z => by
  simpa [z] using congrArg Matrix.det p19_mul

theorem p19_had : Matrix.hadamard (Matrix.transpose ((1 - p19A)⁻¹)) p19A = 0 := by
  rw [Matrix.inv_eq_right_inv p19_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [p19A, p19B]

-- The 2-cycle 0 -> 1 -> 0 survives every simultaneous permutation of rows and columns.
theorem p19_not_tri (σ : Equiv.Perm (Fin 5)) : ¬ (p19A.submatrix σ σ).IsUpperTriangular := by
  intro h
  have h01 : p19A 0 1 = 1 := by simp [p19A]
  have h10 : p19A 1 0 = 1 := by simp [p19A]
  rcases lt_trichotomy (σ.symm 0) (σ.symm 1) with hlt | heq | hgt
  · have h1 := h hlt
    simp [h10] at h1
  · exact absurd (σ.symm.injective heq) (by decide)
  · have h1 := h hgt
    simp [h01] at h1

end MO406611Corrected

open MO406611Corrected Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406611.main) := by
  intro h
  obtain ⟨σ, hσ⟩ := h 5 p19A p19_nonneg p19_diag p19_det p19_had
  exact p19_not_tri σ hσ
