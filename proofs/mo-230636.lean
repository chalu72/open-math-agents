import OMAStatements.S_mo_230636

import Mathlib

/-!
# MathOverflow 230636: the block inclusion SO(p,q) → SO(p+r,q+s) is well defined

Block determinant and block multiplication.
-/

namespace MO230636Corrected
open OMA.S_mo_230636



end MO230636Corrected

open OMA.S_mo_230636 MO230636Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_230636.main := by
  intro p q r s A _
  obtain ⟨M, hdet, hform⟩ := A
  change (Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks M 0 0 1) :
      Matrix (Fin r ⊕ (Idx p q ⊕ Fin s)) (Fin r ⊕ (Idx p q ⊕ Fin s)) ℝ).det = 1 ∧
    (Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks M 0 0 1) :
      Matrix (Fin r ⊕ (Idx p q ⊕ Fin s)) (Fin r ⊕ (Idx p q ⊕ Fin s)) ℝ).transpose *
      Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks (form p q) 0 0 (-1)) *
      Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks M 0 0 1) =
      Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks (form p q) 0 0 (-1))
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, hdet, Matrix.det_one]
    norm_num
  · simp only [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.mul_neg, neg_zero, hform]
