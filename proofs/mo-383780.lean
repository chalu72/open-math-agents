import OMAStatements.S_mo_383780

import Mathlib

/-!
# MathOverflow 383780: the implicit midpoint (Cayley) step preserves the unitary and symplectic structure

For A skew-Hermitian and Hamiltonian, 1 - A is invertible and (1 + A)(1 - A)⁻¹ preserves both forms.
-/

namespace MO383780Corrected
open OMA.S_mo_383780

open scoped ComplexOrder in
theorem p132_isUnit_one_sub {N : ℕ} (A : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) (hA : A.conjTranspose = -A) :
    IsUnit (1 - A) := by
  have h1 : (1 - A).conjTranspose * (1 - A) = 1 + A.conjTranspose * A := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA]
    noncomm_ring
  have hpd : (1 + A.conjTranspose * A).PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self A)
  have hu : IsUnit ((1 - A).conjTranspose * (1 - A)) := h1 ▸ hpd.isUnit
  rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
  rw [Matrix.det_mul] at hu
  exact isUnit_of_mul_isUnit_right hu

theorem p132_conj_ofReal (r : ℝ) : star ((r : ℂ)) = (r : ℂ) := Complex.conj_ofReal r

end MO383780Corrected

open OMA.S_mo_383780 MO383780Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_383780.main := by
  intro N H _ hH t h ht hh U A Y V
  obtain ⟨hK1, hK2⟩ := hH (t + h / 2) (by linarith)
  have hAdef : A = (↑(h / 2) : ℂ) • H (t + h / 2) := rfl
  have hYdef : Y = (1 - A)⁻¹ * U := rfl
  have hVdef : V = (1 + A) * Y := rfl
  clear_value V Y A
  have hAc : A.conjTranspose = -A := by
    rw [hAdef, Matrix.conjTranspose_smul, hK1, p132_conj_ofReal, smul_neg]
  have hKJ : (H (t + h / 2)).transpose * J N = -(J N * H (t + h / 2)) :=
    eq_neg_of_add_eq_zero_left hK2
  have hAJ : A.transpose * J N = -(J N * A) := by
    rw [hAdef, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hKJ, smul_neg]
  have hB : IsUnit (1 - A) := p132_isUnit_one_sub A hAc
  have hBd : IsUnit (1 - A).det := (Matrix.isUnit_iff_isUnit_det _).mp hB
  have hinvl : (1 - A)⁻¹ * (1 - A) = 1 := Matrix.nonsing_inv_mul _ hBd
  have hBY : (1 - A) * Y = U := by
    rw [hYdef, ← mul_assoc, Matrix.mul_nonsing_inv _ hBd, one_mul]
  have hY : Y = U + A * Y := by
    have e : Y - A * Y = U := by rw [← hBY, sub_mul, one_mul]
    rw [← e, sub_add_cancel]
  have l1 : (1 + A).transpose * J N = J N * (1 - A) := by
    rw [Matrix.transpose_add, Matrix.transpose_one, add_mul, hAJ, one_mul, mul_sub, mul_one,
      sub_eq_add_neg]
  have l2 : (1 - A).transpose * J N = J N * (1 + A) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, hAJ, one_mul, mul_add, mul_one,
      sub_neg_eq_add]
  have c1 : (1 + A).conjTranspose = 1 - A := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hAc, ← sub_eq_add_neg]
  have c2 : (1 - A).conjTranspose = 1 + A := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hAc, sub_neg_eq_add]
  refine ⟨hB, ⟨Y, hY, fun W hW => ?_⟩, hY, ?_, ?_, ?_⟩
  · have e : (1 - A) * W = U := by
      rw [sub_mul, one_mul]
      nth_rw 1 [hW]
      rw [add_sub_cancel_right]
    rw [hYdef, ← e, ← mul_assoc, hinvl, one_mul]
  · have e : (↑h : ℂ) • (H (t + h / 2) * Y) = A * Y + A * Y := by
      rw [hAdef, Matrix.smul_mul, ← add_smul]
      congr 1
      push_cast
      ring
    rw [e, hVdef, add_mul, one_mul, ← add_assoc, ← hY]
  · rw [← hBY, hVdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, c1, c2]
    noncomm_ring
  · rw [← hBY, hVdef]
    calc ((1 + A) * Y).transpose * J N * ((1 + A) * Y)
        = Y.transpose * ((1 + A).transpose * J N) * (1 + A) * Y := by
          rw [Matrix.transpose_mul]; simp only [mul_assoc]
      _ = Y.transpose * (J N * (1 - A)) * (1 + A) * Y := by rw [l1]
      _ = Y.transpose * (J N * (1 + A)) * (1 - A) * Y := by noncomm_ring
      _ = Y.transpose * ((1 - A).transpose * J N) * (1 - A) * Y := by rw [l2]
      _ = ((1 - A) * Y).transpose * J N * ((1 - A) * Y) := by
          rw [Matrix.transpose_mul]; simp only [mul_assoc]
