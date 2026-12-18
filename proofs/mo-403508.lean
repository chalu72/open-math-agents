import OMAStatements.S_mo_403508

import Mathlib

/-!
# MathOverflow 403508: the mixed-bracket term of the Koszul differential is the trace on the complement

For an alternating top form v on R and an endomorphism T of R, the sum over j of v with x_j replaced by T x_j
equals trace(T) * v(x); here T is the R-component of the bracket with a k.
-/

namespace MO403508Corrected
open OMA.S_mo_403508

theorem p140_mat {n : ℕ} (X A : Matrix (Fin n) (Fin n) ℝ) :
    ∑ j, (X.updateCol j (A.mulVec fun i => X i j)).det = A.trace * X.det := by
  have h : ∀ j, (X.updateCol j (A.mulVec fun i => X i j)).det = (X.adjugate * (A * X)) j j := by
    intro j
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc]
    rfl
  rw [Finset.sum_congr rfl (fun j _ => h j)]
  change Matrix.trace (X.adjugate * (A * X)) = _
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, mul_comm]

theorem p140_lin {R : Type} [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R] (n : ℕ)
    (hn : Module.finrank ℝ R = n) (v : R [⋀^Fin n]→ₗ[ℝ] ℝ) (T : R →ₗ[ℝ] R) (x : Fin n → R) :
    ∑ j, v (Function.update x j (T (x j))) = LinearMap.trace ℝ R T * v x := by
  classical
  let β : Module.Basis (Fin n) ℝ R := Module.finBasisOfFinrankEq ℝ R hn
  have hcol : ∀ j, ⇑(β.repr (T (x j))) = (LinearMap.toMatrix β β T).mulVec fun i => β.toMatrix x i j := by
    intro j
    rw [← LinearMap.toMatrix_mulVec_repr β β T (x j)]
    rfl
  rw [v.eq_smul_basis_det β]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, Module.Basis.det_apply,
    Module.Basis.toMatrix_update, hcol, p140_mat, LinearMap.trace_eq_matrix_trace ℝ β]
  ring

end MO403508Corrected

open OMA.S_mo_403508 MO403508Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_403508.main := by
  intro G K R _ _ _ _ _ _ _ _ _ a b e _ _ n hn v k x
  have hT : ∀ r, (LinearMap.snd ℝ K R ∘ₗ (e : G →ₗ[ℝ] K × R) ∘ₗ LieAlgebra.ad ℝ G (a k) ∘ₗ
      (b : R →ₗ[ℝ] G)) r = (e ⁅a k, b r⁆).2 := fun r => rfl
  rw [neg_mul, neg_inj, ← p140_lin n hn v _ x]
  simp only [hT]
