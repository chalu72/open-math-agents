import OMAStatements.S_mo_381322

import Mathlib

/-!
# MathOverflow 381322: over an algebraically closed field every element of sp_4(F) is Sp(4,F)-conjugate to block upper triangular form

An eigenvector is moved to the first basis vector by an explicit symplectic matrix; the remaining 2 x 2 obstruction is
removed by a second explicit symplectic matrix built from a square root. No assumption on the characteristic.
-/

namespace MO381322Corrected
open OMA.S_mo_381322 Matrix

/-- The standard symplectic form on `Fin 2 ⊕ Fin 2`. -/
def p83J (F : Type) [Field F] : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- `P` is symplectic. -/
def p83Sp {F : Type} [Field F] (P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) : Prop :=
  Matrix.transpose P * p83J F * P = p83J F

/-- `M` lies in the symplectic Lie algebra. -/
def p83Ham {F : Type} [Field F] (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) : Prop :=
  Matrix.transpose M * p83J F + p83J F * M = 0

/-- The explicit inverse of a symplectic matrix. -/
def p83inv {F : Type} [Field F] (P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F :=
  -(p83J F) * Matrix.transpose P * p83J F

theorem p83J_mul_J (F : Type) [Field F] : p83J F * p83J F = -1 := by
  unfold p83J
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
  simp

theorem p83J_transpose (F : Type) [Field F] : Matrix.transpose (p83J F) = -p83J F := by
  unfold p83J
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  simp

theorem p83Sp_mul {F : Type} [Field F] {P Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F}
    (hP : p83Sp P) (hQ : p83Sp Q) : p83Sp (P * Q) := by
  unfold p83Sp at *
  rw [Matrix.transpose_mul]
  calc Matrix.transpose Q * Matrix.transpose P * p83J F * (P * Q)
      = Matrix.transpose Q * (Matrix.transpose P * p83J F * P) * Q := by
        simp only [Matrix.mul_assoc]
    _ = p83J F := by rw [hP, hQ]

theorem p83inv_mul {F : Type} [Field F] {P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F}
    (hP : p83Sp P) : p83inv P * P = 1 := by
  unfold p83inv
  unfold p83Sp at hP
  calc -(p83J F) * Matrix.transpose P * p83J F * P
      = -(p83J F) * (Matrix.transpose P * p83J F * P) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hP, Matrix.neg_mul, p83J_mul_J, neg_neg]

theorem p83mul_inv {F : Type} [Field F] {P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F}
    (hP : p83Sp P) : P * p83inv P = 1 :=
  _root_.mul_eq_one_comm.mp (p83inv_mul hP)

theorem p83Sp_inv {F : Type} [Field F] {P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F}
    (hP : p83Sp P) : p83Sp (p83inv P) := by
  have h1 := p83mul_inv hP
  unfold p83Sp at *
  calc Matrix.transpose (p83inv P) * p83J F * p83inv P
      = Matrix.transpose (p83inv P) * (Matrix.transpose P * p83J F * P) * p83inv P := by rw [hP]
    _ = Matrix.transpose (P * p83inv P) * p83J F * (P * p83inv P) := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = p83J F := by rw [h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem p83Ham_conj {F : Type} [Field F] {M P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F}
    (hM : p83Ham M) (hP : p83Sp P) : p83Ham (p83inv P * M * P) := by
  have h1 := p83mul_inv hP
  have h2 := p83Sp_inv hP
  have h3 := p83inv_mul hP
  unfold p83Sp at hP h2
  have e1 : Matrix.transpose (p83inv P) * p83J F = p83J F * P := by
    calc Matrix.transpose (p83inv P) * p83J F
        = Matrix.transpose (p83inv P) * p83J F * (p83inv P * P) := by rw [h3, Matrix.mul_one]
      _ = (Matrix.transpose (p83inv P) * p83J F * p83inv P) * P := by simp only [Matrix.mul_assoc]
      _ = p83J F * P := by rw [h2]
  have e2 : p83J F * p83inv P = Matrix.transpose P * p83J F := by
    calc p83J F * p83inv P = (Matrix.transpose P * p83J F * P) * p83inv P := by rw [hP]
      _ = Matrix.transpose P * p83J F * (P * p83inv P) := by simp only [Matrix.mul_assoc]
      _ = Matrix.transpose P * p83J F := by rw [h1, Matrix.mul_one]
  unfold p83Ham at *
  calc Matrix.transpose (p83inv P * M * P) * p83J F + p83J F * (p83inv P * M * P)
      = Matrix.transpose P * Matrix.transpose M * (Matrix.transpose (p83inv P) * p83J F)
        + (p83J F * p83inv P) * M * P := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Matrix.transpose P * (Matrix.transpose M * p83J F + p83J F * M) * P := by
        rw [e1, e2]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hM, Matrix.mul_zero, Matrix.zero_mul]

theorem p83Ham_blocks {F : Type} [Field F] {A B C D : Matrix (Fin 2) (Fin 2) F} :
    p83Ham (Matrix.fromBlocks A B C D)
      ↔ (Matrix.transpose C = C ∧ D = -Matrix.transpose A ∧ Matrix.transpose B = B) := by
  unfold p83Ham p83J
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add, ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.zero_mul, Matrix.one_mul,
    Matrix.neg_mul, zero_add, add_zero]
  constructor
  · rintro ⟨h1, h2, _, h4⟩
    exact ⟨neg_add_eq_zero.mp h1, eq_neg_of_add_eq_zero_right h2, add_neg_eq_zero.mp h4⟩
  · rintro ⟨h1, h2, h3⟩
    subst h2
    rw [h1, h3]
    simp

theorem p83inv_blocks {F : Type} [Field F] (X S Y T : Matrix (Fin 2) (Fin 2) F) :
    p83inv (Matrix.fromBlocks X S Y T)
      = Matrix.fromBlocks (Matrix.transpose T) (-Matrix.transpose S) (-Matrix.transpose Y)
          (Matrix.transpose X) := by
  unfold p83inv p83J
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp

theorem p83Sp_blocks {F : Type} [Field F] (X S Y T : Matrix (Fin 2) (Fin 2) F)
    (h1 : Matrix.transpose X * Y = Matrix.transpose Y * X)
    (h2 : Matrix.transpose X * T - Matrix.transpose Y * S = 1)
    (h3 : Matrix.transpose S * T = Matrix.transpose T * S) :
    p83Sp (Matrix.fromBlocks X S Y T) := by
  unfold p83Sp p83J
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_inj]
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero]
  have h2' := congrArg Matrix.transpose h2
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, Matrix.transpose_one] at h2'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; abel
  · rw [← h2]; abel
  · rw [← h2']; abel
  · rw [h3]; abel

theorem p83X0 {F : Type} [Field F] (v : Fin 2 ⊕ Fin 2 → F) (hv : v (Sum.inl 0) ≠ 0) :
    ∃ P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F, p83Sp P ∧ ∀ k, P k (Sum.inl 0) = v k := by
  refine ⟨Matrix.fromBlocks (Matrix.of ![![v (Sum.inl 0), 0], ![v (Sum.inl 1), 1]]) 0
    (Matrix.of ![![v (Sum.inr 0), v (Sum.inr 1) / v (Sum.inl 0)], ![v (Sum.inr 1), 0]])
    (Matrix.of ![![1 / v (Sum.inl 0), -v (Sum.inl 1) / v (Sum.inl 0)], ![0, 1]]),
    p83Sp_blocks _ _ _ _ ?_ ?_ ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;>
      first | (field_simp; ring) | field_simp | ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply] <;>
      first | (field_simp; ring) | field_simp | ring
  · simp
  · rintro (k | k) <;> fin_cases k <;> simp

theorem p83Xred {F : Type} [Field F] (G' G : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F)
    (hG' : p83Sp G') (hGG : G' * G = 1) (v : Fin 2 ⊕ Fin 2 → F)
    (h : ∃ P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F,
      p83Sp P ∧ ∀ k, P k (Sum.inl 0) = Matrix.mulVec G v k) :
    ∃ P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F, p83Sp P ∧ ∀ k, P k (Sum.inl 0) = v k := by
  obtain ⟨P, hP, hk⟩ := h
  refine ⟨G' * P, p83Sp_mul hG' hP, fun k => ?_⟩
  have hcol : (fun k => P k (Sum.inl 0)) = Matrix.mulVec G v := funext hk
  have e : (G' * P) k (Sum.inl 0) = Matrix.mulVec G' (fun k => P k (Sum.inl 0)) k := rfl
  rw [e, hcol, Matrix.mulVec_mulVec, hGG, Matrix.one_mulVec]

/-- The symplectic matrix swapping the two coordinates in both blocks. -/
def p83Sw (F : Type) [Field F] : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F :=
  Matrix.fromBlocks (Matrix.of ![![0, 1], ![1, 0]]) 0 0 (Matrix.of ![![0, 1], ![1, 0]])

theorem p83Sw_mul_Sw (F : Type) [Field F] : p83Sw F * p83Sw F = 1 := by
  unfold p83Sw
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · simp
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem p83Sp_Sw (F : Type) [Field F] : p83Sp (p83Sw F) := by
  unfold p83Sw
  refine p83Sp_blocks _ _ _ _ ?_ ?_ ?_
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply]
  · simp

theorem p83Sp_negJ (F : Type) [Field F] : p83Sp (-p83J F) := by
  unfold p83Sp
  rw [Matrix.transpose_neg, p83J_transpose, neg_neg, p83J_mul_J, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, Matrix.one_mul]

theorem p83negJ_mul_J (F : Type) [Field F] : -p83J F * p83J F = 1 := by
  rw [Matrix.neg_mul, p83J_mul_J, neg_neg]

theorem p83J_mulVec (F : Type) [Field F] (u : Fin 2 ⊕ Fin 2 → F) :
    Matrix.mulVec (p83J F) u (Sum.inl 0) = u (Sum.inr 0) := by
  unfold p83J
  simp [Matrix.fromBlocks_mulVec]

theorem p83Sw_mulVec_inl (F : Type) [Field F] (u : Fin 2 ⊕ Fin 2 → F) :
    Matrix.mulVec (p83Sw F) u (Sum.inl 0) = u (Sum.inl 1) := by
  unfold p83Sw
  simp [Matrix.fromBlocks_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem p83Sw_mulVec_inr (F : Type) [Field F] (u : Fin 2 ⊕ Fin 2 → F) :
    Matrix.mulVec (p83Sw F) u (Sum.inr 0) = u (Sum.inr 1) := by
  unfold p83Sw
  simp [Matrix.fromBlocks_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem p83Xall {F : Type} [Field F] (v : Fin 2 ⊕ Fin 2 → F) (hv : v ≠ 0) :
    ∃ P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F, p83Sp P ∧ ∀ k, P k (Sum.inl 0) = v k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  rw [Pi.zero_apply] at hi
  rcases i with i | i <;> fin_cases i
  · exact p83X0 v hi
  · refine p83Xred (p83Sw F) (p83Sw F) (p83Sp_Sw F) (p83Sw_mul_Sw F) v (p83X0 _ ?_)
    rw [p83Sw_mulVec_inl]
    exact hi
  · refine p83Xred (-p83J F) (p83J F) (p83Sp_negJ F) (p83negJ_mul_J F) v (p83X0 _ ?_)
    rw [p83J_mulVec]
    exact hi
  · refine p83Xred (p83Sw F) (p83Sw F) (p83Sp_Sw F) (p83Sw_mul_Sw F) v
      (p83Xred (-p83J F) (p83J F) (p83Sp_negJ F) (p83negJ_mul_J F) _ (p83X0 _ ?_))
    rw [p83J_mulVec, p83Sw_mulVec_inr]
    exact hi

theorem p83step1 {F : Type} [Field F] [IsAlgClosed F]
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) :
    ∃ P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F,
      p83Sp P ∧ ∀ i, i ≠ Sum.inl 0 → (p83inv P * M * P) i (Sum.inl 0) = 0 := by
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (Matrix.mulVecLin M)
  obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
  have hMv : Matrix.mulVec M v = lam • v := by
    have h := hv.apply_eq_smul
    rwa [Matrix.mulVecLin_apply] at h
  obtain ⟨P, hP, hk⟩ := p83Xall v hv.2
  refine ⟨P, hP, fun i hi => ?_⟩
  have hcol : (fun k => P k (Sum.inl 0)) = v := funext hk
  have e1 : (p83inv P * M * P) i (Sum.inl 0)
      = Matrix.mulVec (p83inv P * M) (fun k => P k (Sum.inl 0)) i := rfl
  have e2 : Matrix.mulVec (p83inv P) (fun k => P k (Sum.inl 0))
      = fun k => (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) k (Sum.inl 0) := by
    funext k
    have e3 : Matrix.mulVec (p83inv P) (fun k => P k (Sum.inl 0)) k
        = (p83inv P * P) k (Sum.inl 0) := rfl
    rw [e3, p83inv_mul hP]
  rw [hcol] at e1 e2
  rw [e1, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul, e2]
  simp [Matrix.one_apply, hi]

theorem p83step2 {F : Type} [Field F] [IsAlgClosed F] (A B C : Matrix (Fin 2) (Fin 2) F)
    (hC : Matrix.transpose C = C) (hA : A 1 0 = 0) (hC0 : C 0 0 = 0) (hC1 : C 1 0 = 0) :
    ∃ P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F, p83Sp P ∧
      ∃ A' B' D' : Matrix (Fin 2) (Fin 2) F,
        p83inv P * Matrix.fromBlocks A B C (-Matrix.transpose A) * P
          = Matrix.fromBlocks A' B' 0 D' := by
  have hC01 : C 0 1 = 0 := by
    have h := congrFun (congrFun hC 0) 1
    rw [Matrix.transpose_apply] at h
    rw [← h]
    exact hC1
  by_cases hc : C 1 1 = 0
  · have hCz : C = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hC0, hC1, hC01, hc]
    refine ⟨1, ?_, A, B, -Matrix.transpose A, ?_⟩
    · unfold p83Sp
      rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    · rw [hCz]
      unfold p83inv
      rw [Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one, p83negJ_mul_J, Matrix.one_mul]
  · obtain ⟨mu, hmu⟩ := IsAlgClosed.exists_eq_mul_self (A 1 1 * A 1 1 + B 1 1 * C 1 1)
    refine ⟨Matrix.fromBlocks (Matrix.of ![![1, 0], ![0, mu + A 1 1]])
      (Matrix.of ![![0, 0], ![0, -(C 1 1)⁻¹]])
      (Matrix.of ![![0, 0], ![0, C 1 1]])
      (Matrix.of ![![1, 0], ![0, 0]]), p83Sp_blocks _ _ _ _ ?_ ?_ ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;>
        first | ring | (field_simp; ring)
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply, hc]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    · rw [p83inv_blocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      refine ⟨_, _, _, Matrix.fromBlocks_inj.mpr ⟨rfl, rfl, ?_, rfl⟩⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.add_apply,
          Matrix.neg_apply, hA, hC0, hC1, hC01]
      linear_combination (-(C 1 1)) * hmu

end MO381322Corrected

open OMA.S_mo_381322 MO381322Corrected Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_381322.main := by
  intro F _ _ A B C hB hC
  have hM : p83Ham (fromBlocks A B C (-Aᵀ)) := p83Ham_blocks.mpr ⟨hC, rfl, hB⟩
  obtain ⟨P1, hP1, h1⟩ := p83step1 (fromBlocks A B C (-Aᵀ))
  have hN1 := p83Ham_conj hM hP1
  rw [← Matrix.fromBlocks_toBlocks (p83inv P1 * fromBlocks A B C (-Aᵀ) * P1)] at hN1
  obtain ⟨hC1, hD1, -⟩ := p83Ham_blocks.mp hN1
  obtain ⟨P2, hP2, A', B', D', h2⟩ :=
    p83step2 (p83inv P1 * fromBlocks A B C (-Aᵀ) * P1).toBlocks₁₁
      (p83inv P1 * fromBlocks A B C (-Aᵀ) * P1).toBlocks₁₂
      (p83inv P1 * fromBlocks A B C (-Aᵀ) * P1).toBlocks₂₁ hC1
      (h1 (Sum.inl 1) (by simp)) (h1 (Sum.inr 0) (by simp)) (h1 (Sum.inr 1) (by simp))
  rw [← hD1, Matrix.fromBlocks_toBlocks] at h2
  have hP := p83Sp_mul hP1 hP2
  have hmul : p83inv P2 * p83inv P1 * (P1 * P2) = 1 := by
    calc p83inv P2 * p83inv P1 * (P1 * P2) = p83inv P2 * (p83inv P1 * P1) * P2 := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [p83inv_mul hP1, Matrix.mul_one, p83inv_mul hP2]
  have hinv : p83inv (P1 * P2) = p83inv P2 * p83inv P1 := by
    rw [← Matrix.inv_eq_left_inv (p83inv_mul hP), ← Matrix.inv_eq_left_inv hmul]
  have e : p83inv (P1 * P2) * fromBlocks A B C (-Aᵀ) * (P1 * P2) = fromBlocks A' B' 0 D' := by
    rw [hinv, ← h2]
    simp only [Matrix.mul_assoc]
  have hN2 := p83Ham_conj hM hP
  rw [e] at hN2
  obtain ⟨-, hD', -⟩ := p83Ham_blocks.mp hN2
  refine ⟨p83inv (P1 * P2), p83Sp_inv hP, A', B', ?_⟩
  rw [Matrix.inv_eq_right_inv (p83inv_mul hP), e, hD']
