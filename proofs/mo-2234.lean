import OMAStatements.S_mo_2234

import Mathlib

/-!
# MathOverflow 2234: RSS(C) - RSS(C ∪ {j}) = ‖V‖² with the normalization ‖(I - H_C)X_j‖²

With u = (I - H_C)X_j (nonzero, as the columns are independent), H_{C ∪ {j}} = H_C + u uᵀ/‖u‖²: both sides are
symmetric and each absorbs the other. Then V = ((u·y)/‖u‖²) u and both sides of the identity equal (u·y)²/‖u‖².
-/

namespace MO2234Corrected
open OMA.S_mo_2234

-- The Gram matrix of a matrix with injective mulVec (independent columns) is invertible.
theorem p89_gram_isUnit {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (A : Matrix m k ℝ) (hA : Function.Injective (Matrix.mulVec A)) :
    IsUnit (Matrix.det (Matrix.transpose A * A)) := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  apply hA
  have h0 : Matrix.mulVec (Matrix.transpose A * A) (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw, sub_self]
  have h1 : dotProduct (v - w) (Matrix.mulVec (Matrix.transpose A * A) (v - w)) = 0 := by
    rw [h0, dotProduct_zero]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h1
  have h2 := dotProduct_self_eq_zero.mp h1
  rw [Matrix.mulVec_sub, sub_eq_zero] at h2
  exact h2

theorem p89_symm_dot {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : Matrix.transpose M = M)
    (v w : Fin n → ℝ) :
    dotProduct (Matrix.mulVec M v) w = dotProduct v (Matrix.mulVec M w) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM]

theorem p89_vecMulVec_mulVec {n : ℕ} (u v w : Fin n → ℝ) :
    Matrix.mulVec (Matrix.vecMulVec u v) w = dotProduct v w • u := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]

-- the columns indexed by a finset are independent
theorem p89_inj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : LinearIndependent ℝ (Matrix.transpose X)) (S : Finset (Fin p)) :
    Function.Injective (Matrix.mulVec (XC X S)) := by
  rw [Matrix.mulVec_injective_iff]
  exact hX.comp Subtype.val Subtype.val_injective

theorem p89_H_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p)) :
    H X S = XC X S * ((Matrix.transpose (XC X S) * XC X S)⁻¹ * Matrix.transpose (XC X S)) := by
  unfold H
  rw [Matrix.mul_assoc]

theorem p89_H_symm {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p)) :
    Matrix.transpose (H X S) = H X S := by
  unfold H
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
    Matrix.mul_assoc]

theorem p89_H_mul_XC {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : LinearIndependent ℝ (Matrix.transpose X)) (S : Finset (Fin p)) :
    H X S * XC X S = XC X S := by
  unfold H
  rw [Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (p89_gram_isUnit _ (p89_inj X hX S)), Matrix.mul_one]

-- a matrix fixing the columns indexed by S is absorbed by H X S
theorem p89_mul_H {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p))
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q * XC X S = XC X S) : Q * H X S = H X S := by
  rw [p89_H_eq, ← Matrix.mul_assoc Q, hQ]

theorem p89_H_idem {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : LinearIndependent ℝ (Matrix.transpose X)) (S : Finset (Fin p)) :
    H X S * H X S = H X S :=
  p89_mul_H X S (H X S) (p89_H_mul_XC X hX S)

theorem p89_H_col {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : LinearIndependent ℝ (Matrix.transpose X)) (S : Finset (Fin p)) (d : Fin p)
    (hd : d ∈ S) : Matrix.mulVec (H X S) (fun i => X i d) = fun i => X i d := by
  funext i
  exact congrFun (congrFun (p89_H_mul_XC X hX S) i) ⟨d, hd⟩

-- a matrix fixing every column indexed by S fixes the matrix of these columns
theorem p89_fix_XC {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p))
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ d ∈ S, Matrix.mulVec Q (fun i => X i d) = fun i => X i d) :
    Q * XC X S = XC X S := by
  funext i c
  exact congrFun (hQ c.1 c.2) i

-- a column outside C is not a combination of the columns indexed by C
theorem p89_not_comb {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : LinearIndependent ℝ (Matrix.transpose X)) (C : Finset (Fin p)) (j : Fin p)
    (hj : j ∉ C) (w : C → ℝ) : Matrix.mulVec (XC X C) w ≠ fun i => X i j := by
  intro h
  have hinj : Function.Injective (Matrix.mulVec X) := by
    rw [Matrix.mulVec_injective_iff]
    exact hX
  have h1 : Matrix.mulVec X (fun k => if hk : k ∈ C then w ⟨k, hk⟩ else 0)
      = Matrix.mulVec X (Pi.single j 1) := by
    rw [Matrix.mulVec_single_one]
    funext i
    have h' := congrFun h i
    have e1 : ∑ c : C, X i c * w c
        = ∑ c : C, (fun k : Fin p => X i k * (if hk : k ∈ C then w ⟨k, hk⟩ else 0)) c :=
      Finset.sum_congr rfl (fun c _ => by
        show X i c * w c = X i c * (if hk : (c : Fin p) ∈ C then w ⟨c, hk⟩ else 0)
        rw [dif_pos c.2])
    have e2 : ∑ k ∈ C, (fun k : Fin p => X i k * (if hk : k ∈ C then w ⟨k, hk⟩ else 0)) k
        = ∑ k, (fun k : Fin p => X i k * (if hk : k ∈ C then w ⟨k, hk⟩ else 0)) k :=
      Finset.sum_subset (Finset.subset_univ C) (fun k _ hk => by
        show X i k * (if hk : k ∈ C then w ⟨k, hk⟩ else 0) = 0
        rw [dif_neg hk, mul_zero])
    rw [Finset.sum_coe_sort C
      (fun k : Fin p => X i k * (if hk : k ∈ C then w ⟨k, hk⟩ else 0)), e2] at e1
    show ∑ k, X i k * (if hk : k ∈ C then w ⟨k, hk⟩ else 0) = X i j
    rw [← h']
    exact e1.symm
  have h2 : (if hk : j ∈ C then w ⟨j, hk⟩ else (0 : ℝ)) = (Pi.single j (1 : ℝ) : Fin p → ℝ) j :=
    congrFun (hinj h1) j
  rw [dif_neg hj, Pi.single_eq_same] at h2
  exact zero_ne_one h2

-- the residual of column j is nonzero
theorem p89_u_ne {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : LinearIndependent ℝ (Matrix.transpose X)) (C : Finset (Fin p)) (j : Fin p)
    (hj : j ∉ C) :
    dotProduct (Matrix.mulVec (1 - H X C) (fun i => X i j))
      (Matrix.mulVec (1 - H X C) (fun i => X i j)) ≠ 0 := by
  intro h0
  have h1 := dotProduct_self_eq_zero.mp h0
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, p89_H_eq, ← Matrix.mulVec_mulVec] at h1
  exact p89_not_comb X hX C j hj _ h1.symm

-- H of the enlarged set is H of C plus the rank one projection onto the residual of column j
theorem p89_HD_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : LinearIndependent ℝ (Matrix.transpose X)) (C : Finset (Fin p)) (j : Fin p)
    (hj : j ∉ C) :
    H X (insert j C) = H X C
      + (dotProduct (Matrix.mulVec (1 - H X C) (fun i => X i j))
          (Matrix.mulVec (1 - H X C) (fun i => X i j)))⁻¹ •
        Matrix.vecMulVec (Matrix.mulVec (1 - H X C) (fun i => X i j))
          (Matrix.mulVec (1 - H X C) (fun i => X i j)) := by
  have hne := p89_u_ne X hX C j hj
  have hMs : Matrix.transpose (1 - H X C) = 1 - H X C := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, p89_H_symm]
  have hMM : (1 - H X C) * (1 - H X C) = 1 - H X C := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, p89_H_idem X hX C,
      sub_self, sub_zero]
  have hu_def : Matrix.mulVec (1 - H X C) (fun i => X i j)
      = (fun i => X i j) - Matrix.mulVec (H X C) (fun i => X i j) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  generalize hu : Matrix.mulVec (1 - H X C) (fun i => X i j) = u at hne hu_def ⊢
  -- H_D fixes H_C and u
  have hDC : H X (insert j C) * H X C = H X C :=
    p89_mul_H X C _ (p89_fix_XC X C _ (fun d hd =>
      p89_H_col X hX (insert j C) d (Finset.mem_insert_of_mem hd)))
  have hDu : Matrix.mulVec (H X (insert j C)) u = u := by
    rw [hu_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hDC,
      p89_H_col X hX (insert j C) j (Finset.mem_insert_self j C)]
  -- u is orthogonal to the columns in C, and u . X_j = u . u
  have huC : ∀ d ∈ C, dotProduct u (fun i => X i d) = 0 := by
    intro d hd
    rw [← hu, p89_symm_dot _ hMs, Matrix.sub_mulVec, Matrix.one_mulVec, p89_H_col X hX C d hd,
      sub_self, dotProduct_zero]
  have huj : dotProduct u (fun i => X i j) = dotProduct u u := by
    have e : Matrix.mulVec (1 - H X C) u = u := by
      rw [← hu, Matrix.mulVec_mulVec, hMM]
    calc dotProduct u (fun i => X i j)
        = dotProduct (Matrix.mulVec (1 - H X C) u) (fun i => X i j) := by rw [e]
      _ = dotProduct u (Matrix.mulVec (1 - H X C) (fun i => X i j)) := p89_symm_dot _ hMs _ _
      _ = dotProduct u u := by rw [hu]
  generalize hP : H X C + (dotProduct u u)⁻¹ • Matrix.vecMulVec u u = P
  have hPs : Matrix.transpose P = P := by
    rw [← hP, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_vecMulVec, p89_H_symm]
  have hDP : H X (insert j C) * P = P := by
    rw [← hP, Matrix.mul_add, hDC, Matrix.mul_smul, Matrix.mul_vecMulVec, hDu]
  have hPcol : ∀ d ∈ insert j C, Matrix.mulVec P (fun i => X i d) = fun i => X i d := by
    intro d hd
    rw [← hP, Matrix.add_mulVec, Matrix.smul_mulVec, p89_vecMulVec_mulVec]
    rcases Finset.mem_insert.mp hd with rfl | hdC
    · rw [huj, smul_smul, inv_mul_cancel₀ hne, one_smul, hu_def]
      abel
    · rw [huC d hdC, zero_smul, smul_zero, add_zero, p89_H_col X hX C d hdC]
  have hPD : P * H X (insert j C) = H X (insert j C) :=
    p89_mul_H X (insert j C) P (p89_fix_XC X (insert j C) P hPcol)
  calc H X (insert j C) = Matrix.transpose (H X (insert j C)) := (p89_H_symm X _).symm
    _ = Matrix.transpose (P * H X (insert j C)) := by rw [hPD]
    _ = H X (insert j C) * P := by rw [Matrix.transpose_mul, p89_H_symm, hPs]
    _ = P := hDP

-- the algebraic core: no subtypes
theorem p89_core {n : ℕ} (Hc Hd : Matrix (Fin n) (Fin n) ℝ) (a y : Fin n → ℝ)
    (hs : Matrix.transpose Hc = Hc) (hi : Hc * Hc = Hc)
    (hne : dotProduct (Matrix.mulVec (1 - Hc) a) (Matrix.mulVec (1 - Hc) a) ≠ 0)
    (hd : Hd = Hc + (dotProduct (Matrix.mulVec (1 - Hc) a) (Matrix.mulVec (1 - Hc) a))⁻¹ •
      Matrix.vecMulVec (Matrix.mulVec (1 - Hc) a) (Matrix.mulVec (1 - Hc) a)) :
    dotProduct y (Matrix.mulVec (1 - Hc) y) - dotProduct y (Matrix.mulVec (1 - Hd) y)
      = dotProduct
        (Matrix.mulVec
          ((dotProduct (Matrix.mulVec (1 - Hc) a) (Matrix.mulVec (1 - Hc) a))⁻¹ •
            ((1 - Hc) * Matrix.vecMulVec a a * Matrix.transpose (1 - Hc)))
          (Matrix.mulVec (1 - Hc) y))
        (Matrix.mulVec
          ((dotProduct (Matrix.mulVec (1 - Hc) a) (Matrix.mulVec (1 - Hc) a))⁻¹ •
            ((1 - Hc) * Matrix.vecMulVec a a * Matrix.transpose (1 - Hc)))
          (Matrix.mulVec (1 - Hc) y)) := by
  have hMs : Matrix.transpose (1 - Hc) = 1 - Hc := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hs]
  have hMM : (1 - Hc) * (1 - Hc) = 1 - Hc := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero]
  have hV : (1 - Hc) * Matrix.vecMulVec a a * Matrix.transpose (1 - Hc)
      = Matrix.vecMulVec (Matrix.mulVec (1 - Hc) a) (Matrix.mulVec (1 - Hc) a) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  have hMu : Matrix.mulVec (1 - Hc) (Matrix.mulVec (1 - Hc) a) = Matrix.mulVec (1 - Hc) a := by
    rw [Matrix.mulVec_mulVec, hMM]
  rw [hV]
  generalize Matrix.mulVec (1 - Hc) a = u at hne hd hMu ⊢
  have e1 : dotProduct u (Matrix.mulVec (1 - Hc) y) = dotProduct u y := by
    rw [← p89_symm_dot _ hMs, hMu]
  have e2 : Matrix.mulVec (1 - Hd) y
      = Matrix.mulVec (1 - Hc) y - ((dotProduct u u)⁻¹ * dotProduct u y) • u := by
    rw [hd, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      p89_vecMulVec_mulVec, smul_smul]
    abel
  rw [e2, Matrix.smul_mulVec, p89_vecMulVec_mulVec, e1, smul_smul, dotProduct_sub,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, dotProduct_comm y u]
  simp only [smul_eq_mul]
  have h1 : (dotProduct u u)⁻¹ * dotProduct u u = 1 := inv_mul_cancel₀ hne
  linear_combination (-((dotProduct u u)⁻¹ * (dotProduct u y) ^ 2)) * h1

end MO2234Corrected

open OMA.S_mo_2234 MO2234Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_2234.main := by
  intro n p X y _ hX C j hj _
  exact p89_core (H X C) (H X (insert j C)) (fun i => X i j) y (p89_H_symm X C)
    (p89_H_idem X hX C) (p89_u_ne X hX C j hj) (p89_HD_eq X hX C j hj)
