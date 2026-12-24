import OMAStatements.S_mo_279754

import Mathlib

/-!
# MathOverflow 279754 for all n: permanents of the two tridiagonal Cartan matrices

The permanent is expanded along the first column (a Laplace expansion for permanents, proved here by the same bijection as
`Matrix.det_succ_column_zero`). For a matrix whose first row and column vanish beyond index 1 this gives
perm A = A₀₀·perm A' + A₁₀·A₀₁·perm A'', where A' and A'' drop the first one and two rows and columns. For both families the
truncated matrices are the smaller members of the same family, so both permanents satisfy u(n+2) = 2·u(n+1) + u(n). With the
initial values this gives perm(cartanA n) = a001333 n and perm(cartanB n) = pell (n+1) for every n.
-/

namespace Mo279754Corrected
open OMA.S_mo_279754 OMA.S_mo_279754

/-- Laplace expansion of the permanent along column 0. -/
theorem perm_col_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) :
    A.permanent = ∑ i : Fin (n + 1), A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.prod_univ_succ, Matrix.permanent, Finset.mul_sum,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.swap_self,
      Equiv.Perm.decomposeFin_symm_apply_succ, Fin.succAbove_zero, Equiv.coe_refl, id,
      Matrix.submatrix_apply]
  · rw [← Matrix.permanent_permute_cols i.cycleRange, Matrix.permanent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Fin.prod_univ_succ, Fin.succAbove_cycleRange, Matrix.submatrix_apply, id,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]

/-- If column 0 vanishes below its top entry, only one term of the expansion survives. -/
theorem perm_col_single {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ)
    (h : ∀ i : Fin n, A i.succ 0 = 0) :
    A.permanent = A 0 0 * (A.submatrix Fin.succ Fin.succ).permanent := by
  rw [perm_col_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero, Fin.succAbove_zero]
  intro i _
  rw [h i, zero_mul]

/-- The two-step recurrence for a matrix which is tridiagonal in its first row and column. -/
theorem perm_step {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ)
    (hc : ∀ i : Fin n, A i.succ.succ 0 = 0) (hr : ∀ j : Fin n, A 0 j.succ.succ = 0) :
    A.permanent = A 0 0 * (A.submatrix Fin.succ Fin.succ).permanent
      + A (Fin.succ 0) 0 * (A 0 (Fin.succ 0) *
        (A.submatrix (fun i : Fin n => i.succ.succ) (fun i : Fin n => i.succ.succ)).permanent) := by
  have h2 : (A.submatrix (Fin.succ (0 : Fin (n + 1))).succAbove Fin.succ).permanent
      = A 0 (Fin.succ 0) *
        (A.submatrix (fun i : Fin n => i.succ.succ) (fun i : Fin n => i.succ.succ)).permanent := by
    rw [← Matrix.permanent_transpose, perm_col_single, ← Matrix.permanent_transpose]
    · rfl
    · intro i
      exact hr i
  rw [perm_col_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero,
    Fin.succAbove_zero, h2]
  intro i _
  rw [hc i, zero_mul]

theorem cartanA_perm_step (n : ℕ) : (cartanA (n + 2)).permanent
    = 2 * (cartanA (n + 1)).permanent + (cartanA n).permanent := by
  have h1 : (cartanA (n + 2)).submatrix Fin.succ Fin.succ = cartanA (n + 1) := by
    ext i j
    simp only [cartanA, Matrix.submatrix_apply, Fin.ext_iff, Fin.val_succ]
    split_ifs <;> omega
  have h2 : (cartanA (n + 2)).submatrix (fun i : Fin n => i.succ.succ)
      (fun i : Fin n => i.succ.succ) = cartanA n := by
    ext i j
    simp only [cartanA, Matrix.submatrix_apply, Fin.ext_iff, Fin.val_succ]
    split_ifs <;> omega
  have e0 : cartanA (n + 2) 0 0 = 2 := by
    rw [cartanA, if_pos rfl, if_neg]
    rw [Fin.val_zero]
    omega
  have e1 : cartanA (n + 2) (Fin.succ 0) 0 = 1 := by
    simp [cartanA]
  have e2 : cartanA (n + 2) 0 (Fin.succ 0) = 1 := by
    simp [cartanA]
  rw [perm_step, h1, h2, e0, e1, e2, one_mul, one_mul]
  · intro i
    simp [cartanA, Fin.ext_iff]
  · intro i
    simp [cartanA, Fin.ext_iff]

theorem cartanB_perm_step (n : ℕ) : (cartanB (n + 2)).permanent
    = 2 * (cartanB (n + 1)).permanent + (cartanB n).permanent := by
  have h1 : (cartanB (n + 2)).submatrix Fin.succ Fin.succ = cartanB (n + 1) := by
    ext i j
    simp only [cartanB, Matrix.submatrix_apply, Fin.ext_iff, Fin.val_succ]
    split_ifs <;> omega
  have h2 : (cartanB (n + 2)).submatrix (fun i : Fin n => i.succ.succ)
      (fun i : Fin n => i.succ.succ) = cartanB n := by
    ext i j
    simp only [cartanB, Matrix.submatrix_apply, Fin.ext_iff, Fin.val_succ]
    split_ifs <;> omega
  have e0 : cartanB (n + 2) 0 0 = 2 := by
    simp [cartanB]
  have e1 : cartanB (n + 2) (Fin.succ 0) 0 = 1 := by
    simp [cartanB]
  have e2 : cartanB (n + 2) 0 (Fin.succ 0) = 1 := by
    simp [cartanB]
  rw [perm_step, h1, h2, e0, e1, e2, one_mul, one_mul]
  · intro i
    simp [cartanB, Fin.ext_iff]
  · intro i
    simp [cartanB, Fin.ext_iff]

theorem cartanA_perm : ∀ n : ℕ, (cartanA n).permanent = a001333 n
  | 0 => by rw [Matrix.permanent_isEmpty, a001333]
  | 1 => by rw [Matrix.permanent_unique, a001333]; rfl
  | n + 2 => by rw [cartanA_perm_step, cartanA_perm (n + 1), cartanA_perm n, a001333]

theorem cartanB_perm : ∀ n : ℕ, (cartanB n).permanent = pell (n + 1)
  | 0 => by rw [Matrix.permanent_isEmpty, pell]
  | 1 => by rw [Matrix.permanent_unique]; rfl
  | n + 2 => by rw [cartanB_perm_step, cartanB_perm (n + 1), cartanB_perm n]; rfl

end Mo279754Corrected

open OMA.S_mo_279754 Mo279754Corrected OMA.S_mo_279754 in
theorem OMA.solution : type_of% @OMA.S_mo_279754.main := by
  intro n hn
  refine ⟨cartanA_perm n, ?_⟩
  rw [cartanB_perm, Nat.sub_add_cancel (by omega)]
